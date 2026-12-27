import OMAStatements.S_arxiv_2212_04444
open scoped BigOperators
noncomputable section
namespace FV
abbrev Zhr:=List (List ℕ × ℚ)
def eval (v:ℕ → ℝ) (p:Zhr):ℝ:=
 (p.map fun t=>(t.2:ℝ)*(t.1.map v).prod).sum
@[simp] lemma eval_nil (v:ℕ → ℝ):eval v []=0:=rfl
@[simp] lemma eval_cons (v:ℕ → ℝ) (a:List ℕ × ℚ) (p:Zhr) :
   eval v (a::p)=(a.2:ℝ)*(a.1.map v).prod+eval v p:=rfl
@[simp] lemma eval_append (v:ℕ → ℝ) (p q:Zhr) :
   eval v (p++q)=eval v p+eval v q:=by simp [eval]
def encode:List ℕ→ℕ
 | []=>0
 | a::p=>a+1+64*encode p
def merge:ℕ → Zhr → Zhr → Zhr
 | 0,p,q=>p++q
 | _+1,[],q=>q
 | _+1,p,[]=>p
 | fuel+1,a::p,b::q=>
     if a.1=b.1 then (a.1,a.2+b.2)::merge fuel p q
     else if encode a.1<encode b.1 then a::merge fuel p (b::q)
     else b::merge fuel (a::p) q
abbrev eval_merge (v:ℕ → ℝ) (fuel:ℕ) (p q:Zhr) :
   eval v (merge fuel p q)=eval v p+eval v q:=by
 induction fuel generalizing p q with
 | zero=>simp [merge]
 | succ fuel ih=>
   cases p with
   | nil=>simp [merge]
   | cons a p=>
     cases q with
     | nil=>simp [merge]
     | cons b q=>
       by_cases heq:a.1=b.1
       · simp only [merge,heq,if_true,eval_cons,ih,Rat.cast_add]
         ring
       · by_cases hlt:encode a.1<encode b.1
         · simp only [merge,heq,hlt,if_false,if_true,eval_cons,ih]
           ring
         · simp only [merge,heq,hlt,if_false,eval_cons,ih]
           ring
def add (p q:Zhr):Zhr:=merge (p.length+q.length) p q
abbrev eval_add (v:ℕ → ℝ) (p q:Zhr) :
   eval v (add p q)=eval v p+eval v q:=eval_merge v _ p q
def scale (c:ℚ) (p:Zhr):Zhr:=p.map fun t=>(t.1,c*t.2)
abbrev eval_scale (v:ℕ → ℝ) (c:ℚ) (p:Zhr) :
   eval v (scale c p)=(c:ℝ)*eval v p:=by
 induction p with
 | nil=>simp [scale]
 | cons a p ih=>
   simp only [scale] at ih
   simp only [scale,List.map_cons,eval_cons,ih,Rat.cast_mul]
   ring
def subCode (p q:Zhr):Zhr:=add p (scale (-1) q)
abbrev Z3n (v:ℕ → ℝ) (p q:Zhr) :
   eval v (subCode p q)=eval v p-eval v q:=by
 rw [subCode,eval_add,eval_scale]
 norm_num
 ring
def trim:Zhr → Zhr
 | []=> []
 | a::p=>if a.2=0 then trim p else a::trim p
abbrev eval_trim (v:ℕ → ℝ) (p:Zhr):eval v (trim p)=eval v p:=by
 induction p with
 | nil=>rfl
 | cons a p ih=>
   by_cases h:a.2=0
   · simp only [trim,h,if_true,eval_cons,Rat.cast_zero,zero_mul,zero_add,ih]
   · simp only [trim,h,if_false,eval_cons,ih]
abbrev eval_fold (v:ℕ → ℝ) (ps:List Zhr) (acc:Zhr) :
   eval v (ps.foldl add acc)=eval v acc+(ps.map (eval v)).sum:=by
 induction ps generalizing acc with
 | nil=>simp
 | cons p ps ih=>
   simp only [List.foldl_cons,ih,eval_add,List.map_cons,List.sum_cons]
   ring
end FV
namespace FV
def pairCodes:List Zhr → List Zhr
 | []=> []
 | [p]=> [p]
 | p::q::ps=>add p q::pairCodes ps
abbrev Z3d (v:ℕ → ℝ) : ∀ ps:List Zhr,
   ((pairCodes ps).map (eval v)).sum=(ps.map (eval v)).sum
 | []=>by simp [pairCodes]
 | [p]=>by simp [pairCodes]
 | p::q::ps=>by
   simp only [pairCodes,List.map_cons,List.sum_cons,eval_add,Z3d v ps]
   ring
def treeSum:ℕ → List Zhr → Zhr
 | 0,ps=>ps.foldl add []
 | _+1,[]=> []
 | _+1,[p]=>p
 | fuel+1,p::q::ps=>treeSum fuel (pairCodes (p::q::ps))
abbrev Z3q (v:ℕ → ℝ) (fuel:ℕ) (ps:List Zhr) :
   eval v (treeSum fuel ps)=(ps.map (eval v)).sum:=by
 induction fuel generalizing ps with
 | zero=>simp [treeSum,eval_fold]
 | succ fuel ih=>
   cases ps with
   | nil=>simp [treeSum]
   | cons p ps=>
     cases ps with
     | nil=>simp [treeSum]
     | cons q ps=>
       rw [treeSum,ih,Z3d]
def Zj (ps:List Zhr):Zhr:=trim (treeSum ps.length ps)
abbrev Z2x (v:ℕ → ℝ) (ps:List Zhr) :
   eval v (Zj ps)=(ps.map (eval v)).sum:=by
 rw [Zj,eval_trim,Z3q]
end FV
namespace FV
def monomMerge:ℕ → List ℕ → List ℕ → List ℕ
 | 0,a,b=>a++b
 | _+1,[],b=>b
 | _+1,a,[]=>a
 | fuel+1,a::as,b::bs=>
     if a ≤ b then a::monomMerge fuel as (b::bs)
     else b::monomMerge fuel (a::as) bs
abbrev Zcc (v:ℕ → ℝ) (fuel:ℕ) (a b:List ℕ) :
   ((monomMerge fuel a b).map v).prod=(a.map v).prod*(b.map v).prod:=by
 induction fuel generalizing a b with
 | zero=>simp [monomMerge]
 | succ fuel ih=>
   cases a with
   | nil=>simp [monomMerge]
   | cons a as=>
     cases b with
     | nil=>simp [monomMerge]
     | cons b bs=>
       by_cases h:a ≤ b
       · simp only [monomMerge,h,if_true,List.map_cons,List.prod_cons,ih]
         ring
       · simp only [monomMerge,h,if_false,List.map_cons,List.prod_cons,ih]
         ring
def monomMul (a b:List ℕ):List ℕ:=
 match a,b with
 | [],_=>b
 | _,[]=>a
 | [i],[j]=>if i≤j then [i,j] else [j,i]
 | [i],[j,k]=>if i≤j then [i,j,k] else if i≤k then [j,i,k] else [j,k,i]
 | [i,j],[k]=>if k ≤ i then [k,i,j] else if k ≤ j then [i,k,j] else [i,j,k]
 | _,_=>monomMerge (a.length+b.length) a b
abbrev Zcd (v:ℕ → ℝ) (a b:List ℕ) :
   ((monomMul a b).map v).prod=(a.map v).prod*(b.map v).prod:=by
 unfold monomMul
 split
 · simp
 · simp
 · split <;> simp <;> ring
 · split_ifs <;> simp <;> ring
 · split_ifs <;> simp <;> ring
 · exact Zcc v _ _ _
def rowProducts (a:List ℕ × ℚ) (q:Zhr):List Zhr:=
 q.map fun b=> [(monomMul a.1 b.1,a.2*b.2)]
abbrev Z3l (v:ℕ → ℝ) (a:List ℕ × ℚ) (q:Zhr) :
   ((rowProducts a q).map (eval v)).sum=
     ((a.2:ℝ)*(a.1.map v).prod)*eval v q:=by
 induction q with
 | nil=>simp [rowProducts]
 | cons b q ih=>
   change eval v [(monomMul a.1 b.1,a.2*b.2)]+
     ((rowProducts a q).map (eval v)).sum=
     ((a.2:ℝ)*(a.1.map v).prod)*((b.2:ℝ)*(b.1.map v).prod+eval v q)
   rw [ih]
   simp only [eval_cons,eval_nil,add_zero,Rat.cast_mul,Zcd]
   ring
def rawProducts:Zhr → Zhr → List Zhr
 | [],_=> []
 | a::p,q=>rowProducts a q++rawProducts p q
abbrev Z3g (v:ℕ → ℝ) (p q:Zhr) :
   ((rawProducts p q).map (eval v)).sum=eval v p*eval v q:=by
 induction p with
 | nil=>simp [rawProducts]
 | cons a p ih=>
   simp only [rawProducts,List.map_append,List.sum_append,Z3l,ih,eval_cons]
   ring
def mul (p q:Zhr):Zhr:=
 match p,q with
 | [],_ => []
 | _,[] => []
 | [([],a)],_ => trim (scale a q)
 | _,[([],b)] => trim (scale b p)
 | _,_ => Zj (rawProducts p q)
abbrev eval_mul (v:ℕ → ℝ) (p q:Zhr) :
   eval v (mul p q)=eval v p*eval v q:=by
 have h : eval v (Zj (rawProducts p q))=eval v p*eval v q:=by rw [Z2x,Z3g]
 unfold mul
 split <;> try simp only [eval_trim,eval_scale,eval_cons,eval_nil,List.map_nil,List.prod_nil,
   mul_one,add_zero,zero_mul,mul_zero]
 all_goals first | rfl | exact h | ring
end FV
namespace FV
end FV
namespace FR
set_option maxHeartbeats 1000000 in
def energy {n:ℕ} (s:ℝ) (x:Fin n → ℝ):ℝ:=
 (s+∑ i,x i)^2+∑ i,(1-(x i)^2)
set_option maxHeartbeats 1000000 in
abbrev Z9x (n:ℕ) : ∀ (s:ℝ) (x:Fin n → ℝ),
   (∀ i,-1 ≤ x i ∧ x i ≤ 1) →
   ∃ v:Fin n → ℝ,(∀ i,v i = -1 ∨ v i = 1) ∧ energy s v ≤ energy s x:=by
 induction n with
 | zero=>
   intro s x hx
   exact ⟨x,fun i=>Fin.elim0 i,le_rfl⟩
 | succ n ih=>
   intro s x hx
   let y:Fin n → ℝ:=fun i=>x i.succ
   let T:ℝ:=s+∑ i,y i
   by_cases hT:0 ≤ T
   · obtain ⟨v,hv,hvle⟩ :=ih (s-1) y (fun i=>hx i.succ)
     refine ⟨Fin.cons (-1) v,?_,?_⟩
     · intro i
       refine Fin.cases ?_ (fun j=> ?_) i
       · simp
       · simpa only [Fin.cons_succ] using hv j
     · have hm:0 ≤ 2*T*(x 0+1):=
         mul_nonneg (by linarith) (by linarith [(hx 0).1])
       have hhead:energy (s-1) y ≤ energy s x:=by
         unfold energy
         rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
         change (s-1+∑ i,y i)^2+∑ i,(1-(y i)^2) ≤
           (s+(x 0+∑ i,y i))^2+(1-(x 0)^2+∑ i,(1-(y i)^2))
         dsimp [T] at hm
         nlinarith
       have hround:energy s (Fin.cons (-1) v) = energy (s-1) v:=by
         simp only [energy,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
         ring
       rw [hround]
       exact hvle.trans hhead
   · obtain ⟨v,hv,hvle⟩ :=ih (s+1) y (fun i=>hx i.succ)
     refine ⟨Fin.cons 1 v,?_,?_⟩
     · intro i
       refine Fin.cases ?_ (fun j=> ?_) i
       · simp
       · simpa only [Fin.cons_succ] using hv j
     · have hm:0 ≤ 2*(-T)*(1-x 0):=
         mul_nonneg (by linarith) (by linarith [(hx 0).2])
       have hhead:energy (s+1) y ≤ energy s x:=by
         unfold energy
         rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
         change (s+1+∑ i,y i)^2+∑ i,(1-(y i)^2) ≤
           (s+(x 0+∑ i,y i))^2+(1-(x 0)^2+∑ i,(1-(y i)^2))
         dsimp [T] at hm
         nlinarith
       have hround:energy s (Fin.cons 1 v) = energy (s+1) v:=by
         simp only [energy,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
         ring
       rw [hround]
       exact hvle.trans hhead
set_option maxHeartbeats 1000000 in
abbrev Zch {n:ℕ} (hn:Odd n) (v:Fin n → ℝ)
   (hv : ∀ i,v i = -1 ∨ v i = 1):1 ≤ energy 0 v:=by
 classical
 let S:=Finset.univ.filter (fun i:Fin n=>v i = 1)
 have hpoint (i:Fin n):v i = 2*(if v i = 1 then (1:ℝ) else 0)-1:=by
   rcases hv i with h | h <;> norm_num [h]
 have hsum : ∑ i,v i = 2*(S.card:ℝ)-(n:ℝ):=by
   calc
     ∑ i,v i = ∑ i,(2*(if v i = 1 then (1:ℝ) else 0)-1):=
       Finset.sum_congr rfl (fun i _=>hpoint i)
     _ = 2*(∑ i,(if v i = 1 then (1:ℝ) else 0))-(n:ℝ):=by
       rw [Finset.sum_sub_distrib,← Finset.mul_sum]
       simp
     _ = 2*(S.card:ℝ)-(n:ℝ):=by
       simp [Finset.sum_ite,S]
 have hneq:(2*(S.card:ℤ)-(n:ℤ)) ≠ 0:=by
   rcases hn with ⟨k,hk⟩
   omega
 have hInt:(1:ℤ) ≤ (2*(S.card:ℤ)-(n:ℤ))^2:=by
   have hcases:2*(S.card:ℤ)-(n:ℤ) ≤ -1 ∨ 1 ≤ 2*(S.card:ℤ)-(n:ℤ):=by omega
   rcases hcases with h | h <;> nlinarith
 have hReal:(1:ℝ) ≤ (2*(S.card:ℝ)-(n:ℝ))^2:=by exact_mod_cast hInt
 have hzero:(∑ i,(1-(v i)^2)) = 0:=by
   apply Finset.sum_eq_zero
   intro i hi
   rcases hv i with h | h <;> norm_num [h]
 simpa only [energy,zero_add,hzero,add_zero,hsum] using hReal
set_option maxHeartbeats 1000000 in
abbrev Z6q {n:ℕ} (hn:Odd n) (x:Fin n → ℝ)
   (hx : ∀ i,-1 ≤ x i ∧ x i ≤ 1) :
   1 ≤ (∑ i,x i)^2+∑ i,(1-(x i)^2):=by
 obtain ⟨v,hv,h⟩ :=Z9x n 0 x hx
 simpa only [energy,zero_add] using (Zch hn v hv).trans h
end FR
namespace FQ
structure Data (n:ℕ) where
 x:Fin n → ℝ
 y:Fin n → ℝ
 sigma:Fin n → ℝ
 circle : ∀ i,(x i)^2+(y i)^2=1
 signs : ∀ i,sigma i = -1 ∨ sigma i=1
 alignment : ∀ i,0 ≤ sigma i*x i
 population : ∑ i,sigma i=1
 centered : ∑ i,x i*y i=0
 odd:Odd n
 first:(∑ i,x i)^2+(∑ i,y i)^2 ≤ 1
 minor : ∑ i,(y i)^2 ≤ 3/2
namespace Data
variable {n:ℕ} (c:Data n)
set_option maxHeartbeats 1000000 in
def K:ℝ:= ∑ i,(c.y i)^2
set_option maxHeartbeats 1000000 in
def X:ℝ:= ∑ i,c.x i
set_option maxHeartbeats 1000000 in
def Y:ℝ:= ∑ i,c.y i
set_option maxHeartbeats 1000000 in
def u (i:Fin n):ℝ:=c.sigma i-c.x i
set_option maxHeartbeats 1000000 in
abbrev Z2:0 ≤ c.K:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
set_option maxHeartbeats 1000000 in
abbrev K_le:c.K ≤ 3/2:=c.minor
set_option maxHeartbeats 1000000 in
abbrev Z7l (i:Fin n) : -1 ≤ c.x i ∧ c.x i ≤ 1:=by
 constructor <;> nlinarith [c.circle i,sq_nonneg (c.y i),
   sq_nonneg (c.x i-1),sq_nonneg (c.x i+1)]
set_option maxHeartbeats 1000000 in
abbrev Z7m (i:Fin n) : -1 ≤ c.y i ∧ c.y i ≤ 1:=by
 constructor <;> nlinarith [c.circle i,sq_nonneg (c.x i),
   sq_nonneg (c.y i-1),sq_nonneg (c.y i+1)]
set_option maxHeartbeats 1000000 in
abbrev abs_x (i:Fin n) : |c.x i| ≤ 1:=abs_le.mpr (c.Z7l i)
set_option maxHeartbeats 1000000 in
abbrev abs_y (i:Fin n) : |c.y i| ≤ 1:=abs_le.mpr (c.Z7m i)
set_option maxHeartbeats 1000000 in
abbrev abs_X : |c.X| ≤ 1:=by
 have h:=c.first
 change c.X^2+c.Y^2 ≤ 1 at h
 nlinarith [sq_abs c.X,sq_nonneg c.Y,sq_nonneg (|c.X|-1)]
set_option maxHeartbeats 1000000 in
abbrev abs_Y : |c.Y| ≤ 1:=by
 have h:=c.first
 change c.X^2+c.Y^2 ≤ 1 at h
 nlinarith [sq_abs c.Y,sq_nonneg c.X,sq_nonneg (|c.Y|-1)]
set_option maxHeartbeats 1000000 in
abbrev Y_square_le:c.Y^2 ≤ c.K:=by
 have h:=FR.Z6q c.odd c.x c.Z7l
 have hf:=c.first
 change c.X^2+c.Y^2 ≤ 1 at hf
 change 1 ≤ c.X^2+∑ i,(1-(c.x i)^2) at h
 have hsum:(∑ i,(1-(c.x i)^2))=c.K:=by
   apply Finset.sum_congr rfl
   intro i hi
   nlinarith [c.circle i]
 rw [hsum] at h
 linarith
set_option maxHeartbeats 1000000 in
abbrev Z9z (i:Fin n) : |c.u i| ≤ (c.y i)^2:=by
 have hx:=c.Z7l i
 have ha:=c.alignment i
 rcases c.signs i with hs | hs
 · have hn:c.x i ≤ 0:=by rw [hs] at ha; linarith
   have hp:0 ≤ (-c.x i)*(1+c.x i):=
     mul_nonneg (by linarith) (by linarith [hx.1])
   dsimp [u]
   rw [hs,abs_of_nonpos (by linarith [hx.1] : -1-c.x i ≤ 0)]
   nlinarith [c.circle i]
 · have hn:0 ≤ c.x i:=by rw [hs] at ha; simpa using ha
   have hp:0 ≤ c.x i*(1-c.x i):=
     mul_nonneg hn (by linarith [hx.2])
   dsimp [u]
   rw [hs,abs_of_nonneg (by linarith [hx.2]:0 ≤ 1-c.x i)]
   nlinarith [c.circle i]
set_option maxHeartbeats 1000000 in
abbrev Za1 (i:Fin n) :
   (c.u i)^2=(c.y i)^2-2*c.x i*c.u i:=by
 rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
set_option maxHeartbeats 1000000 in
abbrev Zd4 (i:Fin n):0 ≤ c.x i*c.u i:=by
 have hx:=c.Z7l i
 have ha:=c.alignment i
 rcases c.signs i with hs | hs
 · have hn:c.x i ≤ 0:=by rw [hs] at ha; linarith
   dsimp [u];rw [hs]
   exact mul_nonneg_of_nonpos_of_nonpos hn (by linarith [hx.1])
 · have hn:0 ≤ c.x i:=by rw [hs] at ha;simpa using ha
   dsimp [u];rw [hs]
   exact mul_nonneg hn (by linarith [hx.2])
set_option maxHeartbeats 1000000 in
abbrev sum_u:(∑ i,c.u i)=1-c.X:=by
 simp only [u,Finset.sum_sub_distrib,c.population,X]
set_option maxHeartbeats 1000000 in
abbrev Z8 (f:Fin n → ℝ) (hf : ∀ i,|f i| ≤ (c.y i)^2) :
   |∑ i,f i| ≤ c.K:=by
 exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _=>hf i))
set_option maxHeartbeats 1000000 in
abbrev Z7i (a b:ℕ) (hb:2 ≤ b) (i:Fin n) :
   |(c.x i)^a*(c.y i)^b| ≤ (c.y i)^2:=by
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hb
 have hp : |c.x i|^a ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_x i)
 have hq : |c.y i|^d ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_y i)
 calc
   |(c.x i)^a*(c.y i)^(2+d)|=|c.x i|^a*(c.y i)^2*|c.y i|^d:=by
     rw [abs_mul,abs_pow,abs_pow,pow_add,sq_abs]
     ring
   _ ≤ 1*(c.y i)^2*1:=by
     exact mul_le_mul (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) hq
       (pow_nonneg (abs_nonneg _) _) (by positivity)
   _ = (c.y i)^2:=by ring
set_option maxHeartbeats 1000000 in
abbrev Z66 (a b:ℕ) (hb:2 ≤ b) :
   |∑ i,(c.x i)^a*(c.y i)^b| ≤ c.K:=
 c.Z8 _ (c.Z7i a b hb)
set_option maxHeartbeats 1000000 in
abbrev Z7k (a b:ℕ) (i:Fin n) :
   |(c.x i)^a*(c.y i)^b*c.u i| ≤ (c.y i)^2:=by
 have hp : |c.x i|^a ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_x i)
 have hq : |c.y i|^b ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_y i)
 rw [abs_mul,abs_mul,abs_pow,abs_pow]
 calc
   |c.x i|^a*|c.y i|^b*|c.u i| ≤ (1*1)*(c.y i)^2:=
     mul_le_mul (mul_le_mul hp hq (pow_nonneg (abs_nonneg _) _) (by norm_num))
       (c.Z9z i) (abs_nonneg _) (by norm_num)
   _ = (c.y i)^2:=by ring
set_option maxHeartbeats 1000000 in
abbrev Za0 (a b:ℕ) :
   |∑ i,(c.x i)^a*(c.y i)^b*c.u i| ≤ c.K:=
 c.Z8 _ (c.Z7k a b)
end Data
export Data (K X Y u Z2 K_le Z7l Z7m abs_x abs_y abs_X abs_Y Y_square_le Z9z Za1 Zd4 sum_u Z8 Z7i Z66 Z7k Za0)
end FQ
namespace FT
abbrev Z22 {a b:ℝ} (h:a^2+b^2=1) :
   (a^2-b^2)^2+(2*a*b)^2=1:=by
 have hid:(a^2-b^2)^2+(2*a*b)^2=(a^2+b^2)^2:=by ring
 rw [hid,h]
 norm_num
abbrev doubled_dot {a b c d:ℝ} (hab:a^2+b^2=1) (hcd:c^2+d^2=1) :
   (a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d)=2*(a*c+b*d)^2-1:=by
 have hid:(a^2-b^2)*(c^2-d^2)+(2*a*b)*(2*c*d)=
     2*(a*c+b*d)^2-(a^2+b^2)*(c^2+d^2):=by ring
 rw [hid,hab,hcd]
 ring
abbrev Z1z {a b c d:ℝ} (hab:a^2+b^2=1) (hcd:c^2+d^2=1) :
   |a*c+b*d| ≤ 1:=by
 have hc:(a*c+b*d)^2 ≤ 1:=by
   have hid:(a^2+b^2)*(c^2+d^2)-(a*c+b*d)^2=(a*d-b*c)^2:=by ring
   rw [hab,hcd] at hid
   nlinarith [sq_nonneg (a*d-b*c)]
 nlinarith [sq_abs (a*c+b*d),sq_nonneg (|a*c+b*d|-1)]
abbrev Za3 {a p:ℝ} : (a^2)^(p/2)=|a|^p:=by
 rw [←sq_abs a,←Real.rpow_natCast |a| 2,←Real.rpow_mul (abs_nonneg a)]
 congr 1
 ring
abbrev Z4s (A:ℂ) :
   ∃ w:ℂ,‖w‖=1 ∧ w^2*A=(‖A‖:ℂ):=by
 let w:ℂ:=Complex.exp (((-Complex.arg A/2:ℝ):ℂ)*Complex.I)
 have hw : ‖w‖=1:=Complex.norm_exp_ofReal_mul_I _
 have he:w^2*Complex.exp ((Complex.arg A:ℂ)*Complex.I)=1:=by
   dsimp [w]
   rw [pow_two,←Complex.exp_add,←Complex.exp_add]
   convert Complex.exp_zero using 1 <;> congr 1 <;> push_cast <;> ring
 refine ⟨w,hw,?_⟩
 calc
   w^2*A=w^2*((‖A‖:ℂ)*Complex.exp ((Complex.arg A:ℂ)*Complex.I)):=
     congrArg (fun z:ℂ=>w^2*z) (Complex.norm_mul_exp_arg_mul_I A).symm
   _ = (‖A‖:ℂ)*(w^2*Complex.exp ((Complex.arg A:ℂ)*Complex.I)):=by ring
   _ = (‖A‖:ℂ):=by rw [he,mul_one]
abbrev Z10 {n:ℕ} (z:Fin n → ℂ) (hz : ∀ i,‖z i‖=1) :
   ∃ w:ℂ,‖w‖=1 ∧
     (∀ i,((w*z i).re)^2+((w*z i).im)^2=1) ∧
     (∑ i,(w*z i).re*(w*z i).im)=0 ∧
     (∑ i,((w*z i).im)^2) ≤ (n:ℝ)/2:=by
 obtain ⟨w,hw,hA⟩:=Z4s (∑ i,(z i)^2)
 have hs:(∑ i,(w*z i)^2)=((‖∑ i,(z i)^2‖:ℝ):ℂ):=by
   simpa only [mul_pow,←Finset.mul_sum] using hA
 have hc (i:Fin n):((w*z i).re)^2+((w*z i).im)^2=1:=by
   have hn : ‖w*z i‖=1:=by rw [norm_mul,hw,hz i,one_mul]
   have he:=Complex.sq_norm (w*z i)
   rw [hn] at he
   simpa only [Complex.normSq_apply,one_pow,pow_two,one_mul] using he.symm
 have him:=congrArg Complex.im hs
 have hre:=congrArg Complex.re hs
 have himsum:(∑ i,(w*z i)^2).im=∑ i,((w*z i)^2).im:=
   map_sum Complex.imAddGroupHom _ _
 have hresum:(∑ i,(w*z i)^2).re=∑ i,((w*z i)^2).re:=
   map_sum Complex.reAddGroupHom _ _
 have himpoint (a:ℂ):(a^2).im=2*(a.re*a.im):=by
   simp only [pow_two,Complex.mul_im]
   ring
 have hrepoint (a:ℂ):(a^2).re=a.re^2-a.im^2:=by
   simp only [pow_two,Complex.mul_re]
 have hcross:(∑ i,(w*z i).re*(w*z i).im)=0:=by
   rw [himsum] at him
   simp only [himpoint,Complex.ofReal_im] at him
   rw [←Finset.mul_sum] at him
   linarith
 have hsum:(∑ i,((w*z i).re)^2)+(∑ i,((w*z i).im)^2)=(n:ℝ):=by
   rw [←Finset.sum_add_distrib]
   simp only [hc,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hd:0 ≤ (∑ i,((w*z i).re)^2)-(∑ i,((w*z i).im)^2):=by
   have he:(∑ i,((w*z i).re)^2)-(∑ i,((w*z i).im)^2)=
       ‖∑ i,(z i)^2‖ :=by
     rw [hresum] at hre
     simpa only [hrepoint,Complex.ofReal_re,Finset.sum_sub_distrib] using hre
   rw [he]
   exact norm_nonneg _
 exact ⟨w,hw,hc,hcross,by linarith⟩
abbrev Z9v (w z q:ℂ) (hw : ‖w‖=1) :
   (w*z).re*(w*q).re+(w*z).im*(w*q).im=z.re*q.re+z.im*q.im:=by
 have hn:=Complex.sq_norm w
 rw [hw] at hn
 have hn':w.re^2+w.im^2=1:=by
   simpa only [Complex.normSq_apply,one_pow,pow_two,one_mul] using hn.symm
 simp only [Complex.mul_re,Complex.mul_im]
 calc
   _ = (w.re^2+w.im^2)*(z.re*q.re+z.im*q.im):=by ring
   _ = z.re*q.re+z.im*q.im:=by rw [hn',one_mul]
end FT
namespace FQ
namespace Data
variable {n:ℕ}
set_option maxHeartbeats 1000000 in
def moment (c:Data n) (a b d:ℕ):ℝ:=
 ∑ i,(c.x i)^a*(c.y i)^b*(c.u i)^d
set_option maxHeartbeats 1000000 in
abbrev Z6a (c:Data n) (a b d:ℕ) :
   c.moment (a+2) b d=c.moment a b d-c.moment a (b+2) d:=by
 unfold moment
 rw [←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 calc
   _ = ((c.x i)^2+(c.y i)^2)*(c.x i)^a*(c.y i)^b*(c.u i)^d-
       (c.x i)^a*(c.y i)^(b+2)*(c.u i)^d:=by
     simp only [pow_add,pow_two]
     ring
   _ = _:=by rw [c.circle i];ring
set_option maxHeartbeats 1000000 in
abbrev Z69 (c:Data n) (a b d:ℕ) :
   c.moment a b (d+2)=c.moment a (b+2) d-2*c.moment (a+1) b (d+1):=by
 unfold moment
 rw [Finset.mul_sum,←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 rw [show (c.u i)^(d+2)=(c.u i)^d*(c.u i)^2 by rw [pow_add],c.Za1]
 simp only [pow_add,pow_one,pow_two]
 ring
set_option maxHeartbeats 1000000 in
abbrev Z6b (c:Data n) (b:ℕ) :
   c.moment 0 (b+2) 0=c.moment 0 b 0-c.moment 2 b 0:=by
 have h:=c.Z6a 0 b 0
 norm_num only [zero_add] at h
 linarith
set_option maxHeartbeats 1000000 in
abbrev moment_zero (c:Data n):c.moment 0 0 0=(n:ℝ):=by
 simp [moment]
set_option maxHeartbeats 1000000 in
abbrev Z67 (c:Data n):c.moment 1 1 0=0:=by
 simpa only [moment,pow_one,pow_zero,mul_one] using c.centered
set_option maxHeartbeats 1000000 in
abbrev Z68 (c:Data n):c.moment 0 0 1=1-c.moment 1 0 0:=by
 simpa only [moment,pow_one,pow_zero,one_mul,mul_one,X] using c.sum_u
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 50000 in
def raw (c:Data n):ℕ → ℝ
 | 0=>c.moment 0 2 0
 | 1=>1-c.moment 1 0 0
 | 2=>c.moment 0 1 0
 | 3=>c.moment 1 2 0
 | 4=>c.moment 0 3 0
 | 5=>c.moment 2 2 0
 | 6=>c.moment 2 4 0
 | 7=>c.moment 2 6 0
 | 8=>c.moment 1 3 0
 | 9=>c.moment 1 5 0
 | 10=>c.moment 1 7 0
 | 11=>c.moment 1 4 0
 | 12=>c.moment 1 6 0
 | 13=>c.moment 0 5 0
 | 14=>c.moment 0 7 0
 | 15=>c.moment 0 1 1
 | 16=>c.moment 0 2 1
 | 17=>c.moment 0 3 1
 | 18=>c.moment 0 4 1
 | 19=>c.moment 0 5 1
 | 20=>c.moment 0 6 1
 | 21=>c.moment 0 7 1
 | 22=>c.moment 1 0 1
 | 23=>c.moment 1 1 1
 | 24=>c.moment 1 2 1
 | 25=>c.moment 1 3 1
 | 26=>c.moment 1 4 1
 | 27=>c.moment 1 5 1
 | 28=>c.moment 1 6 1
 | 29=>n
 | _=>0
set_option maxHeartbeats 1000000 in
abbrev raw_K (c:Data n):c.raw 0=c.K:=by
 simp only [raw,moment,pow_zero,one_mul,mul_one,K]
set_option maxHeartbeats 1000000 in
abbrev raw_Y (c:Data n):c.raw 2=c.Y:=by
 simp only [raw,moment,pow_zero,pow_one,one_mul,mul_one,Y]
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 50000 in
abbrev raw_bound (c:Data n) (i:ℕ) (hi:i<29) (hY:i ≠ 2) :
   |c.raw i| ≤ c.K:=by
 have hm (a b:ℕ) (hb:2 ≤ b) : |c.moment a b 0| ≤ c.K:=by
   simpa only [moment,pow_zero,mul_one] using c.Z66 a b hb
 have hu (a b:ℕ) : |c.moment a b 1| ≤ c.K:=by
   simpa only [moment,pow_one] using c.Za0 a b
 have ht : |1-c.moment 1 0 0| ≤ c.K:=by
   rw [←c.Z68]
   exact hu 0 0
 interval_cases i <;>
   first
   | contradiction
   | exact ht
   | simpa only [raw] using hm 0 2 (by norm_num)
   | simpa only [raw] using hm 1 2 (by norm_num)
   | simpa only [raw] using hm 0 3 (by norm_num)
   | simpa only [raw] using hm 2 2 (by norm_num)
   | simpa only [raw] using hm 2 4 (by norm_num)
   | simpa only [raw] using hm 2 6 (by norm_num)
   | simpa only [raw] using hm 1 3 (by norm_num)
   | simpa only [raw] using hm 1 5 (by norm_num)
   | simpa only [raw] using hm 1 7 (by norm_num)
   | simpa only [raw] using hm 1 4 (by norm_num)
   | simpa only [raw] using hm 1 6 (by norm_num)
   | simpa only [raw] using hm 0 5 (by norm_num)
   | simpa only [raw] using hm 0 7 (by norm_num)
   | simpa only [raw] using hu 0 1
   | simpa only [raw] using hu 0 2
   | simpa only [raw] using hu 0 3
   | simpa only [raw] using hu 0 4
   | simpa only [raw] using hu 0 5
   | simpa only [raw] using hu 0 6
   | simpa only [raw] using hu 0 7
   | simpa only [raw] using hu 1 0
   | simpa only [raw] using hu 1 1
   | simpa only [raw] using hu 1 2
   | simpa only [raw] using hu 1 3
   | simpa only [raw] using hu 1 4
   | simpa only [raw] using hu 1 5
   | simpa only [raw] using hu 1 6
end Data
export Data (moment Z6a Z69 Z6b moment_zero Z67 Z68 raw raw_K raw_Y raw_bound)
end FQ
namespace FP
open FV FQ
set_option maxHeartbeats 1000000 in
def varCode (i:ℕ):Zhr:= [([i],1)]
set_option maxHeartbeats 1000000 in
def constCode (q:ℚ):Zhr:= [([],q)]
@[simp] lemma eval_var (v:ℕ → ℝ) (i:ℕ):eval v (varCode i)=v i:=by
 simp [varCode,eval]
@[simp] lemma eval_const (v:ℕ → ℝ) (q:ℚ):eval v (constCode q)=(q:ℝ):=by
 simp [constCode,eval]
set_option maxHeartbeats 1000000 in
def baseCode (a b d:ℕ):Zhr:=
 match a,d with
 | 0,0=>match b with
   | 0=>varCode 29
   | 1=>varCode 2
   | 2=>varCode 0
   | 3=>varCode 4
   | 4=>add (varCode 0) (scale (-1) (varCode 5))
   | 5=>varCode 13
   | 6=>add (add (varCode 0) (scale (-1) (varCode 5))) (scale (-1) (varCode 6))
   | 7=>varCode 14
   | 8=>add (add (add (varCode 0) (scale (-1) (varCode 5)))
       (scale (-1) (varCode 6))) (scale (-1) (varCode 7))
   | _=> []
 | 1,0=>match b with
   | 0=>add (constCode 1) (scale (-1) (varCode 1))
   | 1=> []
   | 2=>varCode 3
   | 3=>varCode 8
   | 4=>varCode 11
   | 5=>varCode 9
   | 6=>varCode 12
   | 7=>varCode 10
   | _=> []
 | 0,1=>if b=0 then varCode 1 else varCode (14+b)
 | 1,1=>varCode (22+b)
 | _,_=> []
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev eval_base {n:ℕ} (c:Data n) (a b d:ℕ)
   (ha:a ≤ 1) (hd:d ≤ 1) (ht:a+b+d ≤ 8) :
   eval c.raw (baseCode a b d)=c.moment a b d:=by
 have h4:c.moment 0 4 0=c.moment 0 2 0-c.moment 2 2 0:=c.Z6b 2
 have h6:c.moment 0 6 0=c.moment 0 2 0-c.moment 2 2 0-c.moment 2 4 0:=by
   have h:=c.Z6b 4
   rw [h4] at h
   exact h
 have h8:c.moment 0 8 0=c.moment 0 2 0-c.moment 2 2 0-
     c.moment 2 4 0-c.moment 2 6 0:=by
   have h:=c.Z6b 6
   rw [h6] at h
   exact h
 have hb:b ≤ 8:=by omega
 interval_cases a <;> interval_cases d <;> interval_cases b <;>
   first | omega | (simp [baseCode,eval_add,eval_scale,raw,h4,h6,h8,
     moment_zero,Z67,Z68] <;> ring)
set_option maxHeartbeats 1000000 in
def Zf4:ℕ → ℕ → ℕ → ℕ → Zhr
 | 0,a,b,d=>baseCode a b d
 | fuel+1,a,b,d=>
     if 2 ≤ d then
       add (Zf4 fuel a (b+2) (d-2))
         (scale (-2) (Zf4 fuel (a+1) b (d-1)))
     else if 2 ≤ a then
       add (Zf4 fuel (a-2) b d)
         (scale (-1) (Zf4 fuel (a-2) (b+2) d))
     else baseCode a b d
set_option maxHeartbeats 1000000 in
def reduceCode (a b d:ℕ):Zhr:=Zf4 (a+2*d+1) a b d
set_option maxHeartbeats 1000000 in
abbrev Zf5 {n:ℕ} (c:Data n) (fuel a b d:ℕ)
   (hw:a+2*d<fuel) (ht:a+b+d ≤ 8) :
   eval c.raw (Zf4 fuel a b d)=c.moment a b d:=by
 induction fuel generalizing a b d with
 | zero=>omega
 | succ fuel ih=>
   simp only [Zf4]
   split_ifs with hd ha
   · rw [eval_add,eval_scale,
       ih a (b+2) (d-2) (by omega) (by omega),
       ih (a+1) b (d-1) (by omega) (by omega)]
     have h:=c.Z69 a b (d-2)
     have h0:d-2+2=d:=by omega
     have h1:d-2+1=d-1:=by omega
     rw [h0,h1] at h
     norm_num
     linarith
   · rw [eval_add,eval_scale,
       ih (a-2) b d (by omega) (by omega),
       ih (a-2) (b+2) d (by omega) (by omega)]
     have h:=c.Z6a (a-2) b d
     have h0:a-2+2=a:=by omega
     rw [h0] at h
     norm_num
     linarith
   · exact eval_base c a b d (by omega) (by omega) ht
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev eval_reduce {n:ℕ} (c:Data n) (a b d:ℕ) (ht:a+b+d ≤ 8) :
   eval c.raw (reduceCode a b d)=c.moment a b d:=by
 exact Zf5 c (a+2*d+1) a b d (by omega) ht
end FP
namespace FV
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z1u (v:ℕ → ℝ) {K:ℝ}
   (hK:0 ≤ K) (hK1:K ≤ 3/2)
   (hY : |v 2| ≤ 1) (hY2:(v 2)^2 ≤ K)
   (m:List ℕ) (hdegree:m.length ≤ 3) (hnil:m ≠ []) (hYsingle:m ≠ [2])
   (hraw : ∀ i ∈ m,i ≠ 2 → |v i| ≤ K) :
   |(m.map v).prod| ≤ (9/4:ℝ) * K:=by
 have hwide (i:ℕ) (hi:i ∈ m) : |v i| ≤ 3/2:=by
   by_cases he:i=2
   · subst i
     exact hY.trans (by norm_num)
   · exact (hraw i hi he).trans hK1
 have hYY : |v 2| * |v 2| ≤ K:=by simpa only [←pow_two,sq_abs] using hY2
 have hC:K ≤ (9/4:ℝ) * K:=by
   simpa only [one_mul] using
     mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 9/4 by norm_num) hK
 have hC15:(3/2:ℝ) * K ≤ (9/4:ℝ) * K:=
   mul_le_mul_of_nonneg_right (by norm_num) hK
 have hKsq:K * K ≤ (3/2:ℝ) * K:=mul_le_mul_of_nonneg_right hK1 hK
 cases m with
 | nil=>contradiction
 | cons a m=>
   cases m with
   | nil=>
     have ha:a ≠ 2:=by intro ha;subst a;exact hYsingle rfl
     simpa only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
       using (hraw a (by simp) ha).trans hC
   | cons b m=>
     cases m with
     | nil=>
       simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,abs_mul]
       by_cases ha:a=2
       · subst a
         by_cases hb:b=2
         · subst b
           exact hYY.trans hC
         · calc
             |v 2| * |v b| ≤ 1 * K:=
               mul_le_mul hY (hraw b (by simp) hb) (abs_nonneg _) (by norm_num)
             _ = K:=one_mul K
             _ ≤ (9/4:ℝ) * K:=hC
       · calc
           |v a| * |v b| ≤ K * (3/2):=
             mul_le_mul (hraw a (by simp) ha) (hwide b (by simp)) (abs_nonneg _) hK
           _ = (3/2:ℝ) * K:=mul_comm _ _
           _ ≤ (9/4:ℝ) * K:=hC15
     | cons d m=>
       have hm:m=[]:=by
         cases m with
         | nil=>rfl
         | cons e es=>simp only [List.length_cons] at hdegree;omega
       subst m
       simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,abs_mul]
       by_cases ha:a=2
       · subst a
         by_cases hb:b=2
         · subst b
           by_cases hd:d=2
           · subst d
             calc
               |v 2| * (|v 2| * |v 2|) = (|v 2| * |v 2|) * |v 2| :=(mul_assoc _ _ _).symm
               _ ≤ K * 1:=mul_le_mul hYY hY (abs_nonneg _) hK
               _ = K:=mul_one K
               _ ≤ (9/4:ℝ) * K:=hC
           · calc
               |v 2| * (|v 2| * |v d|) = (|v 2| * |v 2|) * |v d| :=(mul_assoc _ _ _).symm
               _ ≤ K * K:=mul_le_mul hYY (hraw d (by simp) hd) (abs_nonneg _) hK
               _ ≤ (3/2:ℝ) * K:=hKsq
               _ ≤ (9/4:ℝ) * K:=hC15
         · calc
             |v 2| * (|v b| * |v d|) = (|v 2| * |v b|) * |v d| :=(mul_assoc _ _ _).symm
             _ ≤ (1 * K) * (3/2):=
               mul_le_mul
                 (mul_le_mul hY (hraw b (by simp) hb) (abs_nonneg _) (by norm_num))
                 (hwide d (by simp)) (abs_nonneg _) (by simpa only [one_mul] using hK)
             _ = (3/2:ℝ) * K:=by ring
             _ ≤ (9/4:ℝ) * K:=hC15
       · calc
           |v a| * (|v b| * |v d|) ≤ K * ((3/2) * (3/2)):=
             mul_le_mul (hraw a (by simp) ha)
               (mul_le_mul (hwide b (by simp)) (hwide d (by simp)) (abs_nonneg _) (by norm_num))
               (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hK
           _ = (9/4:ℝ) * K:=by ring
def Z1h (p:Zhr):ℚ:=(p.map fun a=> |a.2|).sum
abbrev Z9r (v:ℕ → ℝ) {K:ℝ}
   (hK:0 ≤ K) (hK1:K ≤ 3/2)
   (hY : |v 2| ≤ 1) (hY2:(v 2)^2 ≤ K)
   (p:Zhr)
   (hp : ∀ a ∈ p,a.1.length ≤ 3 ∧ a.1 ≠ [] ∧ a.1 ≠ [2] ∧
     ∀ i ∈ a.1,i ≠ 2 → |v i| ≤ K) :
   |eval v p| ≤ (Z1h p:ℝ) * ((9/4:ℝ) * K):=by
 revert hp
 induction p with
 | nil=>intro hp;simp [Z1h]
 | cons a p ih=>
   intro hp
   have ha:=hp a (by simp)
   have hm:=Z1u v hK hK1 hY hY2 a.1 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
   have ht:=ih (fun b hb=>hp b (by simp [hb]))
   have he:=abs_add_le ((a.2:ℝ) * (a.1.map v).prod) (eval v p)
   have hmul:=mul_le_mul_of_nonneg_left hm (abs_nonneg (a.2:ℝ))
   rw [eval_cons]
   simp only [abs_mul] at he
   have hmass:(Z1h (a::p):ℝ)=abs (a.2:ℝ)+(Z1h p:ℝ):=by
     simp [Z1h,Rat.cast_abs]
   rw [hmass]
   calc
     _ ≤ abs (a.2:ℝ) * |(a.1.map v).prod|+|eval v p| :=he
     _ ≤ abs (a.2:ℝ) * ((9/4:ℝ) * K)+(Z1h p:ℝ) * ((9/4:ℝ) * K):=
       add_le_add hmul ht
     _ = (abs (a.2:ℝ)+(Z1h p:ℝ)) * ((9/4:ℝ) * K):=
       (add_mul _ _ _).symm
end FV
namespace FU
open FV FQ FP
structure Zht where
 a:ℕ
 b:ℕ
 d:ℕ
deriving DecidableEq,Repr
def Zht.degree (e:Zht):ℕ:=e.a+e.b+e.d
def Zht.add (e f:Zht):Zht:= ⟨e.a+f.a,e.b+f.b,e.d+f.d⟩
def Zht.value {n:ℕ} (c:Data n) (i:Fin n) (e:Zht):ℝ:=
 (c.x i)^e.a*(c.y i)^e.b*(c.u i)^e.d
abbrev Zht.value_add {n:ℕ} (c:Data n) (i:Fin n) (e f:Zht) :
   (e.add f).value c i=e.value c i*f.value c i:=by
 simp only [Zht.add,Zht.value,pow_add]
 ring
abbrev Zhu:=List (ℚ × Zht)
def pointValue {n:ℕ} (c:Data n) (i:Fin n) (w:Zhu):ℝ:=
 (w.map fun a=>(a.1:ℝ)*a.2.value c i).sum
def shift (w:Zhu) (e:Zht):Zhu:=
 w.map fun a=>(a.1,a.2.add e)
abbrev Z7h {n:ℕ} (c:Data n) (i:Fin n) (w:Zhu) (e:Zht) :
   pointValue c i (shift w e)=pointValue c i w*e.value c i:=by
 induction w with
 | nil=>simp [pointValue,shift]
 | cons a w ih=>
   simp only [shift,List.map_cons,pointValue,List.sum_cons,List.map_map,
     Function.comp_apply] at ih ⊢
   simp only [Zht.value_add]
   rw [ih]
   ring
def pointScale (q:ℚ) (w:Zhu):Zhu:=w.map fun a=>(q*a.1,a.2)
abbrev Z7g {n:ℕ} (c:Data n) (i:Fin n) (q:ℚ) (w:Zhu) :
   pointValue c i (pointScale q w)=(q:ℝ)*pointValue c i w:=by
 induction w with
 | nil=>simp [pointValue,pointScale]
 | cons a w ih=>
   simp only [pointScale,List.map_cons,pointValue,List.sum_cons,Rat.cast_mul] at ih ⊢
   rw [ih]
   ring
def pointMul (p q:Zhu):Zhu:=
 p.flatMap fun a=>pointScale a.1 (shift q a.2)
abbrev Z7f {n:ℕ} (c:Data n) (i:Fin n) (p q:Zhu) :
   pointValue c i (pointMul p q)=pointValue c i p*pointValue c i q:=by
 induction p with
 | nil=>simp [pointMul,pointValue]
 | cons a p ih=>
   have happ (s t:Zhu):pointValue c i (s++t)=pointValue c i s+pointValue c i t:=by
     simp [pointValue]
   rw [pointMul,List.flatMap_cons,happ,Z7g,Z7h]
   change (a.1:ℝ)*(pointValue c i q*a.2.value c i)+pointValue c i (pointMul p q)=_
   rw [ih]
   simp only [pointValue,List.map_cons,List.sum_cons]
   ring
def integral (w:Zhu):Zhr:=
 Zj (w.map fun a=>scale a.1 (reduceCode a.2.a a.2.b a.2.d))
abbrev eval_integral {n:ℕ} (c:Data n) (w:Zhu)
   (hw : ∀ a ∈ w,a.2.degree ≤ 8) :
   eval c.raw (integral w)=∑ i,pointValue c i w:=by
 rw [integral,Z2x]
 revert hw
 induction w with
 | nil=>intro hw;simp [pointValue]
 | cons a w ih=>
   intro hw
   have ha:=hw a (by simp)
   have ht:=ih (fun b hb=>hw b (by simp [hb]))
   simp only [List.map_cons,List.sum_cons,eval_scale]
   rw [eval_reduce c a.2.a a.2.b a.2.d ha,ht]
   simp only [pointValue,List.map_cons,List.sum_cons,Finset.sum_add_distrib,
     moment,Zht.value,←Finset.mul_sum]
abbrev Z38 {n:ℕ} (c:Data n) (w:Zhu) (e:Zht)
   (hw : ∀ a ∈ shift w e,a.2.degree ≤ 8) :
   eval c.raw (integral (shift w e))=∑ i,pointValue c i w*e.value c i:=by
 rw [eval_integral c _ hw]
 exact Finset.sum_congr rfl (fun i _=>Z7h c i w e)
def gramMatrix {r:ℕ} (w:Zhu) (f:Fin r → Zht) :
   Fin r → Fin r → Zhr:=fun i j=>integral (shift w ((f i).add (f j)))
abbrev Z8x {ι κ:Type*} [Fintype ι] [Fintype κ]
   (w:ι → ℝ) (f:κ → ι → ℝ) (a:κ → ℝ) :
   (∑ i,∑ j,a i*a j*(∑ k,w k*f i k*f j k))=
     ∑ k,w k*(∑ i,a i*f i k)^2:=by
 simp_rw [Finset.mul_sum]
 calc
   _ = ∑ i,∑ k,∑ j,a i*a j*(w k*f i k*f j k):=
     Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
   _ = ∑ k,∑ i,∑ j,a i*a j*(w k*f i k*f j k):=Finset.sum_comm
   _ = _:=by
     apply Finset.sum_congr rfl
     intro k hk
     rw [pow_two,Finset.sum_mul_sum,Finset.mul_sum]
     apply Finset.sum_congr rfl
     intro i hi
     rw [Finset.mul_sum]
     exact Finset.sum_congr rfl (fun j _=>by ring)
abbrev Z4p {n r:ℕ} (c:Data n) (w:Zhu)
   (f:Fin r → Zht) (hw : ∀ i,0 ≤ pointValue c i w)
   (hdegree : ∀ i j,∀ a ∈ shift w ((f i).add (f j)),a.2.degree ≤ 8)
   (a:Fin r → ℝ) :
   0 ≤ ∑ i,∑ j,a i*a j*eval c.raw (gramMatrix w f i j):=by
 have he (i j:Fin r):eval c.raw (gramMatrix w f i j)=
     ∑ k,pointValue c k w*(f i).value c k*(f j).value c k:=by
   rw [gramMatrix,Z38 c w _ (hdegree i j)]
   exact Finset.sum_congr rfl (fun k _=>by rw [Zht.value_add];ring)
 simp_rw [he]
 rw [Z8x]
 exact Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (sq_nonneg _))
def Zb0:Fin 13 → Zhu
 | ⟨0,_⟩ => [(1,⟨0,0,0⟩)]
 | ⟨1,_⟩ => [(1,⟨2,0,0⟩)]
 | ⟨2,_⟩ => [(1,⟨0,0,0⟩),(1,⟨1,0,0⟩)]
 | ⟨3,_⟩ => [(1,⟨0,0,0⟩),(-1,⟨1,0,0⟩)]
 | ⟨4,_⟩ => [(1,⟨0,0,0⟩),(1,⟨0,1,0⟩)]
 | ⟨5,_⟩ => [(1,⟨0,0,0⟩),(-1,⟨0,1,0⟩)]
 | ⟨6,_⟩ => [(1,⟨0,2,0⟩)]
 | ⟨7,_⟩ => [(1,⟨0,0,0⟩),(1,⟨1,0,0⟩),(1,⟨0,0,1⟩)]
 | ⟨8,_⟩ => [(1,⟨0,0,0⟩),(-1,⟨1,0,0⟩),(-1,⟨0,0,1⟩)]
 | ⟨9,_⟩ => [(1,⟨1,0,1⟩)]
 | ⟨10,_⟩ => [(1,⟨0,2,0⟩),(-1,⟨1,0,1⟩)]
 | ⟨11,_⟩ => [(1/2,⟨0,0,1⟩),(1/2,⟨0,2,0⟩),(-1/2,⟨1,0,1⟩)]
 | ⟨12,_⟩ => [(-1/2,⟨0,0,1⟩),(1/2,⟨0,2,0⟩),(-1/2,⟨1,0,1⟩)]
abbrev Zb1 {n:ℕ} (c:Data n) (j:Fin 13) (i:Fin n) :
   0 ≤ pointValue c i (Zb0 j):=by
 have hx:=c.Z7l i
 have hy:=c.Z7m i
 have hr:=c.Za1 i
 have hu:=c.Zd4 i
 have hdplus:0 ≤ (c.u i+(c.y i)^2-c.x i*c.u i)/2:=by
   rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
 have hdminus:0 ≤ (-c.u i+(c.y i)^2-c.x i*c.u i)/2:=by
   rcases c.signs i with hs | hs <;> dsimp [u] <;> rw [hs] <;> nlinarith [c.circle i]
 have hsp:0 ≤ 1+c.x i+c.u i:=by
   dsimp [u]
   rcases c.signs i with hs | hs <;> rw [hs] <;> linarith
 have hsm:0 ≤ 1-c.x i-c.u i:=by
   dsimp [u]
   rcases c.signs i with hs | hs <;> rw [hs] <;> linarith
 fin_cases j <;> norm_num [Zb0,pointValue,Zht.value] <;>
   nlinarith [sq_nonneg (c.x i),sq_nonneg (c.y i),sq_nonneg (c.u i)]
end FU
namespace FV
abbrev Bounded (b:ℕ) (p:Zhr):Prop:= ∀ a ∈ p,∀ i ∈ a.1,i<b
abbrev Zr (b:ℕ) (a:List ℕ × ℚ) (p:Zhr) :
   Bounded b (a::p) ↔ (∀ i ∈ a.1,i<b) ∧ Bounded b p:=by simp [Bounded]
abbrev Zp {b:ℕ} {p q:Zhr} (hp:Bounded b p) (hq:Bounded b q) :
   Bounded b (p++q):=by
 intro a ha
 rcases List.mem_append.mp ha with ha | ha
 · exact hp a ha
 · exact hq a ha
abbrev Zs (b fuel:ℕ) (p q:Zhr) (hp:Bounded b p) (hq:Bounded b q) :
   Bounded b (merge fuel p q):=by
 induction fuel generalizing p q with
 | zero=>exact Zp hp hq
 | succ fuel ih=>
   cases p with
   | nil=>exact hq
   | cons a p=>
     obtain ⟨ha,hp⟩:=(Zr b a p).mp hp
     cases q with
     | nil=>exact (Zr b a p).mpr ⟨ha,hp⟩
     | cons c q=>
       obtain ⟨hc,hq⟩:=(Zr b c q).mp hq
       by_cases he:a.1=c.1
       · simp only [merge,he,if_true]
         apply (Zr _ _ _).mpr
         exact ⟨by simpa only [he] using ha,ih p q hp hq⟩
       · by_cases hl:encode a.1<encode c.1
         · simp only [merge,he,hl,if_false,if_true]
           apply (Zr _ _ _).mpr
           exact ⟨ha,ih p (c::q) hp ((Zr _ _ _).mpr ⟨hc,hq⟩)⟩
         · simp only [merge,he,hl,if_false]
           apply (Zr _ _ _).mpr
           exact ⟨hc,ih (a::p) q ((Zr _ _ _).mpr ⟨ha,hp⟩) hq⟩
abbrev bounded_add {b:ℕ} {p q:Zhr} (hp:Bounded b p) (hq:Bounded b q) :
   Bounded b (add p q):=Zs b _ p q hp hq
abbrev Zv {b:ℕ} (r:ℚ) {p:Zhr} (hp:Bounded b p) :
   Bounded b (scale r p):=by
 intro a ha
 obtain ⟨c,hc,rfl⟩:=List.mem_map.mp ha
 exact hp c hc
abbrev Z33 (v w:ℕ → ℝ) (b:ℕ) (p:Zhr)
   (hv : ∀ i,i<b → v i=w i) (hp:Bounded b p):eval v p=eval w p:=by
 revert hp
 induction p with
 | nil=>intro hp;rfl
 | cons a p ih=>
   intro hp
   obtain ⟨ha,hp⟩:=(Zr b a p).mp hp
   have hm:a.1.map v=a.1.map w:=List.map_congr_left (fun i hi=>hv i (ha i hi))
   rw [eval_cons,eval_cons,hm,ih hp]
end FV
namespace FP
open FV FQ
abbrev Zq (a b d:ℕ) (ha:a ≤ 1) (hd:d ≤ 1) (ht:a+b+d ≤ 8) :
   Bounded 30 (baseCode a b d):=by
 have hb:b ≤ 8:=by omega
 interval_cases a <;> interval_cases d <;> interval_cases b <;>
   first | omega | decide +kernel
abbrev Zf6 (fuel a b d:ℕ)
   (hw:a+2*d<fuel) (ht:a+b+d ≤ 8):Bounded 30 (Zf4 fuel a b d):=by
 induction fuel generalizing a b d with
 | zero=>omega
 | succ fuel ih=>
   simp only [Zf4]
   split_ifs with hd ha
   · exact bounded_add (ih a (b+2) (d-2) (by omega) (by omega))
       (Zv (-2) (ih (a+1) b (d-1) (by omega) (by omega)))
   · exact bounded_add (ih (a-2) b d (by omega) (by omega))
       (Zv (-1) (ih (a-2) (b+2) d (by omega) (by omega)))
   · exact Zq a b d (by omega) (by omega) ht
abbrev Zu (a b d:ℕ) (ht:a+b+d ≤ 8):Bounded 30 (reduceCode a b d):=by
 exact Zf6 (a+2*d+1) a b d (by omega) ht
abbrev Z3i {n:ℕ} (c:Data n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (a b d:ℕ) (ht:a+b+d ≤ 8) :
   eval v (reduceCode a b d)=c.moment a b d:=by
 rw [Z33 v c.raw 30 _ hv (Zu a b d ht)]
 exact eval_reduce c a b d ht
end FP
namespace Fg
open FV FP FQ FU
abbrev Z5 (r:ℕ):=Fin r → Zht
abbrev Zhs (r:ℕ):=List (Zhr × Z5 r)
def Z89:List Zhr → Zhr
 | []=>constCode 1
 | p::ps=>mul p (Z89 ps)
abbrev Z3f (v:ℕ → ℝ) (ps:List Zhr) :
   eval v (Z89 ps)=(ps.map (eval v)).prod:=by
 induction ps with
 | nil=>simp [Z89]
 | cons p ps ih=>simp only [Z89,eval_mul,ih,List.map_cons,List.prod_cons]
def Z6d {n r:ℕ} (c:Data n) (x:Fin r → Fin n)
   (e:Z5 r):ℝ:= ∏ j,(e j).value c (x j)
def value {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (p:Zhs r):ℝ:=
 (p.map fun a=>eval v a.1*Z6d c x a.2).sum
def Z6c {r:ℕ} (e:Z5 r):Zhr:=
 Z89 (List.ofFn fun j=>reduceCode (e j).a (e j).b (e j).d)
abbrev Z3b {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (e:Z5 r)
   (he : ∀ j,(e j).degree ≤ 8) :
   eval v (Z6c e)=∑ x:Fin r → Fin n,Z6d c x e:=by
 have hmoment (j:Fin r) :
     eval v (reduceCode (e j).a (e j).b (e j).d)=∑ i,(e j).value c i:=by
   rw [Z3i c v hv _ _ _ (he j)]
   rfl
 simp only [Z6c,Z3f,List.map_ofFn,List.prod_ofFn,
   Function.comp_apply,hmoment]
 exact Fintype.prod_sum (fun j i=>(e j).value c i)
def integral {r:ℕ} (p:Zhs r):Zhr:=
 Zj (p.map fun a=>mul a.1 (Z6c a.2))
abbrev eval_integral {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (p:Zhs r)
   (hp : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8) :
   eval v (integral p)=∑ x:Fin r → Fin n,value c v x p:=by
 rw [integral,Z2x]
 revert hp
 induction p with
 | nil=>intro hp;simp [value]
 | cons a p ih=>
   intro hp
   have ha:=hp a (by simp)
   have ht:=ih (fun b hb=>hp b (by simp [hb]))
   simp only [List.map_cons,List.sum_cons,eval_mul]
   rw [Z3b c v hv a.2 ha,ht]
   simp only [value,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.mul_sum]
def Z26 (j:ℕ) (e:Zht):List ℕ:=
 List.replicate e.a (31+3*j)++List.replicate e.b (32+3*j)++List.replicate e.d (33+3*j)
def Z27 {r:ℕ} (e:Z5 r):List ℕ:=
 (List.ofFn fun j=>Z26 j.val (e j)).flatten
def encode {r:ℕ} (p:Zhs r):Zhr:=
 Zj (p.map fun a=>mul a.1 [(Z27 a.2,1)])
def environment {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i:ℕ):ℝ:=
 if i<31 then v i else
   if hj:(i-31)/3<r then
     match (i-31)%3 with
     | 0=>c.x (x ⟨(i-31)/3,hj⟩)
     | 1=>c.y (x ⟨(i-31)/3,hj⟩)
     | _=>c.u (x ⟨(i-31)/3,hj⟩)
   else 0
abbrev Z2t {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i:ℕ) (hi:i<31):environment c v x i=v i:=by
 simp only [environment,if_pos hi]
abbrev Z2u {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment c v x (31+3*j.val)=c.x (x j):=by
 have hn : ¬31+3*j.val<31:=by omega
 have hd:(31+3*j.val-31)/3=j.val:=by omega
 have hm:(31+3*j.val-31)%3=0:=by omega
 simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
abbrev Z2v {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment c v x (32+3*j.val)=c.y (x j):=by
 have hn : ¬32+3*j.val<31:=by omega
 have hd:(32+3*j.val-31)/3=j.val:=by omega
 have hm:(32+3*j.val-31)%3=1:=by omega
 simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
abbrev environment_u {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment c v x (33+3*j.val)=c.u (x j):=by
 have hn : ¬33+3*j.val<31:=by omega
 have hd:(33+3*j.val-31)/3=j.val:=by omega
 have hm:(33+3*j.val-31)%3=2:=by omega
 simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
abbrev Z29 {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r) (e:Zht) :
   ((Z26 j.val e).map (environment c v x)).prod=e.value c (x j):=by
 simp only [Z26,List.map_append,List.prod_append,List.map_replicate,
   List.prod_replicate,Z2u,Z2v,environment_u,Zht.value]
abbrev Z2b {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (e:Z5 r) :
   ((Z27 e).map (environment c v x)).prod=Z6d c x e:=by
 simp only [Z27,List.map_flatten,List.prod_flatten,List.map_map,
   List.map_ofFn,List.prod_ofFn,Function.comp_apply,Z29,Z6d]
abbrev eval_encode {n r:ℕ} (c:Data n) (v:ℕ → ℝ) (x:Fin r → Fin n)
   (p:Zhs r) (hp : ∀ a ∈ p,Bounded 31 a.1) :
   eval (environment c v x) (encode p)=value c v x p:=by
 rw [encode,Z2x]
 simp only [List.map_map,Function.comp_apply]
 unfold value
 congr 1
 apply List.map_congr_left
 intro a ha
 change eval (environment c v x) (mul a.1 [(Z27 a.2,1)])=
   eval v a.1*Z6d c x a.2
 have hc:eval (environment c v x) a.1=eval v a.1:=
   Z33 _ _ 31 _ (fun i hi=>Z2t c v x i hi) (hp a ha)
 rw [eval_mul,hc]
 simp only [eval_cons,eval_nil,Rat.cast_one,one_mul,add_zero,Z2b]
abbrev Z5d {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (p:Zhs r) (q:Zhr)
   (hdegree : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8)
   (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck:encode p=q) :
   eval v (integral p)=∑ x:Fin r → Fin n,eval (environment c v x) q:=by
 rw [eval_integral c v hv p hdegree]
 apply Finset.sum_congr rfl
 intro x hx
 rw [←hcheck,eval_encode c v x p hcoefficients]
end Fg
namespace FQ
def Z6z {n:ℕ} (c:Data n) (inverse:ℝ):ℕ → ℝ:=
 Function.update c.raw 30 inverse
abbrev Z72 {n:ℕ} (c:Data n) (inverse:ℝ) (i:ℕ) (hi:i<30) :
   Z6z c inverse i=c.raw i:=by
 simp [Z6z,ne_of_lt hi]
abbrev Z70 {n:ℕ} (c:Data n) (inverse:ℝ) :
   Z6z c inverse 29=(n:ℝ):=by simp [Z6z,raw]
abbrev Z71 {n:ℕ} (c:Data n) (inverse:ℝ) :
   Z6z c inverse 30=inverse:=by simp [Z6z]
abbrev Z73 {n:ℕ} (c:Data n) (hn:0 < n) :
   Z6z c (1/(n:ℝ)) 29*Z6z c (1/(n:ℝ)) 30=1:=by
 rw [Z70,Z71]
 exact mul_one_div_cancel (by exact_mod_cast hn.ne':(n:ℝ) ≠ 0)
end FQ
namespace FK
open FV FP
def powerCode (p:Zhr):ℕ → Zhr
 | 0=>constCode 1
 | k+1=>mul (powerCode p k) p
abbrev Z3e (v:ℕ → ℝ) (p:Zhr) (k:ℕ) :
   eval v (powerCode p k)=(eval v p)^k:=by
 induction k with
 | zero=>simp [powerCode]
 | succ k ih=>rw [powerCode,eval_mul,ih,pow_succ]
def risingCode (d:Zhr):ℕ → Zhr
 | 0=>constCode 1
 | k+1=>scale (1/(k+1:ℚ)) (mul (risingCode d k) (add d (constCode k)))
def risingValue (d:ℝ):ℕ → ℝ
 | 0=>1
 | k+1=>(1/(k+1:ℝ))*(risingValue d k*(d+k))
abbrev Z3k (v:ℕ → ℝ) (d:Zhr) (k:ℕ) :
   eval v (risingCode d k)=risingValue (eval v d) k:=by
 induction k with
 | zero=>simp [risingCode,risingValue]
 | succ k ih=>
   rw [risingCode,eval_scale,eval_mul,eval_add,eval_const,ih,risingValue]
   push_cast
   ring
def Zn (d t:Zhr) (order:ℕ):Zhr:=
 mul t (Zj ((List.range (order+1)).map fun (j:ℕ)=>
   mul (risingCode d j) (powerCode (subCode (constCode 1) t) j)))
def logFiveCode (t:Zhr):Zhr:=
 mul t (Zj ((List.range 5).map fun (j:ℕ)=>
   scale (1/((j:ℚ)+1)) (powerCode (subCode (constCode 1) t) (j+1))))
def Z14 {r:ℕ} (i j:Fin r):Zhr:=
 scale (1/2) (Zj [constCode 1,
   mul (varCode (31+3*i.val)) (varCode (31+3*j.val)),
   mul (varCode (32+3*i.val)) (varCode (32+3*j.val))])
end FK
namespace FD
def signed (a:ℕ):ℤ:=if a%2=0 then (a/2:ℕ) else -((a/2:ℕ):ℤ)-1
end FD
namespace Fh
open FV FU FP Fg FK
def qSeven:Zhs 2:= [([([],(1104996844982809217/2048000000000000000))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(492303774337355249/1024000000000000000))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-28817242548569981/1024000000000000000))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(13369878569661581/1024000000000000000))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-18166470131029/2048000000000000))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([],(5649772210750019/1024000000000000000))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([],(-2516344551018419/1024000000000000000))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(676574882233151/1024000000000000000))],![⟨0,7,0⟩,⟨0,7,0⟩]),([([],(-163200652603417/2048000000000000000))],![⟨0,8,0⟩,⟨0,8,0⟩]),([([],(492303774337355249/1024000000000000000))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-28817242548569981/512000000000000000))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(40109635708984743/1024000000000000000))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-18166470131029/512000000000000))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([],(5649772210750019/204800000000000000))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([],(-7549033653055257/512000000000000000))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([],(4736024175632057/1024000000000000000))],![⟨1,6,0⟩,⟨1,6,0⟩]),([([],(-163200652603417/256000000000000000))],![⟨1,7,0⟩,⟨1,7,0⟩]),([([],(-28817242548569981/1024000000000000000))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(40109635708984743/1024000000000000000))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(-54499410393087/1024000000000000))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([],(5649772210750019/102400000000000000))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([],(-7549033653055257/204800000000000000))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([],(14208072526896171/1024000000000000000))],![⟨2,5,0⟩,⟨2,5,0⟩]),([([],(-1142404568223919/512000000000000000))],![⟨2,6,0⟩,⟨2,6,0⟩]),([([],(13369878569661581/1024000000000000000))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([],(-18166470131029/512000000000000))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([],(5649772210750019/102400000000000000))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([],(-2516344551018419/51200000000000000))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([],(4736024175632057/204800000000000000))],![⟨3,4,0⟩,⟨3,4,0⟩]),([([],(-1142404568223919/256000000000000000))],![⟨3,5,0⟩,⟨3,5,0⟩]),([([],(-18166470131029/2048000000000000))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([],(5649772210750019/204800000000000000))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([],(-7549033653055257/204800000000000000))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([],(4736024175632057/204800000000000000))],![⟨4,3,0⟩,⟨4,3,0⟩]),([([],(-1142404568223919/204800000000000000))],![⟨4,4,0⟩,⟨4,4,0⟩]),([([],(5649772210750019/1024000000000000000))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([],(-7549033653055257/512000000000000000))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([],(14208072526896171/1024000000000000000))],![⟨5,2,0⟩,⟨5,2,0⟩]),([([],(-1142404568223919/256000000000000000))],![⟨5,3,0⟩,⟨5,3,0⟩]),([([],(-2516344551018419/1024000000000000000))],![⟨6,0,0⟩,⟨6,0,0⟩]),([([],(4736024175632057/1024000000000000000))],![⟨6,1,0⟩,⟨6,1,0⟩]),([([],(-1142404568223919/512000000000000000))],![⟨6,2,0⟩,⟨6,2,0⟩]),([([],(676574882233151/1024000000000000000))],![⟨7,0,0⟩,⟨7,0,0⟩]),([([],(-163200652603417/256000000000000000))],![⟨7,1,0⟩,⟨7,1,0⟩]),([([],(-163200652603417/2048000000000000000))],![⟨8,0,0⟩,⟨8,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8h : ∀ a ∈ qSeven,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8g : ∀ a ∈ qSeven,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8k : ∀ a ∈ qSeven,∀ j,(a.2 j).d=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8i:Fg.encode qSeven=Zn (constCode (11/100)) (Z14 (0:Fin 2) 1) 7:=by
 decide +kernel
def logFive:Zhs 2:= [([([],(661/1920))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-269/1920))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-9/32))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(23/192))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-23/384))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([],(13/640))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([],(-1/320))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(-269/1920))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-9/16))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(23/64))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-23/96))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([],(13/128))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([],(-3/160))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([],(-9/32))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(23/64))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(-23/64))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([],(13/64))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([],(-3/64))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([],(23/192))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([],(-23/96))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([],(13/64))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([],(-1/16))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([],(-23/384))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([],(13/128))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([],(-3/64))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([],(13/640))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([],(-3/160))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([],(-1/320))],![⟨6,0,0⟩,⟨6,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z5u : ∀ a ∈ logFive,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z5t : ∀ a ∈ logFive,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z5x : ∀ a ∈ logFive,∀ j,(a.2 j).d=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z5v:Fg.encode logFive=logFiveCode (Z14 (0:Fin 2) 1):=by
 decide +kernel
def jTwo:Zhs 2:= [([([],(1/8))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-1/8))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(-1/8))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(1/8))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([],(-1/8))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(-1/4))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(3/8))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([],(-1/8))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([],(3/8))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([],(1/8))],![⟨3,0,0⟩,⟨3,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev jTwo_degree : ∀ a ∈ jTwo,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z5g : ∀ a ∈ jTwo,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z5j : ∀ a ∈ jTwo,∀ j,(a.2 j).d=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z5h:Fg.encode jTwo=mul (Z14 (0:Fin 2) 1) (powerCode (subCode (constCode 1) (Z14 (0:Fin 2) 1)) 2):=by
 decide +kernel
def qFive:Zhs 2:= [([([],(1/2)),([30],(661/2880)),([30,30],(11/216)),([30,30,30],(35/5184)),([30,30,30,30],(1/1944)),([30,30,30,30,30],(1/58320))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(1/2)),([30],(-269/2880)),([30,30],(-149/1728)),([30,30,30],(-1/54)),([30,30,30,30],(-7/3888)),([30,30,30,30,30],(-1/14580))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([30],(-3/16)),([30,30],(-1/1728)),([30,30,30],(59/5184)),([30,30,30,30],(7/3888)),([30,30,30,30,30],(1/11664))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([30],(23/288)),([30,30],(59/864)),([30,30,30],(7/648)),([30,30,30,30],(1/1944))],![⟨0,3,0⟩,⟨0,3,0⟩]),([([30],(-23/576)),([30,30],(-41/864)),([30,30,30],(-29/1728)),([30,30,30,30],(-1/486)),([30,30,30,30,30],(-1/11664))],![⟨0,4,0⟩,⟨0,4,0⟩]),([([30],(13/960)),([30,30],(31/1728)),([30,30,30],(5/648)),([30,30,30,30],(5/3888)),([30,30,30,30,30],(1/14580))],![⟨0,5,0⟩,⟨0,5,0⟩]),([([30],(-1/480)),([30,30],(-5/1728)),([30,30,30],(-7/5184)),([30,30,30,30],(-1/3888)),([30,30,30,30,30],(-1/58320))],![⟨0,6,0⟩,⟨0,6,0⟩]),([([],(1/2)),([30],(-269/2880)),([30,30],(-149/1728)),([30,30,30],(-1/54)),([30,30,30,30],(-7/3888)),([30,30,30,30,30],(-1/14580))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([30],(-3/8)),([30,30],(-1/864)),([30,30,30],(59/2592)),([30,30,30,30],(7/1944)),([30,30,30,30,30],(1/5832))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([30],(23/96)),([30,30],(59/288)),([30,30,30],(7/216)),([30,30,30,30],(1/648))],![⟨1,2,0⟩,⟨1,2,0⟩]),([([30],(-23/144)),([30,30],(-41/216)),([30,30,30],(-29/432)),([30,30,30,30],(-2/243)),([30,30,30,30,30],(-1/2916))],![⟨1,3,0⟩,⟨1,3,0⟩]),([([30],(13/192)),([30,30],(155/1728)),([30,30,30],(25/648)),([30,30,30,30],(25/3888)),([30,30,30,30,30],(1/2916))],![⟨1,4,0⟩,⟨1,4,0⟩]),([([30],(-1/80)),([30,30],(-5/288)),([30,30,30],(-7/864)),([30,30,30,30],(-1/648)),([30,30,30,30,30],(-1/9720))],![⟨1,5,0⟩,⟨1,5,0⟩]),([([30],(-3/16)),([30,30],(-1/1728)),([30,30,30],(59/5184)),([30,30,30,30],(7/3888)),([30,30,30,30,30],(1/11664))],![⟨2,0,0⟩,⟨2,0,0⟩]),([([30],(23/96)),([30,30],(59/288)),([30,30,30],(7/216)),([30,30,30,30],(1/648))],![⟨2,1,0⟩,⟨2,1,0⟩]),([([30],(-23/96)),([30,30],(-41/144)),([30,30,30],(-29/288)),([30,30,30,30],(-1/81)),([30,30,30,30,30],(-1/1944))],![⟨2,2,0⟩,⟨2,2,0⟩]),([([30],(13/96)),([30,30],(155/864)),([30,30,30],(25/324)),([30,30,30,30],(25/1944)),([30,30,30,30,30],(1/1458))],![⟨2,3,0⟩,⟨2,3,0⟩]),([([30],(-1/32)),([30,30],(-25/576)),([30,30,30],(-35/1728)),([30,30,30,30],(-5/1296)),([30,30,30,30,30],(-1/3888))],![⟨2,4,0⟩,⟨2,4,0⟩]),([([30],(23/288)),([30,30],(59/864)),([30,30,30],(7/648)),([30,30,30,30],(1/1944))],![⟨3,0,0⟩,⟨3,0,0⟩]),([([30],(-23/144)),([30,30],(-41/216)),([30,30,30],(-29/432)),([30,30,30,30],(-2/243)),([30,30,30,30,30],(-1/2916))],![⟨3,1,0⟩,⟨3,1,0⟩]),([([30],(13/96)),([30,30],(155/864)),([30,30,30],(25/324)),([30,30,30,30],(25/1944)),([30,30,30,30,30],(1/1458))],![⟨3,2,0⟩,⟨3,2,0⟩]),([([30],(-1/24)),([30,30],(-25/432)),([30,30,30],(-35/1296)),([30,30,30,30],(-5/972)),([30,30,30,30,30],(-1/2916))],![⟨3,3,0⟩,⟨3,3,0⟩]),([([30],(-23/576)),([30,30],(-41/864)),([30,30,30],(-29/1728)),([30,30,30,30],(-1/486)),([30,30,30,30,30],(-1/11664))],![⟨4,0,0⟩,⟨4,0,0⟩]),([([30],(13/192)),([30,30],(155/1728)),([30,30,30],(25/648)),([30,30,30,30],(25/3888)),([30,30,30,30,30],(1/2916))],![⟨4,1,0⟩,⟨4,1,0⟩]),([([30],(-1/32)),([30,30],(-25/576)),([30,30,30],(-35/1728)),([30,30,30,30],(-5/1296)),([30,30,30,30,30],(-1/3888))],![⟨4,2,0⟩,⟨4,2,0⟩]),([([30],(13/960)),([30,30],(31/1728)),([30,30,30],(5/648)),([30,30,30,30],(5/3888)),([30,30,30,30,30],(1/14580))],![⟨5,0,0⟩,⟨5,0,0⟩]),([([30],(-1/80)),([30,30],(-5/288)),([30,30,30],(-7/864)),([30,30,30,30],(-1/648)),([30,30,30,30,30],(-1/9720))],![⟨5,1,0⟩,⟨5,1,0⟩]),([([30],(-1/480)),([30,30],(-5/1728)),([30,30,30],(-7/5184)),([30,30,30,30],(-1/3888)),([30,30,30,30,30],(-1/58320))],![⟨6,0,0⟩,⟨6,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8c : ∀ a ∈ qFive,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8b : ∀ a ∈ qFive,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8d:Fg.encode qFive=Zn (scale (2/3) (varCode 30)) (Z14 (0:Fin 2) 1) 5:=by
 decide +kernel
def weight:Zhs 2:= [([([],(1/4))],![⟨0,0,0⟩,⟨0,0,0⟩]),([([],(-1/2))],![⟨0,1,0⟩,⟨0,1,0⟩]),([([],(1/4))],![⟨0,2,0⟩,⟨0,2,0⟩]),([([],(-1/2))],![⟨1,0,0⟩,⟨1,0,0⟩]),([([],(1/2))],![⟨1,1,0⟩,⟨1,1,0⟩]),([([],(1/4))],![⟨2,0,0⟩,⟨2,0,0⟩])]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zcj : ∀ a ∈ weight,∀ j,(a.2 j).degree ≤ 8:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zci : ∀ a ∈ weight,Bounded 31 a.1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zck:Fg.encode weight=powerCode (subCode (constCode 1) (Z14 (0:Fin 2) 1)) 2:=by
 decide +kernel
def liftTwo (i j:Fin 3) (p:Zhs 2):Zhs 3:=
 p.map fun a=>(a.1,fun k=>if k=i then a.2 0 else if k=j then a.2 1 else ⟨0,0,0⟩)
def tensorProduct {r:ℕ} (p q:Zhs r):Zhs r:=
 p.flatMap fun a=>q.map fun b=>(FV.mul a.1 b.1,fun j=>(a.2 j).add (b.2 j))
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
def Zcn:Zhs 2:=tensorProduct weight qFive
def Zcu:Zhs 3:=
 tensorProduct (liftTwo 0 1 weight) ((liftTwo 0 2 qFive)++(liftTwo 1 2 qFive))
abbrev smallQ : ∀ a ∈ qFive,∀ j,(a.2 j).degree ≤ 6:=by decide +kernel
abbrev smallW : ∀ a ∈ weight,∀ j,(a.2 j).degree ≤ 2:=by decide +kernel
abbrev liftBound {p:Zhs 2} {d:ℕ} (hp:∀ a∈p,∀ j,(a.2 j).degree≤d)
    (i j:Fin 3):∀ a∈liftTwo i j p,∀ k,(a.2 k).degree≤d:=by
  intro a ha k
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
  simp only
  split_ifs
  · exact hp b hb _
  · exact hp b hb _
  · simp [Zht.degree]
abbrev tensorBound {r:ℕ} {p q:Zhs r}
    (hp:∀ a∈p,∀ j,(a.2 j).degree≤2) (hq:∀ a∈q,∀ j,(a.2 j).degree≤6):
    ∀ a∈tensorProduct p q,∀ j,(a.2 j).degree≤8:=by
  intro a ha j
  obtain ⟨b,hb,ha'⟩:=List.mem_flatMap.mp ha
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp ha'
  have h1:=hp b hb j
  have h2:=hq d hd j
  simp only [Zht.degree,Zht.add] at h1 h2 ⊢
  omega
abbrev Zcq : ∀ a ∈ Zcn,∀ j,(a.2 j).degree ≤ 8:=tensorBound smallW smallQ
abbrev Zcx : ∀ a ∈ Zcu,∀ j,(a.2 j).degree ≤ 8:=by
  apply tensorBound (liftBound smallW _ _)
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact liftBound smallQ 0 2 a h
  · exact liftBound smallQ 1 2 a h
end Fh
namespace Fh
open FV FQ FU Fg
abbrev Zdp {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (p q:Zhs r) :
   value c v x (p++q)=value c v x p+value c v x q:=by
 simp [value]
abbrev Zdq {n r:ℕ} (c:Data n) (x:Fin r → Fin n)
   (e f:Z5 r) :
   Z6d c x (fun j=>(e j).add (f j))=
     Z6d c x e*Z6d c x f:=by
 simp only [Z6d,Zht.value_add,Finset.prod_mul_distrib]
abbrev Zdr {n r:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (p q:Zhs r) :
   value c v x (tensorProduct p q)=value c v x p*value c v x q:=by
 have hterm (a b:Zhr × Z5 r) :
     eval v (mul a.1 b.1)*Z6d c x (fun j=>(a.2 j).add (b.2 j))=
       (eval v a.1*Z6d c x a.2)*(eval v b.1*Z6d c x b.2):=by
   rw [eval_mul,Zdq]
   ring
 have hrow (a:Zhr × Z5 r) :
     value c v x (q.map fun b=>(mul a.1 b.1,fun j=>(a.2 j).add (b.2 j)))=
       (eval v a.1*Z6d c x a.2)*value c v x q:=by
   induction q with
   | nil=>simp [value]
   | cons b q ih=>
     change eval v (mul a.1 b.1)*Z6d c x (fun j=>(a.2 j).add (b.2 j))+
         value c v x (q.map fun b=>(mul a.1 b.1,fun j=>(a.2 j).add (b.2 j)))=
       (eval v a.1*Z6d c x a.2)*(eval v b.1*Z6d c x b.2+value c v x q)
     rw [hterm a b,ih,mul_add]
 induction p with
 | nil=>simp [tensorProduct,value]
 | cons a p ih=>
   change value c v x ((q.map fun b=>
     (mul a.1 b.1,fun j=>(a.2 j).add (b.2 j)))++tensorProduct p q)=
       value c v x (a::p)*value c v x q
   rw [Zdp,hrow,ih]
   simp only [value,List.map_cons,List.sum_cons,add_mul]
set_option maxHeartbeats 1000000 in
abbrev Zds {n:ℕ} (c:Data n) (v:ℕ → ℝ)
   (x:Fin 3 → Fin n) (p:Zhs 2) (i j:Fin 3) (hij:i≠j) :
   value c v x (liftTwo i j p)=value c v ![x i,x j] p:=by
 unfold value
 simp only [liftTwo,List.map_map]
 apply congrArg List.sum
 apply List.map_congr_left
 intro a ha
 change eval v a.1*Z6d c x
     (fun k=>if k=i then a.2 0 else if k=j then a.2 1 else ⟨0,0,0⟩)=
   eval v a.1*Z6d c ![x i,x j] a.2
 apply congrArg (fun w:ℝ=>eval v a.1*w)
 have hpoint (k:Fin 3) :
     (if k=i then a.2 0 else if k=j then a.2 1 else ⟨0,0,0⟩).value c (x k)=
       (if k=i then (a.2 0).value c (x i) else 1)*
         (if k=j then (a.2 1).value c (x j) else 1):=by
   by_cases hki:k=i
   · subst k
     simp only [if_neg hij,if_true,mul_one]
   · by_cases hkj:k=j
     · subst k
       simp only [if_neg hki,if_true,one_mul]
     · simp only [if_neg hki,if_neg hkj,Zht.value,pow_zero,mul_one]
 calc
   _ = ∏ k:Fin 3,
       ((if k=i then (a.2 0).value c (x i) else 1)*
         (if k=j then (a.2 1).value c (x j) else 1)):=by
     unfold Z6d
     exact Finset.prod_congr rfl (fun k hk=>hpoint k)
   _ = (a.2 0).value c (x i)*(a.2 1).value c (x j):=by
     rw [Finset.prod_mul_distrib]
     simp
   _ = _:=by
     simp only [Z6d,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
end Fh
namespace Fh
open FV FP FU Fg
abbrev Zhi {r:ℕ} (v:ℕ → ℝ) (q:ℚ)
   (F:Z5 r → Zhr) (p:Zhs r) :
   eval v (Zj
     ((tensorProduct [(constCode q,fun _=>(⟨0,0,0⟩:Zht))] p).map
       (fun a=>mul a.1 (F a.2))))=
     (q:ℝ)*eval v (Zj (p.map (fun a=>mul a.1 (F a.2)))):=by
 have hz (e:Z5 r) :
     (fun j=>(⟨0,0,0⟩:Zht).add (e j))=e:=by
   funext j
   cases e j with
   | mk a b d=>simp only [Zht.add,Nat.zero_add]
 have hc:eval v (constCode q)=(q:ℝ):=by simp [constCode,eval]
 simp only [tensorProduct,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_map,
   Function.comp_def,hz,Z2x,eval_mul,hc]
 simpa only [mul_assoc] using
   (List.sum_map_mul_left p (fun a=>eval v a.1*eval v (F a.2)) (q:ℝ))
end Fh
namespace FX
open FV FP Fg FK
def qSevenRaw:=Fg.integral Fh.qSeven
abbrev Z8j:Fg.integral Fh.qSeven=qSevenRaw:=rfl
def logFiveRaw:=Fg.integral Fh.logFive
abbrev Z5w:Fg.integral Fh.logFive=logFiveRaw:=rfl
def jTwoRaw:=Fg.integral Fh.jTwo
abbrev Z5i:Fg.integral Fh.jTwo=jTwoRaw:=rfl
def weightRaw:=Fg.integral Fh.weight
abbrev Zcl:Fg.integral Fh.weight=weightRaw:=rfl
def Zd6:ℕ → ℕ → List ℕ
 | 0,_=> []
 | n+1,k=>k%32 :: Zd6 n (k/32)
def Zd8 (i:ℕ):ℕ:=(0x3bdefde9fef4df7a5fbd07d737eb89f5c2fad6fd693eb45f58bfac1fd607ead7f563fab0fd527ea91f529fa947d423e9cdf4e5fa707d31be98bf4c0fa52fd283e909f482fa31fd187e885f421fa006e6837243b901dc616e28b7101b840dad06d4876a03b4c2da516d2036881b160d8916c40b6183b0a1d8306c0835ac1ad22d6816b3075943ac60d6106a4835201a520d2806920748c5a441d0806820740c5a041ce6067283380198c0cc506620b30c39842cc10e600329419482ca30e510b28439400c8406410318c18c20c42061083000183bd81d640eae074f03a681d2c0e8e074303a080e740736039301c880e24070a035b01a980d4406920345018c80c5c061a030b018380c0c060202d7016680b2c058e02c3016080a540526029101298094404920245010880824040a01cf00e68072c0382018d00c58061c0306018100a58051c02860141008480414018e00c3006080214008600410000800ea00310016800740032001500068001400020000 >>> (17*i))%131072
abbrev Raw:=List (List ℕ × ℤ)
def Zh0 (d k width size:ℕ):ℕ→ℕ→Raw
 | 0,_=>[]
 | n+1,w=>
   let key:=Zd8 (w%2^width)
   let v:=w >>> width
   (Zd6 (key%4) (key/4)++List.replicate k 30,
    FD.signed (v%2^size)*d)::Zh0 d k width size n (v >>> size)
def Zh2:ℕ → Array ℕ
 | 0=>#[0xab7a963a8ba26505342807,0x14aab694ea4136a013a9472e900325c0325802e5439a4c396490de407323c86a388662d4aa2413a2013604731f002d8402d800317c39574399610e14872d448654086934c81b,0xb0adafd48f6a07d4aeba4054b82a58132aa49351c900641d91f2a8e94c5ac2247d103d81763e0258412c00a5f51aea916004a4eb5194a84a934981b,0x11ab62ea53ea14295be903a5c3a583656ba4eb649da41c23f023afe2d1a2542213e05c1f035843580397eb576b961d549bd46fd430134881b,0x4ad3d4a6a154a3a414b8a5832b0937c93a4091ee8e6c5922551098123e05842c025f7aec161aa43516a83934581b,0xab4ea5ea2294a5ca58656a4e64aa42239e2ca26221e0458458097e576962549d421344817,0]
 | 1=>#[0x518a28a714c288d0d0740b412404380a,0x10deb50e2ab2a2a46168861a7d58e781227011e68e6264e5e621be4159234866308662b29e24619e8615cd591b811db0121a8e5da4e61950e14958d3c86938869310e12c869110d10c864390cc2c8642486804c821,0x6b402aa01aa535a24da7ec39e0f2703b9aa42668f9800e42c48d4a631298a01625367a4d5cec46e0edb03c6aa3da690650094ac34f4a9392a4c0092d2a449510d290e94c2d29094a804a821,0x1dab475aa586a58fa26427d4f9e15270539aae266b7983b241508d2fe30bf8a58a25907a63dcd506e14db0546aadda6b8651d5494f4f30138c04c1d52cc0446010cbf0e5fc2cbf0930004a821,0x3ab46d529a96344ca7c5cf0c9c17350265fcc1c90191a36306c52a8964f4c5cc6370b6c18d4fda60328d52169e39387260d4b1c88710c6871b0b1a1238047821,0x2ab49aa76a67a2a27cc9c2e6a8999e614901e3078a7a2687a9dccb6c31aa769a194952213884c252c844410c70e3c2c7092004681d,0]
 | 2=>#[0,0x9b504ea74e52dce9115464da22750a727e2f3c2d9d2e4cade60252e11944549a2646c51f9d8e5546a2a3115162e8a27441360d3703747c44bd939e89aea9b738c370b9b4b6d2b86508b08497912ba8a57b0a8e7941529e894e44a68b5305c9089442da18b4a9141c5c0b17048b4049834,0x9aea09b29d3629681e90b128c9ae889b2853627e0be783ae74a426547e6025a5c25650f624cf5e45fd23e12e3911234b1230b122c3b2289b2209ae0d35e06821f0b0dec9b1e89add535dce0c1b83b1b4a3da5481942558425978f5d74f615dfcd461314110d3cb0d38b0d343ad303b120b0d1075d0c3aca8b10387602c3b0243ac04c834,0xc7ea0c829d90296abe905428cc7e88c82859027e73e781be74ae2655be6034a5c346510524d04e457023cfbe3900234542305422c1c228c8220c7e0d8fe06ac1f053decc81e8c7dd58fdce741b81c1b4adda55c194345843497904d750515d6fd44fc140ffd3c53d3853d341bd301c12053d1037d0c1bca8540383802c1c0241bc04c834,0xc75064a76452cde90194663a23250b227e5f3c039d204c9fe603d2e1d94304997e44f91e238e3646832301916048a324418e0d8f03387c05bd991e8c6eac7739837011b47ed280650eb087978beba60573da889140d69e0b4e05a680d3008900b4403a180ca8181c080b020480c049834,0xfa8429e0a5be90fa2428609fbe788993e606971650c932e4508f42350883e0df81c1f107a3dd5f73c1b876941945611978b5d315cf513d3c6820,0]
 | 3=>#[0,0x3c6b4032b0456acbbaa8b5aa4616a0c329c6169924a976d6918628c136882728413a803aa7caf6784de744e2705fe6cade6956264a7e603025c32e5805e5462e50dba4c8b248b1e4576e424923de76387523461a3061a2c13a28b562461a20c2e0c61a09246076d9f185dec139e826dd4135d03a5ccaf9b84e1b44ddb0601acae1a955da4a81942fd84331800317c63178db57445560b215cbb94a48d45e794074d3c6153861534135303c92c135244e1206151026d0c138c04dca8618382702c1382413404c84f,0x2b6b402ab032eac87aa882aa44d6a09b29c4d698e8a96b96913628c0f6881f2840fa802ea7c8b6783de74412704fe6c90e691d2648be602825c2a65804e5452650b024c66248866450ee41d123d836385d2344da304da2c0fa28826244da209ae0c4da08e8606b99f135dec0f9e81edd40f5d02e5cc8b9b83e1b440db0501ac911a91cda48c19427d842a9800297c52978afd7432d608695c87949d0d45839405cd3c4d5384d5340f5302b92c0f5243e1204d5101ed0c0f8c03dca84d8381f02c0f8240f404c84f,0x2eeb403ab0396ac942a88d2a463ea0c829c63e992c29783e919028c13e8828284142803c27cb3e784fe745b2706fe6ccae698f264c3e603825c3b65806e5473650e8a4c73248a064527e425823df3e3878234642306422c142288ce2464220c7e0c642092be07841f18fdec141e827dd413dd03bdccb41b8501b45adb0701accb1a98eda4c419437d843b9800397c73978e857439560a095c9414a57d45f414077d3c63d3863d3413d302f12c13d245012063d1027d0c140c04fca8640382802c1402413c04c84f,0x11ad015605eac755436a918d41929c634c96a5e0d23228c134414a1055007a7cb33c279d1a4e0fe6ce734e49937cc0825c432c039520ca1f24c6124499139c84b23df31c3c8d19460ca2c15143589194418e0c65049581e13e31dec14f4137504ba075ccb4dc286d19b6101ace8d4e369383287d8444c0025f212f1ed742eb04a571d294ad45f4a03b4f18a70c5341298124b04a48a12062881343051809ca8641c140b050482404984f,0xbad0156046ac515424a913d41429c4f4c78a5b3d22828c0f4410a104500627c8f3c1f9d1a4e0fe6ce734e49937cc0825c432c039520ca1da4c49243d9127c83c23d8f1c308d14460a22c11142389144413e0c51047781b43e27dec10f40f7503ba05dcc90dc206d19b6101ace8d4e369383287d8444c0025f212f1d57422b03e5714293bd4590a02f4f13a709d340e980c4b03a4881204e880f43041807ca8501c100b040481c04984f,0]
 | 5=>#[0x52a1b0cc14002705,0x17183fa2a954227076c2ee0619b9382f3a75809aac2fd30c02549f4417e6c300d00c1740f2c0164e0a89437915ba204d03c9a06a948a04e0e4ce0cc719,0x13185c4516108f83b9aee09b373e0bd73ac07aac4fa628095b5a213e6c501a0285d79960124ebd12a5e45c5102d03cb40d15e281f072ce0cb719,0x1b18654508d09403bc7ee0c837500bddfac09eac6fa638095f5a21be6c701a0385da19601a4ec8128de4588102203c880d08a28280721e0cb719,0x318522824250778ee0c9ba82f775812ac7d320256b443e6c80d0217532c024e78937914e20303c606818a0a0e2e0c8719,0x3183a2814240773ee0a1ba02f5f580eac7d3202553443e6c80d02173b2c024de0927913820203c406808a080e1e0c8719,0]
 | 6=>#[0xee81402,0x604123f801b0f402de2c83b90370214dc301b0bfb504864940bd09d6137a63a84ab72889bcd89c1a04e2e902588689ca31262722c5040c717,0x14104efc0168f404bc868ef52b8184dc503627ed41e326d8bd83ac3de99742571288f79b1f0681f1752258951375c48b3912d040b717,0x1c1054fc01f8f406bca08efc8b81b0dc703637ed42a327d8bdafac4fe99e02561e893f9b28068281739e58601373048879122040b717,0x10415f8048f405e4a3bcd702cdc81b1fb50c64d8bd5d627a6784a9a893cd941a0a2e4a58389ad12172230408717,0x10415f8048f405e3e3b9d7020dc81b1fb50c64a8bcfd61fa6604a6e88fcd901a082e2e58209a0120f2220408717,0]
 | 7=>#[0x52a1282503,0x27082c2f00619ec153b86f704e0d8e9da827325ba5e4ceb02fd48c0280474e93e990a12b13a20bf3e1807805ce8061c40f36018683c8ba949652a264d048c71a,0xf8419af009b3daf4ee97b83e0d973b507cc9c52f2ceb04fa9280a01da76d69984252ce884f9f14078099d01471799b01468571715e5858132d048b71a,0x14041c7f00c83db20ee37b8500d9dfb50a0c9882f21eb06fa9380a029a77d699b02521e886f9f1c0780d9d01c71a19b01c685e1708a58231322048b71a,0x50838f00c9ecf3b6f70a0d9dda85324e5e2eb07d4a0280b4ed6996128ba21f3e40780ce811c5336046848b819604263048871a,0x40833f00a1ebc3b4f7080d97da8432385e1eb07d4a0280b4ea69901287a21f3e40780ce811c3b36046830b809602262048871a,0]
 | 8=>#[0xca9088c22a022003706,0x9b184d114181045ff00390f408ef0dc0ede5ee08e0dc180d847ed41b0c8018c4b20bd206b0212ac4de98c3095052884de6c7506809c5cb72584ce4dde04a0ee4528c40c503cc5034016202141cc4e0cd720,0xf630b4450a0824ff005f1e81dbc54c776b6e0d11b850361df6a168c80298a1a2f6a558182ac7bd326c25579443de6cba0d01f173892c2ce4df7092eb913ae202d03c5a06804880c20e2ce0cc720,0x13e3088450e0826ff00851e829bc68c77a96e0ed1b8703629f6a1f8c80398a822f791581aeac9fd33202558f444fe6cf00d0281730f2c21e4e17092bf91398202203c4406806880d80e21e0cc720,0x131831144104ff0098f416f198eef6e0c8dc40d8bed448c804c528bd9ab02aac9e9990953a889e6cf068145c9a582e4db8490e44b440303c303402202c1c2e0c9720,0xf1821144104ff0098f416f168ee66e098dc40d8bed448c804c4f8bd3ab01eac7e994094ee887e6cc068105c6e581e4d4848be448040203c20340220201c1e0c9720,0]
 | 9=>#[0x2971a1342504,0x4e10510f007ecf409af17a4ee3a2e056cdc4e0d8c2ed430cc9054bd0deb017ea4480a01ae9cb1e992089528a8817e7c3007808e7493e6c85068c4e59044484ce444d040d71b,0xf8416c78064cf40f5e4313bba17034cdc7c1b26bb513664af4bd4bd604fa91e0501669d0cd3353253ad4413e7c500f01d9d36b366106859cb27912167222d040c71b,0x140418bf80820f413de4a83bb3f702c0dca01b31fb519064b20bd1bd606fa92a0501f69d40d33c925397441be7c700f0299d3eb366c06843cb2101210f2222040c71b,0xa1062f0104f412f22cee6ae044dca0d98ed464c93cbcdeb03ea4c0a0469d26999c94b2883e7c80781674d66cb0682e58cc482e443040971b,0x2041df80d0f41de6c3be77030dd01b4fb52864f0bd3d60fa96050469ded34f253f443e7d00f059d533680683cb24120f222040871b,0]
 | 10=>#[0x14a709126451083d0d4310a60d82400370c,0xc8e084c618a2284e104af7803cf3d0615e2164ee061704fb3709c1b110ed43f664027312f497a3a2b02b55605fa90c014038e9c6df4c798253bbd1017e7c2403c06b9d002ce0b1e6c90434085172514b0c4e4d3022469f912088804d03c2681a026880ad8384ce0ce728,0x151c183182d1143e10516f00c1cf426af1884eec62e0cccdc3e0d8d8ed464cc807cc50c4bd742b034aac13ea4500a02f69ca96996b894fb68813e7c3c07816674012708666cd4c681845c75a582ce4d82448ffe449e4402d03c2d03407a2034c1c2ce0cd728,0x1d1c1af18221145010567f00fa0f431ef1ca0eeebee0c00dc500d917ed4820c80a0c52a0bd67eb02beac1bea4700a04269cd1699a98950b6881be7c540781f67401a70a066cf24681b05c72e5821e4d62048d1e44840402203c2203409e202c01c21e0cd728,0x28e0ac606228a10567807d3d0c5e36ceea5705137141b22ed4826405314597a6ab021560fa920140969ccb4cbe2536d103e7c603c119d004e1266cce340b17164b02e4d26244f9119880303c181a0488088382e0ca728,0x28e07c60422881051f80643d09de2b0ee07703c37101b1bed46864043136179ceb017560fa920140969cb34c9a2528d103e7c603c119d004e0f66c9e3408170fcb01e4cd824379112080203c101a0388060381e0ca728,0]
 | 13=>#[0xc5d341802,0x2e98215466278e0bfc2830210031047207e50bbe81c5ec300f217f7832fb933a1c47e0ce04e667cdb1899d88ddeb81925a9342b1f9d51128a030f4d0269189a080d819,0x269830a8c59e384fe142821005209701f9dfdf416dec501e44fde147dca701c4c919c0f99a86d8c59d8962d705016b039592c5501f9401e9340f48c5a080c819,0x36983628c43e386fe143821007209e81fa29df41e5ec701e46fde1afdcae61c50519c1419a5fd8c43d89ced706796add958ea5500a9401e93413c8c44080c819,0x6982d46178e1fc2882100905007e77be83dec80f23f786fb9541c508ce0a6679b185d89d6b8345a8f2b145500ca00a4d0491860809819,0x69821460f8e1fc2882100904e07e5bbe835ec80f23f785fb9421c4d8ce086657b183d8986b82a5a652b0d5500ca0064d0391840809819,0]
 | 14=>#[0x2899414e8382804,0x5ca83fa48a532052a8927044185e0c30d04617818ed3e21bdec9c0f43a775026ba0e9dcd784dc2686d0bfb60601ac300d4987692143285fd84180c00185f0602f20dd74018aeb4652437a89341404ce9e5294b02718099ca8d822,0x26542e2482be402c224f822135e0c4da0935e070a9f14bdecf81e8b9dd40f5d0b9dcdd49b85a1b44fdb0501ac501a9c4da4c21944fd84281800517c281797ed740295c839494bd44b414059d3c2bd2c0f8c059ca8c822,0x365432a481164011a25402218fe0c642098fe072c1f11bded401e8efdd413dd0efdcd9c1b8441b46fdb0701ac701aa0ada4d81946fd84381800717c38179a8d740395c521491bd448814043d3c1152c140c043ca8c822,0xca8524807200489504431e0c6504c781b73e1bded40f4777504ba1ddcd4cdc186d1fb6101ac80d4e3692c328fd8440c0045f102f2ad7404ae1a5237a88c1402e9e034b051805ca89822,0xca83a4803200289404427e0c51049f818c3e13ded00f45f7503ba17dccf0dc106d1fb6101ac80d4b36920328fd8440c0045f102f1ed7404ae105227a8881401e9e014b041803ca89822,0]
 | 15=>#[0xe2893210cc2cc248044806,0x32802ee74f02306021c5fe18782012a1fc601dc2fdd805dd0a81c14e1bc0a5b513da04f998bb19111d88b3d6c10564d21545a94dfdd394a53002d242f120efd105fcfc600f877ce929ce45fcd0300cc060c0a7cb94dcb40a8a9140904f48cbac8512080b406421060d1c54b4c51fe03a9502c104145a8114a404c831,0x2a80839d5021d3f8658203407f501dc9f7604dd20070e81bc1f6dd6da0fa664519227628cd6c335948954b05300538af4c0252484484fcfd403e57ceb3f394fcd0a033050c1ff2ee7cb4202ad7090f92344c8628208d0646818484555f1400839600b0cc14b0042bc04a82f,0xea010f3a7021cdfc3180806b0fe701dc6fbb01b744c0e0ea1bc12b6c2b68278cc05d9087b12c35b082b21d55423298764e08a980352444241bf3f3807c5fce9ab9c9bf341c066070c12f973a72d04c550b0909d918182122040b1064420c07615116281d43846058410508c0811404b82f,0x2a0173b021dfc32080a0ff01dcfbb037480e141bc1b6fb684ccc3190bb1535b0eb235542298e4e069805246243f3f807c7cea79cbf34406610c1f974f2d0855f0912918b213041506480c0e150e283438405870508080c04782f,0xa803cec0877f0d21fe03b9f7606e881c1c37816da6d071984320f6276b615644aa8253149c05300a488487e7f00fa39cbf34406610c0f97372d04555090d9187212040f06460c0a1506282438205850504080404782d,0]
 | 17=>#[0x2d03ed00d5a03000c605754d1a42cfcecff263984e409,0x2694417403e1c038c00361bfae558a8098a09781c00718008941d89173f8d52904f50d,0x3a83eeb0383a836e7a2c66d6804de04f21c013d821c943eb503a7cd76c45040c,0x3a43c0c8fbccba38c8fb4c602c039280cf208639c0109802d1418110c900c66084f50d,0x1571fc0923f786c48e248fda189c2c05be501f6881e77ce0037980d5b2809a842490060ca985250d,0xc73c0a3ef09638a3ed0782c05ca0632098e70009819a501d10a40303c84d50d,0x27f01fbc18e1fb410b01281881f9c16502108030184950c]
 | 18=>#[0xc41501,0x603c05ff402fe0d7fb38e3416a5e08bb2feb3cd02596fc4e50a,0x2effc0b0740c7e7801b72cf487064318c01a178e1ac9d7d50f7a29e73972e4a2fc4e50e,0x69ff81707401bf1da06d8dde869c6413860271dd47058365d441fd000ecf569c99e044f50e,0x13fff026074007f89901b450fd084c640c6300f3f72e7eb0162540d1e806013800791fa045050e,0x75ff81d074003f16e06d4d1e84ec640f060255dcc7a580d254077d011b4e40dc916044f50e,0x7ff840ed01b8ff43c6418c07f74fac0a5407a0413ede4e044a50d]
 | 19=>#[0,0x2901b064fac180a017f9c77f995889692788e607,0xfa7b583ab034bac7a3a8480a4a5fa02809e2109acdd94cf0904a38e00e888c385410804807ce60f,0x56fedc93560598ac491d41e029297f407a09e1e04dbc8e528512074f8e7be4419de12ac1007807cf60f,0x2bded7ae560410ac1d6d4150291e7f406109d6484d2a3e51909204a38d89e44012210cc1005407cf60f,0x257ed8d6d604c8ac1c1d41e0292c7f409209db804d686e51d112059f8dbfa44059e10b41007807cf60f,0x37b5dab020ac15a840a4bfa0509d909a77945490238d748807842080407ca60f]
 | 20=>#[0,0xcef86663b8533c16b4dc26fea0ea3200cd89728bcf608,0x3dbc7db7d859fe86fbf314a38019fb931fd93106a11ff4048198713c801a6204cb04e07787dfb8f60f,0x50ef2303fb083fe84dff9d3d6e098ef71ebfd91f835077fd00f033134fc80227101ecc181bef0bffb9060f,0x402f1667fb047fe8281f98416e0630f7143fd8c5835053fd00a8330e3fc8021710144c0ef7ef071fb9060f,0x592f1bb3fb03bfe8257f99ceae0740f71a3fd904835077fd00f033134fc80317101a4c11ebef077fb9060f,0x55e30fec23f30db8187b8bfd8f06a0ff4041988fc802e203303df781fb8b60e]
 | 21=>#[0,0x78283bf3acf9a784c19e0104f4a706,0x1b9c5613b154bdbd4087d4d0fb52639b460be5030cb3cf8fce20cf347becc263f05ca04008fefc2403e2ab6f4f710,0x242aac1b3553856a04214c648a4ffed165ea81dab3c43d9c164cd083e61ebf07350801dfbf0f01f2f8ef4e710,0x11315602c35457ed401a54c201523bff44a175018bf3c0e6ce038334068cc287f062d0400a7efc2a03e43bef4f710,0x10c2ac068d51336a00794c1a4a47e8d126ea80bf33c0959c068cd00ee61a3f06db0801dfbf0f01f2d4ef4e710,0xcaac04d50d6a0054c12a463d11da808f3c059c04cd006617f06a0801fbf101f29ef4a710]
 | 22=>#[0,0,0x7e19c6333464652ecc9f378dabf10bfe10c0c00317c602f47bdd6efb859f6c64ad020d9017b08395cc711,0x6499c4e3333a65114c94378ce3f109fe10a0c00297c502f34ddd58bb84676c502d019d9013b05fd5cc711,0x8299c63333a665017c92ff8c87f10dfe10e0c00397c702f3c1dd73bb85876c67ad020d901bb06a55cc711,0x1099cc3362650cc9e78cbf11fe120c0097d02f65ddebb8a76cd2d03d903b0ad5c8711,0xd99c9334a6508c95f8c7f11fe120c0097d02f4dddc3b8776caad02d903b07d5c8711]
 | 23=>#[0,0,0x603b85ff63a7ea0cbd185f9b2ff2ce8e2541c14e37fb56e28cda2ffb060359206ab07d289fa0c710,0x503b84ff62e7ea0a3d135f9a8ff29c0e2401c0e837d1d6e186da27fb050358f06a853d26b7a0c710,0x703b86ff63bfea0d7d18ff9b5ff2b98e24c1c0ea37d186e13ada37fb070359506a9ebd2857a0c710,0x81dc3fd8efd41bd18fcdbfcaa1c481c0a1be3db83db47fb081acc1aa47a4f7a09710,0x81dc3fd8bfd417d13fcd7fca11c441c071bdb1b82db47fb081acc1a9e7a4a7a09710]
 | 24=>#[0,0,0x1382203010e17f860bfc2830210c2f0619e82443c0878200950fe7207e50bbedfc9f14cef64e07a0c03c85fde0d811,0xf82202810e13f8609fc28282109af0614a82363c0858200680fe5c07e3bfbec409f0d82f63e07a0a03c84fde0d811,0x1402203810e1bf860dfc2838210c7f061ac8245fc08602006b0fe7a07e453becbc1f0cf2f65007a0e03c86fde0d811,0x2822040870fe183f8508210c7830da09178108200507f401f8ef7d8d9f0b17b281e840790fde0a811,0x1011040871fc30fe1441089f83164137e0490fee07e5bbeee1f10af6807a203c8fde09810]
 | 26=>#[0x167f15a03ed00d006182ba568d1167e3c7304d508,0x248e0713186d9a2973d420e9f802490f41365e17c43b7ead7063a8dc3a7da857c320132625070bd3c95607a3ab04805008fe9c35fd3174c2543f74409007808fce80479c0b3f364350681d70b987196475126f6904a627c8a5f81033601e39c034b9e450098880f480e001c180044281d884335f06112405072a,0xf47053f18558450c61085cfc01d10f41eebc4b90eef4eb84548dc5cfb51170c807b313ff0bdc6aac146eac1e028077e9c59fa6487895913a20780780ef9d00ee704af9b32e8682be17471a5878893a2904a78f915d60408700f21c0343178a01ea2051c07001e1814f0510721086f83004a04f72a,0x1547060b185254504ed0877fc02580f4281bc6180ef887b84a40dc77fb51680c80a2315280be027ac143eac2a0280a7e9c7dfa65b0895c97a20a807814f9d014e7068f9b3cd868330174eb25856f93a0204a0ff914fe0406600f19803413a8a028620510070042182010512ba1065f8300c204f72a,0xf47034718276450169084afc01770f4194bc3cf0ee228b829b8dc4afb50e10c8069313390bd2ecac0a4eac1e028077e9c59fa638b894f3ba20780780ef9d00ee704af9b2328681c217279a5826693573048fef912760402d00f0b40340598a01a2202940700361813b0509e2102cf83005a04f72a,0xa382b183a8a03421fe0140f42b78d03be5dc220dc7f6a30320318ac0bdf7581fab101407e9cbf4cda2563d1080781f3a039c27cd9f868302e78960dc9c60497f22781010078803405140588100380218220a1e840fc180204a72a,0]
 | _=>#[]
def Zh1:ℕ → Array ℕ
 | 0=>#[8,11520,6912,20736,15552,233280]
 | 1=>#[8,11520,6912,20736,15552,233280]
 | 2=>#[1,1152,6912,20736,15552,46656]
 | 3=>#[1,11520,6912,20736,15552,233280]
 | 5=>#[8,5760,3456,10368,7776,116640]
 | 6=>#[4,2880,1728,5184,3888,58320]
 | 7=>#[8,5760,3456,10368,7776,116640]
 | 8=>#[4,2880,1728,5184,3888,58320]
 | 9=>#[4,2880,1728,5184,3888,58320]
 | 10=>#[8,5760,3456,10368,7776,116640]
 | 13=>#[4,5760,3456,10368,7776,116640]
 | 14=>#[8,11520,6912,20736,15552,233280]
 | 15=>#[4,5760,3456,10368,7776,116640]
 | 17=>#[5760,17280,51840,31104,466560,116640,116640]
 | 18=>#[4,5760,17280,10368,31104,116640,116640]
 | 19=>#[1,5760,8640,10368,15552,116640,58320]
 | 20=>#[1,5760,8640,10368,15552,116640,58320]
 | 21=>#[1,480,8640,5184,15552,58320,58320]
 | 22=>#[1,1,2880,1728,5184,3888,58320]
 | 23=>#[1,1,2880,1728,5184,3888,58320]
 | 24=>#[1,1,2880,1728,5184,3888,58320]
 | 26=>#[5760,17280,10368,31104,116640,116640]
 | _=>#[]
def rawH (t:Fin 27) (k:Fin 8):Raw:=
 let word:=(Zh2 t.val).getD k.val 0
 Zh0 (933120/((Zh1 t.val).getD k.val 1)) k.val (word/256%16) (word/4096%64)
   (word%256) (word >>> 18)
def hPoly (r:Raw):Zhr:=r.map fun a=>(a.1,(a.2:ℚ)/933120)
def Zh6 (t:Fin 27) (k:Fin 8):Zhr:=hPoly (rawH t k)
def rawH5 (t:Fin 27):Raw:=(List.ofFn (rawH t)).flatten
def Zh5 (t:Fin 27):Zhr:=hPoly (rawH5 t)
def Zdz:=Zh5 5
def qFiveRaw:=scale 4 Zdz
def Ze0:=Zh5 6
def Ze1:=Zh5 7
def Ze2:=Zh5 8
def Ze3:=Zh5 9
def Ze4:=Zh5 10
def Zdd:=mul (varCode 29) Zdz
def Zde:=Zh5 13
def Zdf:=Zh5 14
def Zdg:=Zh5 15
def Zdh:Zhr:=[]
def Zff:=Zh5 0
def Zfg:=Zh5 1
def Zfh:=Zh5 2
def Zfi:=Zh5 3
def Zdt (j:ℕ):Zhs 2:=
 Fh.tensorProduct ((Fh.weight.drop j).take 1) Fh.qFive
def Zdw (j:ℕ) (side:Bool):Zhs 3:=
 Fh.tensorProduct
   (((Fh.liftTwo 0 1 Fh.weight).drop j).take 1)
   (if side then Fh.liftTwo 0 2 Fh.qFive
     else Fh.liftTwo 1 2 Fh.qFive)
def Zfc (side:Bool) (j:ℕ):Zhs 3:=
 Fh.tensorProduct
   (((Fh.liftTwo 0 1 Fh.weight).drop 5).take 1)
   (Fh.liftTwo (if side then 0 else 1) 2
     ((Fh.qFive.drop (7*j)).take 7))
def valR (v:ℕ→ℝ) (p:Raw):ℝ:=(p.map fun t=>(t.2:ℝ)*(t.1.map v).prod).sum
abbrev hVal (v:ℕ→ℝ) (r:Raw):valR v r=933120*eval v (hPoly r):=by
 induction r with
 | nil=>simp [valR,hPoly]
 | cons a r ih=>
   simp only [hPoly,valR,List.map_cons,List.sum_cons,eval_cons,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast] at ih ⊢
   rw [ih]
   ring
def rawScale (n:ℤ) (r:Raw):Raw:=r.map fun x=>(x.1,n*x.2)
abbrev rawScaleVal (v:ℕ→ℝ) (n:ℤ) (r:Raw):valR v (rawScale n r)=n*valR v r:=by
 induction r with
 | nil=>simp [rawScale,valR]
 | cons a r ih=>simp [rawScale,valR] at ih ⊢;rw [ih];ring
def terms (p:Zhr) (d:ℕ):Raw:=p.map fun t=>(t.1,t.2.num*((d/t.2.den:ℕ):ℤ))
def fits (p:Zhr) (d:ℕ):Bool:=p.all fun t=>d%t.2.den==0
abbrev termVal (v:ℕ→ℝ) (p:Zhr) (d:ℕ) (h:fits p d=true):valR v (terms p d)=d*eval v p:=by
 induction p with
 | nil=>simp [valR,terms]
 | cons t p ih=>
   simp only [fits,List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
   have h1:=Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h.1)
   have hd:(t.2.den:ℝ)*(↑(d/t.2.den:ℕ):ℝ)=d:=by exact_mod_cast h1
   have he:(t.2.num:ℝ)=(t.2:ℝ)*t.2.den:=by
     rw [Rat.cast_def,div_mul_cancel₀]
     exact_mod_cast t.2.den_nz
   change (↑(t.2.num*((d/t.2.den:ℕ):ℤ)):ℝ)*(t.1.map v).prod+valR v (terms p d)=_
   rw [eval_cons,ih h.2,Int.cast_mul,Int.cast_natCast,he, mul_assoc (t.2:ℝ),hd]
   ring
def rawMul (p q:Raw):Raw:=p.flatMap fun a=>q.map fun b=>(monomMul a.1 b.1,a.2*b.2)
abbrev rawVal (v:ℕ→ℝ) (p q:Raw):valR v (rawMul p q)=valR v p*valR v q:=by
 induction p with
 | nil=>simp [rawMul,valR]
 | cons a p ih=>
   simp only [rawMul,valR,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
   rw [ih,add_mul]
   congr 1
   clear ih
   induction q with
   | nil=>simp
   | cons b q ihq=>
     simp only [List.map_cons,List.sum_cons,Int.cast_mul,Zcd]
     rw [ihq]
     ring
def rawSum (p:List Raw):Raw:=p.flatten
abbrev sumVal (v:ℕ→ℝ) (p:List Raw):valR v (rawSum p)=(p.map (valR v)).sum:=by
 simp only [valR,rawSum,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
 rfl
def rawProd:List Raw→Raw
 | []=>[([],1)]
 | [a]=>a
 | a::b::p=>rawMul a (rawProd (b::p))
abbrev prodVal (v:ℕ→ℝ) (p:List Raw):valR v (rawProd p)=(p.map (valR v)).prod:=by
 induction p with
 | nil=>simp [valR,rawProd]
 | cons a p ih=>
   cases p with
   | nil=>simp [rawProd]
   | cons b p=>simp only [rawProd,rawVal,ih,List.map_cons,List.prod_cons]
def rawMoment (e:FU.Zht):Zhr:=reduceCode e.a e.b e.d
def dataM:ℕ→Raw
 | 0=>[([29],1)]
 | 1=>[([2],1)]
 | 2=>[([0],1)]
 | 3=>[([4],1)]
 | 4=>[([0],1),([5],-1)]
 | 5=>[([13],1)]
 | 6=>[([0],1),([5],-1),([6],-1)]
 | 7=>[([14],1)]
 | 8=>[([0],1),([5],-1),([6],-1),([7],-1)]
 | 9=>[([],1),([1],-1)]
 | 10=>[]
 | 11=>[([3],1)]
 | 12=>[([8],1)]
 | 13=>[([11],1)]
 | 14=>[([9],1)]
 | 15=>[([12],1)]
 | 16=>[([10],1)]
 | 18=>[([0],-1),([29],1)]
 | 19=>[([2],1),([4],-1)]
 | 20=>[([5],1)]
 | 21=>[([4],1),([13],-1)]
 | 22=>[([6],1)]
 | 23=>[([13],1),([14],-1)]
 | 24=>[([7],1)]
 | 27=>[([],1),([1],-1),([3],-1)]
 | 28=>[([8],-1)]
 | 29=>[([3],1),([11],-1)]
 | 30=>[([8],1),([9],-1)]
 | 31=>[([11],1),([12],-1)]
 | 32=>[([9],1),([10],-1)]
 | 36=>[([0],-1),([5],-1),([29],1)]
 | 37=>[([2],1),([4],-2),([13],1)]
 | 38=>[([5],1),([6],-1)]
 | 39=>[([4],1),([13],-2),([14],1)]
 | 40=>[([6],1),([7],-1)]
 | 45=>[([],1),([1],-1),([3],-2),([11],1)]
 | 46=>[([8],-2),([9],1)]
 | 47=>[([3],1),([11],-2),([12],1)]
 | 48=>[([8],1),([9],-2),([10],1)]
 | 54=>[([0],-1),([5],-2),([6],1),([29],1)]
 | 55=>[([2],1),([4],-3),([13],3),([14],-1)]
 | 56=>[([5],1),([6],-2),([7],1)]
 | 63=>[([],1),([1],-1),([3],-3),([11],3),([12],-1)]
 | 64=>[([8],-3),([9],3),([10],-1)]
 | 72=>[([0],-1),([5],-3),([6],3),([7],-1),([29],1)]
 | _=>[]
def cached (e:FU.Zht):Raw:=
 if e.d=0 ∧ e.a+e.b≤8 then dataM (e.a*9+e.b) else terms (rawMoment e) 1
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev momentCheck (a b:Fin 9) (h:a.val+b.val≤8):
 dataM (a.val*9+b.val) = (terms (reduceCode a.val b.val 0) 1).filter (fun t=>t.2!=0):=
 (show ∀ a b:Fin 9,a.val+b.val≤8→ dataM (a.val*9+b.val) = (terms (reduceCode a.val b.val 0) 1).filter (fun t=>t.2!=0) by decide +kernel) a b h
abbrev filterVal (v:ℕ→ℝ) (p:Raw):valR v (p.filter (fun t=>t.2!=0))=valR v p:=by
 induction p with
 | nil=>rfl
 | cons a p ih=>
   by_cases h:a.2=0 <;> simp [valR,h] at ih ⊢ <;> rw [ih]
abbrev cachedVal (v:ℕ→ℝ) (e:FU.Zht):valR v (cached e)=valR v (terms (rawMoment e) 1):=by
 unfold cached
 split
 · next h=>
   rw [momentCheck ⟨e.a,by omega⟩ ⟨e.b,by omega⟩ h.2,filterVal]
   simp only [rawMoment,h.1]
 · rfl
def recordD (d:ℕ) {r:ℕ} (a:Zhr × Z5 r):Raw:=
 rawMul (terms a.1 d) (rawProd (List.ofFn fun i=>cached (a.2 i)))
def validD (d:ℕ) {r:ℕ} (a:Zhr × Z5 r):Bool:=
 fits a.1 d && (List.ofFn fun i=>let e:=a.2 i;e.d==0 && e.a+e.b≤8).all id
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev fitMoment (a b:Fin 9) (h:a.val+b.val≤8):fits (reduceCode a.val b.val 0) 1=true:=
 (show ∀ a b:Fin 9,a.val+b.val≤8→fits (reduceCode a.val b.val 0) 1=true by decide +kernel) a b h
abbrev fitCached (e:FU.Zht) (h:(e.d==0 && decide (e.a+e.b≤8))=true):fits (rawMoment e) 1=true:=by
 simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
 rw [rawMoment,h.1]
 exact fitMoment ⟨e.a,by omega⟩ ⟨e.b,by omega⟩ h.2
abbrev recordDVal (v:ℕ→ℝ) (d:ℕ) {r:ℕ} (a:Zhr × Z5 r) (ha:validD d a=true):
 valR v (recordD d a)=d*eval v (mul a.1 (Z6c a.2)):=by
 simp only [validD,Bool.and_eq_true,List.all_eq_true,List.mem_ofFn,id_eq] at ha
 rw [recordD,rawVal,termVal v _ _ ha.1,prodVal,eval_mul,Z6c,Z3f,
   List.map_ofFn,List.map_ofFn,List.prod_ofFn,List.prod_ofFn,mul_assoc]
 congr 1
 apply congrArg (fun x=>eval v a.1*x)
 apply Finset.prod_congr rfl
 intro i _
 simp only [Function.comp_apply]
 rw [cachedVal,termVal v _ _ (fitCached _ (ha.2 _ ⟨i,rfl⟩)),Nat.cast_one,one_mul]
 rfl
def rawAllD (d:ℕ) {r:ℕ} (p:Zhs r):Raw:=rawSum (p.map (recordD d))
abbrev allDVal (v:ℕ→ℝ) (d:ℕ) {r:ℕ} (p:Zhs r) (h:p.all (validD d)=true):
 valR v (rawAllD d p)=d*eval v (integral p):=by
 induction p with
 | nil=>simp [rawAllD,rawSum,valR,integral,Z2x]
 | cons a p ih=>
   simp only [List.all_cons,Bool.and_eq_true] at h
   simp only [rawAllD,sumVal,integral,Z2x,List.map_cons,List.sum_cons,recordDVal v d a h.1,mul_add]
   rw [rawAllD,sumVal,integral,Z2x] at ih
   rw [ih h.2]
abbrev Keyed:=List ((ℕ × List ℕ) × ℤ)
def keyVal (v:ℕ→ℝ) (p:Keyed):ℝ:=(p.map fun t=>(t.2:ℝ)*(t.1.2.map v).prod).sum
abbrev keySumVal (v:ℕ→ℝ) (p:List Keyed):keyVal v p.flatten=(p.map (keyVal v)).sum:=by
 simp only [keyVal,List.map_flatten,List.sum_flatten,List.map_map,Function.comp_def]
 rfl
def mergeR:ℕ→Keyed→Keyed→Keyed
 | 0,p,q=>p++q
 | _,[],q=>q
 | _,p,[]=>p
 | n+1,a::p,b::q=>
    if a.1.1 < b.1.1 then a::mergeR n p (b::q)
    else if a.1.1=b.1.1 ∧ a.1.2=b.1.2 then (a.1,a.2+b.2)::mergeR n p q
    else b::mergeR n (a::p) q
abbrev mergeVal (v:ℕ→ℝ) (n:ℕ) (p q:Keyed):keyVal v (mergeR n p q)=keyVal v p+keyVal v q:=by
 induction n generalizing p q with
 | zero=>simp [mergeR,keyVal]
 | succ n ih=>
   cases p with
   | nil=>simp [mergeR,keyVal]
   | cons a p=>
     cases q with
     | nil=>simp [mergeR,keyVal]
     | cons b q=>
       simp only [mergeR]
       simp only [keyVal,List.map_cons,List.sum_cons] at ih ⊢
       split
       · simp [ih];ring
       · split
         · next h=>simp [ih,h.2];ring
         · simp [ih];ring
def pairR:List Keyed→List Keyed
 | a::b::t=>mergeR 1000000 a b::pairR t
 | t=>t
abbrev pairVal (v:ℕ→ℝ) :∀ p,(List.map (keyVal v) (pairR p)).sum=(p.map (keyVal v)).sum
 | []=>rfl
 | [_]=>rfl
 | a::b::p=>by simp only [pairR,List.map_cons,List.sum_cons,mergeVal,pairVal v p,add_assoc]
def treeR:ℕ→List Keyed→Keyed
 | 0,t=>t.flatten
 | _,[]=>[]
 | _,[a]=>a
 | n+1,a::b::t=>treeR n (pairR (a::b::t))
abbrev treeVal (v:ℕ→ℝ) (n:ℕ) (p:List Keyed):keyVal v (treeR n p)=(p.map (keyVal v)).sum:=by
 induction n generalizing p with
 | zero=>exact keySumVal v p
 | succ n ih=>
   match p with
   | []=>rfl
   | [a]=>simp [treeR]
   | a::b::p=>rw [treeR,ih,pairVal]
def unkey (p:Keyed):Raw:=p.map fun t=>(t.1.2,t.2)
abbrev unkeyVal (v:ℕ→ℝ) (p:Keyed):valR v (unkey p)=keyVal v p:=by
 simp [keyVal,unkey,valR,Function.comp_def]
def topKey (a:List ℕ × ℤ):Keyed:=[((FV.encode a.1,a.1),a.2)]
def joinR (p:Raw):Raw:=unkey (treeR 40 (p.map topKey))
abbrev joinVal (v:ℕ→ℝ) (p:Raw):valR v (joinR p)=valR v p:=by
 rw [joinR,unkeyVal,treeVal]
 simp only [topKey,keyVal,valR,List.map_map,Function.comp_def,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
def liftMoments (e:Z5 2) (p:Zhs 2):Zhs 2:=
 p.map fun a=>(a.1,fun j=>(e j).add (a.2 j))
abbrev momentScale (v:ℕ→ℝ) (m:ℤ) (e:Z5 2) (p:Zhs 2):
 eval v (integral (Fh.tensorProduct [([([],((m:ℚ)/4))],e)] p))=
 ((m:ℝ)/4)*eval v (integral (liftMoments e p)):=by
 simp only [Fh.tensorProduct,List.flatMap_cons,List.flatMap_nil,List.append_nil,
   integral,liftMoments,Z2x,List.map_map,Function.comp_def,eval_mul,
   eval_cons,eval_nil,List.map_nil,List.prod_nil,mul_one,add_zero,Rat.cast_div,
   Rat.cast_intCast,Rat.cast_ofNat,mul_assoc]
 exact (List.sum_map_mul_left p (fun a=>eval v a.1*eval v (Z6c (fun j=>(e j).add (a.2 j)))) _)
def keyRows (ps:List Raw):Raw:=unkey (treeR 40 (ps.map fun p=>p.map fun x=>((FV.encode x.1,x.1),x.2)))
abbrev keyRowsVal (v:ℕ→ℝ) (ps:List Raw):valR v (keyRows ps)=valR v ps.flatten:=by
 rw [keyRows,unkeyVal,treeVal,←rawSum,sumVal]
 simp only [keyVal,List.map_map,Function.comp_def]
 rfl
def pairsRaw (p q:Raw):List Raw:=p.map fun a=>q.map fun b=>(monomMul a.1 b.1,a.2*b.2)
abbrev pairsVal (v:ℕ→ℝ) (p q:Raw):valR v (pairsRaw p q).flatten=valR v p*valR v q:=by
 rw [←rawVal,rawMul,List.flatMap_def]
 rfl
def partRows (a:Zhr × Z5 2):List Raw:=
 (terms a.1 233280).flatMap fun t=>
 (pairsRaw (cached (a.2 0)) (cached (a.2 1))).map (rawMul [t])
abbrev partRowsVal (v:ℕ→ℝ) (a:Zhr × Z5 2):
 valR v (partRows a).flatten=valR v (recordD 233280 a):=by
 unfold partRows recordD
 rw [rawVal,prodVal]
 simp only [List.ofFn_succ,List.ofFn_zero,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
 generalize terms a.1 233280=p
 induction p with
 | nil=>simp [valR]
 | cons x p ih=>
   simp only [List.flatMap_cons,List.flatten_append,show ∀r t,valR v (r++t)=valR v r+valR v t from fun r t=>by simp [valR],ih]
   rw [show ∀ ps:List Raw,valR v ps.flatten=(ps.map (valR v)).sum from sumVal v,List.map_map]
   simp only [Function.comp_def,rawVal]
   have hw:=pairsVal v (cached (a.2 0)) (cached (a.2 1))
   rw [←rawSum,sumVal] at hw
   rw [List.sum_map_mul_left,hw]
   change _=valR v (x::p)*(valR v (cached (a.2 0))*valR v (cached (a.2 1)))
   simp only [valR,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,show (Fin.succ (0:Fin 1))=(1:Fin 2) from rfl]
   ring
def partsAll (p:Zhs 2):Raw:=keyRows (p.flatMap partRows)
abbrev partsVal (v:ℕ→ℝ) (p:Zhs 2):
 valR v (partsAll p)=valR v (rawAllD 233280 p):=by
 rw [partsAll,keyRowsVal]
 induction p with
 | nil=>rfl
 | cons x p ih=>
   simp only [List.flatMap_cons,List.flatten_append,rawAllD,rawSum,List.map_cons,List.flatten_cons,show ∀r t,valR v (r++t)=valR v r+valR v t from fun r t=>by simp [valR],partRowsVal]
   exact congrArg (_+·) ih
def weightSum (m:ℤ) (e:Z5 2) (p:Zhs 2):Raw:=
 (partsAll (liftMoments e p)).map fun t=>(t.1,m*t.2)
abbrev weightVal (v:ℕ→ℝ) (m:ℤ) (e:Z5 2) (p:Zhs 2)
 (h:(liftMoments e p).all (validD 233280)=true):
 valR v (weightSum m e p)=933120*eval v (integral (Fh.tensorProduct [([([],((m:ℚ)/4))],e)] p)):=by
 have hv (t:Raw):valR v (t.map fun x=>(x.1,m*x.2))=m*valR v t:=by
   induction t with
   | nil=>simp [valR]
   | cons x t ih=>simp [valR] at ih ⊢;rw [ih];ring
 rw [weightSum,hv,partsVal,allDVal v _ _ h,momentScale]
 norm_num
 ring
def compareR (a:Raw) (q:Fin 27):Raw:=
 keyRows (a::(List.ofFn (rawH q)).map (rawScale (-1)))
abbrev compareVal (v:ℕ→ℝ) (a:Raw) (q:Fin 27):valR v (compareR a q)=valR v a-valR v (rawH5 q):=by
 rw [compareR,keyRowsVal,List.flatten_cons,show ∀r t,valR v (r++t)=valR v r+valR v t from fun r t=>by simp [valR],rawH5,show ∀ps:List Raw,valR v ps.flatten=(ps.map (valR v)).sum from sumVal v,show ∀ps:List Raw,valR v ps.flatten=(ps.map (valR v)).sum from sumVal v]
 rw [List.map_map]
 simp only [Function.comp_def,rawScaleVal,Int.cast_neg,Int.cast_one]
 rw [List.sum_map_mul_left]
 ring
def equalRaw (a:Raw) (q:Fin 27):Bool:=
 (compareR a q).all fun x=>x.2==0
abbrev equalRawVal (v:ℕ→ℝ) (a:Raw) (q:Fin 27) (h:equalRaw a q=true):
 valR v a=933120*eval v (Zh5 q):=by
 simp only [equalRaw] at h
 have hz:valR v (compareR a q)=0:=by
   unfold valR
   apply List.sum_eq_zero
   intro x hx
   obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hx
   exact by rw [beq_iff_eq.mp (List.all_eq_true.mp h y hy)];simp
 rw [compareVal,hVal v (rawH5 q)] at hz
 unfold Zh5
 norm_num at hz
 linarith
def checkTwo (m:ℤ) (e:Z5 2) (p:Zhs 2) (q:Fin 27):Bool:=
 (liftMoments e p).all (validD 233280) && equalRaw (weightSum m e p) q
abbrev checkTwoVal (v:ℕ→ℝ) (m:ℤ) (e:Z5 2) (p:Zhs 2) (q:Fin 27) (h:checkTwo m e p q=true):
 eval v (integral (Fh.tensorProduct [([([],((m:ℚ)/4))],e)] p))=eval v (Zh5 q):=by
 simp only [checkTwo,Bool.and_eq_true] at h
 have hz:=equalRawVal v _ _ h.2
 rw [weightVal v _ _ _ h.1] at hz
 linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Ze5 (v:ℕ→ℝ):eval v (integral (Zdt 0))=eval v Zdz:=
 checkTwoVal v (1) ![⟨0,0,0⟩,⟨0,0,0⟩] _ 5 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Ze6 (v:ℕ→ℝ):eval v (integral (Zdt 1))=eval v Ze0:=by
 have h:=checkTwoVal v (-2) ![⟨0,1,0⟩,⟨0,1,0⟩] Fh.qFive 6 (by decide +kernel)
 rw [show ((-2:ℤ):ℚ)/4=(-1/2:ℚ) by norm_num] at h
 exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Ze7 (v:ℕ→ℝ):eval v (integral (Zdt 2))=eval v Ze1:=
 checkTwoVal v (1) ![⟨0,2,0⟩,⟨0,2,0⟩] _ 7 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Ze8 (v:ℕ→ℝ):eval v (integral (Zdt 3))=eval v Ze2:=by
 have h:=checkTwoVal v (-2) ![⟨1,0,0⟩,⟨1,0,0⟩] Fh.qFive 8 (by decide +kernel)
 rw [show ((-2:ℤ):ℚ)/4=(-1/2:ℚ) by norm_num] at h
 exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Ze9 (v:ℕ→ℝ):eval v (integral (Zdt 4))=eval v Ze3:=by
 have h:=checkTwoVal v (2) ![⟨1,1,0⟩,⟨1,1,0⟩] Fh.qFive 9 (by decide +kernel)
 rw [show ((2:ℤ):ℚ)/4=(1/2:ℚ) by norm_num] at h
 exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zea (v:ℕ→ℝ):eval v (integral (Zdt 5))=eval v Ze4:=
 checkTwoVal v (1) ![⟨2,0,0⟩,⟨2,0,0⟩] _ 10 (by decide +kernel)
def mom (e:FU.Zht):Zhr:=reduceCode e.a e.b e.d
abbrev factor (v:ℕ→ℝ) (w:Zhr × Z5 2) (p:Zhs 2):
    eval v (integral (Fh.tensorProduct (Fh.liftTwo 0 1 [w]) (Fh.liftTwo 0 2 p))) =
    eval v (mom (w.2 1)) * eval v (integral (Fh.tensorProduct [(w.1,![w.2 0,⟨0,0,0⟩])] p)):=by
  simp only [Fh.liftTwo,List.map_cons,List.map_nil,Fh.tensorProduct,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,integral,Z2x,
    List.map_map,Function.comp_def,eval_mul]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp only [Z6c,Z3f,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
    Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp [show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,
    show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 0 by decide,
    show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 1 by decide,
    FU.Zht.add,mom]
  ring
abbrev Zdj (v:ℕ → ℝ) : eval v (integral (Zdw 0 true))=eval v Zdd:=by
  let w:Zhr × Z5 2:=([([],(1/4))],![⟨0,0,0⟩,⟨0,0,0⟩])
  change eval v (integral (Fh.tensorProduct (Fh.liftTwo 0 1 [w]) (Fh.liftTwo 0 2 Fh.qFive)))=_
  rw [factor]
  have h:mom (w.2 1)=varCode 29:=by rfl
  rw [h,eval_var]
  change v 29 * eval v (integral (Zdt 0))=_
  rw [Ze5,Zdd,eval_mul,eval_var]
def checkThree (m:ℤ) (e:FU.Zht) (p:Zhs 2) (q:Fin 27):Bool:=
 let u:=![e,⟨0,0,0⟩]
 (liftMoments u p).all (validD 233280) && (e.d==0 && e.a+e.b≤8) &&
 equalRaw (keyRows (pairsRaw (cached e) (weightSum m u p))) q
abbrev checkThreeVal (v:ℕ→ℝ) (m:ℤ) (e:FU.Zht) (p:Zhs 2) (q:Fin 27)
 (h:checkThree m e p q=true):
 eval v (integral (Fh.tensorProduct (Fh.liftTwo 0 1 [([([],((m:ℚ)/4))],![e,e])]) (Fh.liftTwo 0 2 p)))=eval v (Zh5 q):=by
 rw [factor]
 simp only [checkThree,Bool.and_eq_true] at h
 have hz:=equalRawVal v _ _ h.2
 rw [keyRowsVal,pairsVal,cachedVal,termVal v _ _ (fitCached e (by simp only [Bool.and_eq_true];exact ⟨h.1.2.1,h.1.2.2⟩)),weightVal v _ _ _ h.1.1] at hz
 norm_num at hz
 change eval v (rawMoment e)*eval v (integral (Fh.tensorProduct [([([],((m:ℚ)/4))],![e,⟨0,0,0⟩])] p))=eval v (Zh5 q)
 linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zdk (v:ℕ→ℝ):eval v (integral (Zdw 1 true))=eval v Zde:=by
 have h:=checkThreeVal v (-2) ⟨0,1,0⟩ Fh.qFive 13 (by decide +kernel)
 rw [show ((-2:ℤ):ℚ)/4=(-1/2:ℚ) by norm_num] at h
 exact h
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zdl (v:ℕ→ℝ):eval v (integral (Zdw 2 true))=eval v Zdf:=
 checkThreeVal v (1) ⟨0,2,0⟩ _ 14 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zdm (v:ℕ→ℝ):eval v (integral (Zdw 3 true))=eval v Zdg:=by
 have h:=checkThreeVal v (-2) ⟨1,0,0⟩ Fh.qFive 15 (by decide +kernel)
 rw [show ((-2:ℤ):ℚ)/4=(-1/2:ℚ) by norm_num] at h
 exact h
abbrev Zdn (v:ℕ→ℝ):eval v (integral (Zdw 4 true))=eval v Zdh:=by
  let w:Zhr × Z5 2:=([([],(1/2))],![⟨1,1,0⟩,⟨1,1,0⟩])
  change eval v (integral (Fh.tensorProduct (Fh.liftTwo 0 1 [w]) (Fh.liftTwo 0 2 Fh.qFive)))=_
  rw [factor]
  have h:mom (w.2 1)=[]:=by rfl
  rw [h,eval_nil,zero_mul,Zdh,eval_nil]
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zfj (v:ℕ→ℝ):eval v (integral (Zfc true 0))=eval v Zff:=
 checkThreeVal v 1 ⟨2,0,0⟩ _ 0 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zfl (v:ℕ→ℝ):eval v (integral (Zfc true 1))=eval v Zfg:=
 checkThreeVal v 1 ⟨2,0,0⟩ _ 1 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zfn (v:ℕ→ℝ):eval v (integral (Zfc true 2))=eval v Zfh:=
 checkThreeVal v 1 ⟨2,0,0⟩ _ 2 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zfp (v:ℕ→ℝ):eval v (integral (Zfc true 3))=eval v Zfi:=
 checkThreeVal v 1 ⟨2,0,0⟩ _ 3 (by decide +kernel)
abbrev splitFour {α:Type*} (p:List α) (h:p.length=28):
 p=(p.drop (7*0)).take 7++(p.drop (7*1)).take 7++
    (p.drop (7*2)).take 7++(p.drop (7*3)).take 7:=by
 have eq:(p.drop 21).take 7=p.drop 21:=List.take_of_length_le (by rw [List.length_drop,h])
 simp only [Nat.mul_zero,Nat.mul_one,List.drop_zero,show 7*2=14 from rfl,show 7*3=21 from rfl,eq,List.append_assoc]
 rw [show p.drop 21=(p.drop 14).drop 7 by rw [List.drop_drop]]
 rw [List.take_append_drop]
 rw [show p.drop 14=(p.drop 7).drop 7 by rw [List.drop_drop]]
 rw [List.take_append_drop,List.take_append_drop]
abbrev Zfd (side:Bool):Zdw 5 side=
 Zfc side 0 ++ Zfc side 1 ++ Zfc side 2 ++ Zfc side 3:=by
 have h:=splitFour Fh.qFive rfl
 unfold Zdw Zfc
 cases side <;> simp only [if_true,Bool.false_eq_true,if_false]
 all_goals
   conv_lhs => rw [h]
   have hp:((Fh.liftTwo 0 1 Fh.weight).drop 5).take 1=[([([],(1/4))],fun i:Fin 3=>if i=0 then ⟨2,0,0⟩ else if i=1 then ⟨2,0,0⟩ else ⟨0,0,0⟩)]:=by rfl
   rw [hp]
   simp only [Fh.liftTwo,List.map_append,Fh.tensorProduct,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
abbrev Zfu (v:ℕ → ℝ) (ps:List Zhr) :
   eval v ps.flatten=(ps.map (eval v)).sum:=by
 induction ps with
 | nil=>rfl
 | cons a ps ih=>
   change eval v (a++ps.flatten)=eval v a+(ps.map (eval v)).sum
   rw [eval_append,ih]
def Zdi:=[Zff,Zfg,Zfh,Zfi].flatten
abbrev splitSix {r:ℕ} (p q:Zhs r)
    (h:p.length=6) :
    Fh.tensorProduct p q=
      Fh.tensorProduct ((p.drop 0).take 1) q++
      Fh.tensorProduct ((p.drop 1).take 1) q++
      Fh.tensorProduct ((p.drop 2).take 1) q++
      Fh.tensorProduct ((p.drop 3).take 1) q++
      Fh.tensorProduct ((p.drop 4).take 1) q++
      Fh.tensorProduct ((p.drop 5).take 1) q:=by
  have he:p=(p.drop 0).take 1++(p.drop 1).take 1++(p.drop 2).take 1++
    (p.drop 3).take 1++(p.drop 4).take 1++(p.drop 5).take 1:=by
    cases p with
    | nil=>simp at h
    | cons a p=>
      cases p with
      | nil=>simp at h
      | cons b p=>
        cases p with
        | nil=>simp at h
        | cons c p=>
          cases p with
          | nil=>simp at h
          | cons d p=>
            cases p with
            | nil=>simp at h
            | cons e p=>
              cases p with
              | nil=>simp at h
              | cons f p=>
                have hp:p=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at h;omega)
                subst p
                rfl
  conv_lhs => rw [he]
  simp only [Fh.tensorProduct,List.flatMap_append]
abbrev Zdx:Fh.Zcn=
 Zdt 0 ++ Zdt 1 ++ Zdt 2 ++ Zdt 3 ++ Zdt 4 ++ Zdt 5:=splitSix _ _ rfl
abbrev Zdb:Fh.Zcu=
 Zdw 0 true ++ Zdw 0 false ++ Zdw 1 true ++ Zdw 1 false ++ Zdw 2 true ++ Zdw 2 false ++ Zdw 3 true ++ Zdw 3 false ++ Zdw 4 true ++ Zdw 4 false ++ Zdw 5 true ++ Zdw 5 false:=by
  rw [Fh.Zcu,splitSix _ _ (by rfl)]
  simp only [Zdw,if_true,Bool.false_eq_true,if_false,Fh.tensorProduct,List.flatMap_cons,List.flatMap_nil,List.map_append,List.append_assoc,List.append_nil,Fh.liftTwo,Fh.weight,List.map_cons,List.map_nil,List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero]
abbrev Zdc {r:ℕ} (v:ℕ → ℝ) (a b:Zhs r) :
   eval v (integral (a++b))=eval v (integral a)+eval v (integral b):=by
 simp only [integral,List.map_append,Z2x,List.sum_append]
abbrev Zdo (v:ℕ → ℝ) :
   eval v (integral (Zdw 5 true))=eval v Zdi:=by
 rw [Zfd]
 simp only [Zdc,Zfj,Zfl,Zfn,Zfp]
 rw [Zdi,Zfu]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
 ring
abbrev swapIntegral (v:ℕ → ℝ) (p q:Zhs 2)
    (h : ∀ a ∈ p, a.2 0 = a.2 1) :
    eval v (integral (Fh.tensorProduct (Fh.liftTwo 0 1 p) (Fh.liftTwo 1 2 q))) =
    eval v (integral (Fh.tensorProduct (Fh.liftTwo 0 1 p) (Fh.liftTwo 0 2 q))) := by
  induction p with
  | nil => simp [Fh.liftTwo,Fh.tensorProduct,integral,Z2x]
  | cons a p ih =>
    have ha := h a (by simp)
    have hp := ih (fun b hb=>h b (List.mem_cons_of_mem _ hb))
    simp only [Fh.liftTwo,List.map_cons,Fh.tensorProduct,List.flatMap_cons] at hp ⊢
    rw [Zdc,Zdc,hp]
    simp only [integral,Z2x,List.map_map,Function.comp_def,eval_mul]
    apply congrArg (fun x => x + _)
    apply congrArg List.sum
    apply List.map_congr_left
    intro b _
    simp only [Z6c,Z3f,List.map_ofFn,List.prod_ofFn,Function.comp_apply,
      Fin.prod_univ_succ,Fin.prod_univ_zero,Fin.val_zero,Fin.val_succ,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [ha,show (0:Fin 3) ≠ 2 by decide,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide,show (0:Fin 3) ≠ 1 by decide]
    ring
    simp
abbrev Zswap (v:ℕ → ℝ) (j:ℕ) :
    eval v (integral (Zdw j false)) = eval v (integral (Zdw j true)) := by
  simp only [Zdw,Bool.false_eq_true,if_false,if_true]
  rw [show ((Fh.liftTwo 0 1 Fh.weight).drop j).take 1 = Fh.liftTwo 0 1 ((Fh.weight.drop j).take 1) by simp [Fh.liftTwo,List.map_drop,List.map_take]]
  apply swapIntegral
  intro a ha
  have hm := List.mem_of_mem_drop (List.mem_of_mem_take ha)
  exact (show ∀ a ∈ Fh.weight, a.2 0 = a.2 1 by decide +kernel) a hm
def Zdu:=[Zdz,Ze0,Ze1,Ze2,Ze3,Ze4].flatten
def Zco:=Zdu
abbrev Zcs (v:ℕ → ℝ) :
   eval v (integral Fh.Zcn)=eval v Zco:=by
 rw [Zdx]
 simp only [Zdc,Ze5,Ze6,Ze7,Ze8,Ze9,Zea]
 rw [Zco,Zdu,Zfu]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,add_assoc]
def Zgd:List Zhr:= [scale 2 Zdd,scale 2 Zde,scale 2 Zdf,scale 2 Zdg,scale 2 Zdh,scale 2 Zdi]
def Zcv:=Zgd.flatten
abbrev Zcz (v:ℕ → ℝ) :
   eval v (integral Fh.Zcu)=eval v Zcv:=by
 rw [Zdb]
 simp only [Zdc,Zswap,Zdj,Zdk,Zdl,Zdm,Zdn,Zdo]
 rw [Zcv,Zgd,Zfu]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,eval_scale,Rat.cast_ofNat]
 ring
def energy7:Zhr:= [([0],(566977914879664519/1024000000000000000)),([1],-1),([3],(-1668696727366317/32000000000000000)),([5],(201050152050390489/1024000000000000000)),([6],(-38656037418929623/1024000000000000000)),([7],(1142404568223919/1024000000000000000)),([11],(7499508649853/500000000000000)),([12],(-676574882233151/512000000000000000)),([0,0],(-80996844982809217/1024000000000000000)),([1,1],(1/2)),([2,2],(17668696727366317/32000000000000000)),([1,3],(1668696727366317/32000000000000000)),([3,3],(477729911550441/3200000000000000)),([2,4],(-6925964396461319/32000000000000000)),([4,4],(72319254764998923/256000000000000000)),([0,5],(-669886300905459/128000000000000000)),([5,5],(-126093583943949303/1024000000000000000)),([0,6],(669886300905459/64000000000000000)),([5,6],(2842745856225253/32000000000000000)),([6,6],(-300594650882867/3200000000000000)),([5,7],(-163200652603417/32000000000000000)),([6,7],(163200652603417/8000000000000000)),([7,7],(-163200652603417/16000000000000000)),([8,8],(-48457470633886281/256000000000000000)),([8,9],(23884371418025943/128000000000000000)),([9,9],(-273115851226977/2560000000000000)),([8,10],(-163200652603417/12800000000000000)),([9,10],(489601957810251/16000000000000000)),([10,10],(-163200652603417/16000000000000000)),([1,11],(-7499508649853/500000000000000)),([3,11],(-102302585522890929/512000000000000000)),([11,11],(11062371268615227/64000000000000000)),([1,12],(676574882233151/512000000000000000)),([3,12],(2029724646699453/64000000000000000)),([11,12],(-676574882233151/6400000000000000)),([12,12],(676574882233151/16000000000000000)),([2,13],(21228466790323133/256000000000000000)),([4,13],(-202979903552009463/512000000000000000)),([13,13],(15121820562014133/64000000000000000)),([2,14],(-4736024175632057/512000000000000000)),([4,14],(4736024175632057/64000000000000000)),([13,14],(-4736024175632057/32000000000000000)),([14,14],(676574882233151/16000000000000000))]
def entropy:Zhr:= [([3],(-77/240)),([11],(13/320)),([0,0],(-661/960)),([2,2],(77/240)),([1,3],(77/240)),([3,3],(733/960)),([2,4],(-9/8)),([4,4],(209/192)),([0,5],(-1/160)),([5,5],(-13/24)),([0,6],(1/80)),([5,6],(1/10)),([6,6],(-1/10)),([8,8],(-37/60)),([8,9],(1/5)),([9,9],(-1/10)),([1,11],(-13/320)),([3,11],(-39/80)),([11,11],(13/40)),([2,13],(13/64)),([4,13],(-13/16)),([13,13],(13/40)),([0,29],(661/960)),([5,29],(127/960)),([6,29],(-1/160))]
def j2:Zhr:= [([3],(-1/4)),([0,0],(-1/4)),([2,2],(1/4)),([1,3],(1/4)),([3,3],(1/2)),([2,4],(-3/4)),([4,4],(1/2)),([0,29],(1/4))]
def Zek (i:ℕ):ℕ:=(0x73a073606b606320031062e05ae002d052a072606a6052604a6072206a2052204a204220e9e039e001d0e9a061a059a039a031a00190e9606160596039603160296001507120692049204120212060e058e030e028e018e000d070a068ac48bb48b048ac40bb40b040ae30bd30be28bd28b620b520b020a918b818b610b510b010a06060586e487d487e407d407c307b3070306c287b2870286920782076187518701869107810760875087008600050e82e683d6830602c583b5830582a4839483a4039403840303827303630303027283628352830282e203d2034203c183b18331830182e103d10341032103c083b08330831083008270036003500300020001 >>> (16*i))%65536
def Zel:Array ℕ:= #[24794911296000,17280,10368,31104,116640,116640]
def readCoef (size:ℕ):ℕ→ℕ→Zhr
 | 0,_=>[]
 | n+1,w=>
     let i:=w%1024
     let k:=Zek (i/6)
     let z:=w >>> 10
     (Zd6 (k%4) (k/4) ++ List.replicate (i%6) 30,
       (FD.signed (z%2^size):ℚ)/((Zel.getD (i%6) 1:ℕ):ℚ))::readCoef size n (z >>> size)
def coef0:Zhr:=readCoef 46 10 0x2d1a07c293fd9e2d1a07c294011ab439efe7be01805a340f852800fc00301bc402c288057b29d4fade643486508100a23a2d1a07c293fdf8b4681f0a4ffcf663a36d0fcd6000
def coef1:Zhr:=readCoef 46 46 0x1aba178fc004201aba178fbfc2a0281723579fc3c00d5d0bc7e0024005ca7409cfefa0073d110c44234001ebc67e54df201e66e133842f404f1d114c9ee2e01af7dc657e1ec005ca7409cfee200457d7075c21600079297be117a01b81a72e9c2dc030b630191ae100077f964137d74001c823b4402be001c823b43fea6008e8b2853feb8019938080ac2a0030e353a19be9a001c823b440270000e411da1fe4c00039047687ca800804a0ab1fe6a010e3d271f42460035c03512e096026a946b461e4001c765a55f8c7e03ce0c3e3e021c30e0f37200fd9e01e8ce42d341fe2e409ed1a8011a01aba178fc0054b4d1fbce7e01805a340f852800fc01aba178fbfc1e01d9370a6a0c0600079297be0ee80077f9641382d6003074759eb288057b9bdde7ee64346ee7568e923a2e409ed1a7fdf8b4681f0a4ffcf664af89619c7000
def coef2:Zhr:=readCoef 46 125 0x83c60c400ea000288bb50016e000288bb4ffd62000288bb4ffdc20001445da801b6000a4b78f4fc780002bb69f2404e000e69a956fce400032aea2401680007ddc573015c000c0979bc01bc00110d6c74fdb00028740e2bc072001194937afc4800083c60c400d8000288bb5001e6000288bb4ffdd4000288bb5001560001445da7fd4400062d4892fc660000ac51c13c36000a4b78f4fcd2000ac51c13fde00015cdcbab01ce00046f47cc01500008d10bb1013e001a0a64d4c06000044d7e0a8030000288bb4ffcc6000288bb5000ba0003cd18f800c00012a2e186fcb40007491a85fd320006a6ebb2019800029d012a8114000ed5c88f00ae0004efacde812c001a5edd387d92000b4c4319fd0e000288bb4ffca20001445da800900000288bb50018000288bb50009c000f26dff8fc8a000bb86251fdaa0004c05f35fd260002a72417c18c00006f8031bd080000288bb4fc120006f141288084001f187a7b01a400058b19bf0120000d5b5b4afd860002639094c10200131fe59fc00c001c0bf91ebc6c037c2357c18042000dbd5795bc5a0368ca018bfc2a050c2195dcfc3c01a2e8141f4024000ac51c13ff000099113231fefa000288bb4ffeca000288bb5002b200db9ae8730234003cee47caddf203a9762deb02f400032aea23fec40007ddc572feac09bcb06af2de2e035e866addc1ec000ac51c13feee00a3d64e45fee2000288bb4ffe7c0001445da802580086fe7a4b0216000f4277f0a17a0000ac51c140de035a3c4dcd02dc00046f47cbfe760008d10bb0fe5206092172b51e1000f1ce11627d7400044d7e0a7ccc000288bb5002d000332cc6ac02be00379c0e77fea60109e7c6cdfeb803192be47cc2a00007491a86022800029d012a7dda060a5d5decbe9a0004efacde7e22000b4c431a01c8000288bb50028e0035b581fc0270001c1f1ea5fe4c000758df137ca800efaf34a3fe6a02146558dc42460004c05f36020a0000df0063814a006bbafb0ec09604cb2843375e4000058b19befe040004c721297d380394b19ed55c7e07917409d6421c34ad9bc97bfd9e03d19c85a681fe2f68954632011a0368ca018c0054b56b671ab401805a340f852800fc0345d0283e7c1e03b4d7d732bc06000f4277f09ee800f1ce116282d60030c5a50fa288057b42fc3e1e643456056f55623a2f68954631fdf8b4681f0a4ffcf665b2da7968a000
def coef3:Zhr:=readCoef 46 125 0x199de58100ea0007e5479e016e0007e5479dfd620007e5479dfdc20003f2a3cf01b60020055ee13c7800087fac32304e002cd451a1bce40009d35645016800185c88b7015c002575d0ee01bc0034eac772fdb0007d59c97df072003653a7a5ac4800199de58100d80007e5479e01e60007e5479dfdd40007e5479e01560003f2a3cefd440013366c20bc6600021832d1ec360020055ee13cd20021832d1efde00043b30c1b01ce000dc5fa140150001b4ce1f2013e00508577dc3060000d43fc8b90300007e5479dfcc60007e5479e00ba000bd7eb6d00c00039dce505dcb40016a519d59d320014b1698e619800082038a2c114002e04f998e0ae000f0fc94e612c00517bd6ff1d920022bac7177d0e0007e5479dfca20003f2a3cf009000007e5479e0180007e5479e009c002f01a28c9c8a002476572a1daa000ec573d7dd2600084081f5418c00015ab41b1d0800007e5479dc120015877f5ed08400601d8883d1a40010e558e2b12000292c1b502d86000753fdaac1020039dd752f800c0056a47c50ac6c057383b799d042002a6114866c5a0537ce8a366c2a07a045f948cc3c02671cbaf740240021832d1eff0000b13a6c187efa0007e5479dfeca0007e5479e02b20135815d900234005a63051435f205439e1b3a02f40009d35644fec400185c88b6feac0e58554224362e050b9b270c31ec0021832d1efeee00d2bd99377ee20007e5479dfe7c0003f2a3cf025800c3c1c5ac821600170a3b08c97a00021832d1f0de04e2a019e602dc000dc5fa13fe76001b4ce1f1fe5208f54c2c9d2610016d4607c19d74000d43fc8b8ccc0007e5479e02d000432fe63d02be00510123917ea6016f6f9796feb8047b82ec11f2a00016a519d5a22800082038a2bdda08f15cadb68e9a000f0fc94e5e220022bac71781c80007e5479e028e004b152ddb027000297d3abc7e4c000b5bf7a2dca8014bde5290fe6a031086ad739246000ec573d7e20a0002b56836414a00a1bf5bd0909607202251ac3e400010e558e2ae04000ea7fb557d380567e518b8247e0b4609e5fbf21c387dfab36dfd9e05b8e5e83161fe30919747fc811a0537ce8a367054b605ddf42a81805a340f852800fc04ce3975ee7c1e0592e0e9ec340600170a3b08c6e8016d4607c1a2d600310ee0df7a88057a1e03a6b664343bb4d4e5aa3a30919747fc7df8b4681f0a4ffcf666ad35c43c5800
def coef4:Zhr:=readCoef 46 125 0x351c264c00ea001065eb80016e001065eb7ffd62001065eb7ffdc2000832f5c001b60042632fdefc7800119f2aafc04e005cf14304fce40014504f4c01680032496d53015c004db5078c01bc006d744064fdb00102e6fd9b4072006fe65fd87c4800351c264c00d8001065eb8001e6001065eb7ffdd4001065eb800156000832f5bffd440027d51cb8fc66000458211cbc360042632fdefcd200458211cbfde0008c1bce6b01ce001c83450c01500038581a19013e00a5f5ba964060001b42a15b0030001065eb7ffcc6001065eb8000ba001898e14000c00077bfb959fcb4002eea2836fd32002ae838e101980010d772348114005f26d81a00ae001ea0d0d1812c00a7d25ab97d92004727d76dfd0e001065eb7ffca2000832f5c000900001065eb80018001065eb80009c0061339589fc8a004b9c8456fdaa001e9bc840fd2600111bfb53c18c0002ce9308bd080001065eb7fc12002c804fe5008400c605425381a40022516b0a812000549727e47d86000efb62d2c1020074ba6979c00c00b267c44a3c6c0793d4a7ca004200572081033c5a071905cc517c2a0a3e18f4cf7c3c0322449575402400458211cbff0000a0daadd5fefa001065eb7ffeca001065eb8002b2017f86c80302340076e40eaa9df206af1307f302f40014504f4bfec40032496d52feac12bbf43fc69e2e06b524b79141ec00458211cbfeee00e65cbfa1fee2001065eb7ffe7c000832f5c0025800faf7e3bf0216001ee3f6f8e17a000458211cc0de064d452c9502dc001c83450bfe760038581a18fe520bcbb747245e1001ea2542b37d74001b42a15afccc001065eb8002d0004bacc9d402be00685f25f3fea601bc5046f5feb805bb9abbe442a0002eea283702280010d772347dda0bbfe6bd413e9a001ea0d0d17e22004727d76e01c8001065eb80028e005c12b554027000363c5069fe4c000f9bd18a7ca8019260672bfe6a04008d1868c246001e9bc841020a00059d2611814a00d7989c2b40960967d264525e400022516b0a7e04001df6c5a57d380740ffc3ae9c7e0ee76109edc21c3c4fead52bfd9e079d0eebef81fe31bb4c2cd6011a071905cc518054b6a107b0b001805a340f852800fc0644892aea7c1e07735095b57c06001ee3f6f8dee801ea2542b382d600314fb3e7228805782c38833e64341fffb98cc23a31bb4c2cd5fdf8b4681f0a4ffcf6679e6fd96d4000
def coef5:Zhr:=readCoef 46 125 0x5bbe3fe200ea001c6064c4016e001c6064c3fd62001c6064c3fdc2000e30326201b60072adcfda7c78001e717a42e04e00a08cefcb7ce40022fd765a016800567bd9db015c00864ed70801bc00bca0bbb8fdb001bd8c10a5e07200c009d91e1c48005bbe3fe200d8001c6064c401e6001c6064c3fdd4001c6064c40156000e303261fd440044ceafe97c66000781ea4a5c360072adcfda7cd200781ea4a5fde000f197f4db01ce00312da8bc01500060e27bd7013e011cff20da6060002eac56b1e030001c6064c3fcc6001c6064c400ba002a90972600c000ce7bbc9a3cb40050fb5831bd32004a20c2ce4198001d154510011400a3eb257440ae0033e304e7c12c011ffb0fee3d9200797641fafd0e001c6064c3fca2000e30326200900001c6064c4018001c6064c4009c00a777320cbc8a0082a40888bdaa0034d8773b3d26001d8e771cc18c0004d8e0d7fd080001c6064c3c12004ca37fd560840153e8f97ee1a4003a10906e21200090cca1591d86001984afa6c10200c43c9286400c013212de215c6c09df3ce1f2604200953d93b8dc5a090cc854ff9c2a0ce5d5e9d6dc3c03d434b3ff402400781ea4a5ff000063618677fefa001c6064c3feca001c6064c402b201b78a5849c234009236a8c45df207e5a573b1c2f40022fd7659fec400567bd9dafeac16de39aff03e2e0859724c4901ec00781ea4a5feee00db802b1dfee2001c6064c3fe7c000e3032620258012bc2999142160026c935f4417a000781ea4a60de0795ed074c42dc00312da8bbfe760060e27bd6fe520e87f781e2de1002682b8c95bd74002eac56b1dccc001c6064c402d0004bb4bc8e02be007d5d6ce4fea601ed896daffeb806d483eaa522a00050fb5831c228001d15450ffdda0e727c6553de9a0033e304e7be2200797641fb01c8001c6064c4028e0068152152027000423ac30afe4c00141abd5b3ca801c096f637fe6a04e240e224e2460034d8773b420a0009b1c1b0014a010d0e101b40960ba07062bcfe40003a10906e1e040033095f4d7d38091fffbff53c7e1270cabcef621c402126492efd9e097c648aa181fe32e5564885011a090cc854ffa054b73c86a40b01805a340f852800fc07a86967fe7c1e095624fb8b3c060026c935f43ee802682b8c95c2d6003187a53bc28805756d5778be643402f07a74823a32e5564884fdf8b4681f0a4ffcf668865c76248000
def coef6:Zhr:=readCoef 46 125 0x8e9b89b000ea002c3031e0016e002c3031dffd62002c3031dffdc200161818f001b600b2426c1bfc78002f539e25004e00f99030f3fce400363b25f001680085d5d358015c00d0e3d48001bc012482e387fdb002b1f6868d007201288ff44cfc48008e9b89b000d8002c3031e001e6002c3031dffdd4002c3031e0015600161818effd44006af4a743fc66000bacbbb8fc3600b2426c1bfcd200bacbbb8ffde00176dcb4d801ce004c533ee001500095e759d8013e01b866559900600047e7ed330030002c3031dffcc6002c3031e000ba0042484ad000c001406148cdfcb4007dc930e1fd3200733db09e0198002d314a48011400fe18fdfe00ae004f167aa2012c01bcacecedfd9200ba8f8d4ffd0e002c3031dffca200161818f000900002c3031e0018002c3031e0009c01039f0439fc8a00cb1d8829fdaa0052198b35fd26002df21c96018c000788370bfd080002c3031dfc120076c375a50084020d067d0901a40058628bff012000df083d34fd8600271bac4801020128edf53e000c01d882dbb2fc6c0c57f88631004200e6076362fc5a0b13709076fc2a0f97ba15f6fc3c047cc14e74002400bacbbb8fff00000c0d24e002fa002c3031dffeca002c3031e002b201db465e42023400ac1bb69efdf208e0c4fbba02f400363b25effec40085d5d357feac1ab54391affe2e09f6b86ea601ec00bacbbb8ffeee00aebe96affee2002c3031dffe7c00161818f0025801553424060216002eb2eee4017a000bacbbb900de08b8189f4602dc004c533edffe760095e759d7fe5211255f961efe1002e714503dfd740047e7ed32fccc002c3031e002d00042484ad002be008f9ca217fea601ffea79dffeb807c0fe9cfb02a0007dc930e20228002d314a47fdda110569a4f8fe9a004f167aa1fe2200ba8f8d5001c8002c3031e0028e006e787cb00270004d545747fe4c0018db1c0dfca801d3ba47fffe6a05b345138502460052198b36020a000f106e18014a0141e2ed6a00960dc81b5cb1fe400058628bfefe04004e37588ffd380b04e187dbfc7e15dd539b05021c43ef454e5bfd9e0b551b44fe01fe340f52bb2c011a0b137090770054b7d7f7ee5e01805a340f852800fc08f9829ce7fc1e0b3b5c088bfc06002eb2eee3fee802e714503e02d60031b6381c02880571e19d45fe6433e491a1dc023a340f52bb2bfdf8b4681f0a4ffcf66964ce78ce0000
def coefficients:Array Zhr:= #[coef0,coef1,coef2,coef3,coef4,coef5,coef6]
def sevD:ℕ:=2048000000000000000
def fixSeven (p:Raw):Raw:=p.map fun x=>(x.1.filter (·!=29),x.2*7^(x.1.count 29))
abbrev fixVal (v:ℕ→ℝ) (h:v 29=7) (p:Raw):valR v (fixSeven p)=valR v p:=by
 have hv (m:List ℕ):((m.filter (·!=29)).map v).prod*(7:ℝ)^(m.count 29)=(m.map v).prod:=by
   induction m with
   | nil=>simp
   | cons i m ih=>
     by_cases hi:i=29
     · subst i;simp [h,pow_succ,←ih];ring
     · simp [hi,←ih];ring
 induction p with
 | nil=>rfl
 | cons a p ih=>
   simp only [fixSeven,valR,List.map_cons,List.sum_cons,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at ih ⊢
   rw [ih,←hv a.1]
   ring
def sevenRaw:Raw:=fixSeven (rawAllD sevD Fh.qSeven)++
 [([],-25*(sevD:ℤ))]++(terms energy7 sevD).map fun x=>(x.1,-x.2)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev sevenRawOk:Fh.qSeven.all (validD sevD)=true ∧ fits energy7 sevD=true ∧
 (joinR sevenRaw).all (fun a=>a.2==0)=true:=by decide +kernel
abbrev Z2c (v:ℕ→ℝ) (hv:v 29=7):eval v energy7=eval v qSevenRaw-25:=by
 have hz:valR v (joinR sevenRaw)=0:=by
   unfold valR
   apply List.sum_eq_zero
   intro t ht
   obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht
   exact by rw [beq_iff_eq.mp (List.all_eq_true.mp sevenRawOk.2.2 z hz)];simp
 have hn (t:Raw):valR v (t.map fun x=>(x.1,-x.2))= -valR v t:=by
   induction t with
   | nil=>simp [valR]
   | cons x t ih=>simp [valR] at ih ⊢;rw [ih];ring
 have ha (p q:Raw):valR v (p++q)=valR v p+valR v q:=by simp [valR]
 rw [joinVal,sevenRaw,ha,ha,fixVal v hv,allDVal v _ _ sevenRawOk.1,hn,termVal v _ _ sevenRawOk.2.1] at hz
 simp only [valR,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.prod_nil,Int.cast_mul,
   Int.cast_neg,Int.cast_ofNat,Int.cast_natCast,mul_one,add_zero] at hz
 change eval v energy7=eval v (integral Fh.qSeven)-25
 norm_num [sevD] at hz
 linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z2n:logFiveRaw=entropy:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z5e:jTwoRaw=j2:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z1j : ∀ i:Fin 7,Bounded 29 (coefficients.getD i.val []):=by decide +kernel
def Zk:Zhr:=
 add (Zj ((List.range 7).map fun i=>
   mul (scale (Nat.choose 6 i:ℚ)
     (mul (powerCode (scale 9 (varCode 30)) i)
       (powerCode (subCode (constCode 1) (scale 9 (varCode 30))) (6-i))))
     (coefficients.getD i [])))
   (scale (1/1000) (add (varCode 0) (powerCode (varCode 2) 2)))
def Zed (m:List ℕ):Fin 8:=
 if FV.encode m<261 then 0 else if FV.encode m<520 then 1 else if FV.encode m<775 then 2 else if FV.encode m<964 then 3 else if FV.encode m<24900 then 4 else if FV.encode m<41220 then 5 else if FV.encode m<53699 then 6 else 7
def Zee (side:Fin 8) (p:Zhr):Zhr:=
 p.filter (fun a=>decide (Zed a.1=side))
abbrev Zef (v:ℕ → ℝ) (p:Zhr) :
   eval v p=∑ i:Fin 8,eval v (Zee i p):=by
 induction p with
 | nil=>simp [Zee,eval]
 | cons a p ih=>
   have h (i:Fin 8):eval v (Zee i (a::p))=
       (if Zed a.1=i then (a.2:ℝ)*(a.1.map v).prod else 0)+
         eval v (Zee i p):=by
     by_cases hi:Zed a.1=i <;> simp [Zee,hi,eval]
   calc
     _ = (a.2:ℝ)*(a.1.map v).prod+∑ i:Fin 8,eval v (Zee i p):=by rw [eval_cons,ih]
     _ = ∑ i:Fin 8,((if Zed a.1=i then (a.2:ℝ)*(a.1.map v).prod else 0)+
         eval v (Zee i p)):=by
       rw [Finset.sum_add_distrib]
       simp
     _ = _:=Finset.sum_congr rfl (fun i hi=>(h i).symm)
def bernD:ℕ:=24794911296000
def weightP (i:ℕ):Zhr:=
 scale (Nat.choose 6 i:ℚ)
   (mul (powerCode (scale 9 (varCode 30)) i)
     (powerCode (subCode (constCode 1) (scale 9 (varCode 30))) (6-i)))
def bernRest:=scale (1/1000) (add (varCode 0) (powerCode (varCode 2) 2))
def bernParts (side:Fin 8):List (Zhr × Zhr):=
 (List.range 7).map fun i=>(weightP i,Zee side (coefficients.getD i []))
def Zeh (side:Fin 8):Zhr:=
 add (Zj ((bernParts side).map fun t=>mul t.1 t.2)) (Zee side bernRest)
def bernRows (a:List (Zhr × Zhr)):List Raw:=
 a.flatMap fun t=>pairsRaw (terms t.2 bernD) (terms t.1 1)
abbrev bernRowsVal (v:ℕ→ℝ) (a:List (Zhr × Zhr)):
 valR v (bernRows a).flatten=valR v (rawSum (a.map fun t=>rawMul (terms t.1 1) (terms t.2 bernD))):=by
 induction a with
 | nil=>rfl
 | cons t ts ih=>
   simp only [bernRows,List.flatMap_cons,List.flatten_append,rawSum,List.map_cons,List.flatten_cons,
     show ∀p q,valR v (p++q)=valR v p+valR v q from fun p q=>by simp [valR],rawVal,pairsVal]
   rw [mul_comm (valR v (terms t.2 bernD))]
   exact congrArg (_+·) ih
def bernRaw (a:List (Zhr × Zhr)) (b:Zhr) (p:Fin 27):Raw:=
 keyRows (bernRows a++[terms b bernD]++(List.ofFn (rawH p)).map (rawScale (-26572050)))
abbrev bernRawVal (v:ℕ→ℝ) (a:List (Zhr × Zhr)) (b:Zhr) (p:Fin 27):
 valR v (bernRaw a b p)=valR v (rawSum (a.map fun t=>rawMul (terms t.1 1) (terms t.2 bernD)))+
   valR v (terms b bernD)+(-26572050:ℝ)*valR v (rawH5 p):=by
 rw [bernRaw,keyRowsVal,List.flatten_append,List.flatten_append,List.flatten_singleton,
     show ∀p q,valR v (p++q)=valR v p+valR v q from fun p q=>by simp [valR],
     show ∀p q,valR v (p++q)=valR v p+valR v q from fun p q=>by simp [valR],
     bernRowsVal,rawH5,show ∀ps:List Raw,valR v ps.flatten=(ps.map (valR v)).sum from sumVal v,
     show ∀ps:List Raw,valR v ps.flatten=(ps.map (valR v)).sum from sumVal v,
     List.map_map]
 simp only [Function.comp_def,rawScaleVal,Int.cast_neg,Int.cast_ofNat]
 rw [List.sum_map_mul_left]
def bernCheck (side:Fin 8) (p:Fin 27):Bool:=
 let a:=bernParts side
 let b:=Zee side bernRest
 a.all (fun t=>fits t.1 1 && fits t.2 bernD) && fits b bernD &&
 (bernRaw a b p).all fun t=>t.2==0
abbrev bernVal (v:ℕ→ℝ) (side:Fin 8) (p:Fin 27) (h:bernCheck side p=true):
 eval v (Zj [Zeh side])=eval v (Zh5 p):=by
 simp only [bernCheck,Bool.and_eq_true] at h
 let a:=bernParts side
 let b:=Zee side bernRest
 have hz:valR v (bernRaw a b p)=0:=by
   unfold valR
   apply List.sum_eq_zero
   intro t ht
   obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht
   exact by rw [beq_iff_eq.mp (List.all_eq_true.mp h.2 z hz)];simp
 have hv (t u:Raw):valR v (t++u)=valR v t+valR v u:=by simp [valR]
 have ha (ts:List (Zhr × Zhr)) (ht:ts.all (fun t=>fits t.1 1 && fits t.2 bernD)=true):
   valR v (rawSum (ts.map fun t=>rawMul (terms t.1 1) (terms t.2 bernD)))=
    (bernD:ℝ)*eval v (Zj (ts.map fun t=>mul t.1 t.2)):=by
   induction ts with
   | nil=>simp [rawSum,valR,Z2x]
   | cons t ts ih=>
     simp only [List.all_cons,Bool.and_eq_true] at ht
     simp only [rawSum,List.map_cons,List.flatten_cons,hv,rawVal,
       termVal v _ _ ht.1.1,termVal v _ _ ht.1.2,Z2x,List.sum_cons,eval_mul]
     simp only [rawSum,Z2x] at ih
     rw [ih ht.2]
     ring
 rw [bernRawVal,ha a h.1.1,termVal v b _ h.1.2,hVal v (rawH5 p)] at hz
 unfold Zh5
 simp only [Z2x,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Zeh,eval_add]
 rw [Z2x] at hz
 simp only [List.map_map]
 dsimp only [a,b] at hz
 norm_num [bernD] at hz
 linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zem (f:Fin 8 → ℝ) :
   (∑ i:Fin 8,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))):=by
 have h1:(((0:Fin 7)).succ:Fin 8)=(1:Fin 8):=by decide +kernel
 have h2:((((0:Fin 6)).succ).succ:Fin 8)=(2:Fin 8):=by decide +kernel
 have h3:(((((0:Fin 5)).succ).succ).succ:Fin 8)=(3:Fin 8):=by decide +kernel
 have h4:((((((0:Fin 4)).succ).succ).succ).succ:Fin 8)=(4:Fin 8):=by decide +kernel
 have h5:(((((((0:Fin 3)).succ).succ).succ).succ).succ:Fin 8)=(5:Fin 8):=by decide +kernel
 have h6:((((((((0:Fin 2)).succ).succ).succ).succ).succ).succ:Fin 8)=(6:Fin 8):=by decide +kernel
 have h7:(((((((((0:Fin 1)).succ).succ).succ).succ).succ).succ).succ:Fin 8)=(7:Fin 8):=by decide +kernel
 simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,h1,h2,h3,h4,h5,h6,h7]
set_option maxHeartbeats 1000000 in
abbrev Zeg (v:ℕ → ℝ) :
   eval v Zk=∑ i:Fin 8,eval v (Zeh i):=by
 have hc (i:ℕ):=Zef v (coefficients.getD i [])
 have hs:=Zef v (scale (1/1000) (add (varCode 0) (powerCode (varCode 2) 2)))
 simp only [Zem] at hc hs ⊢
 simp only [Zk,Zeh,bernParts,weightP,bernRest,eval_add,Z2x,
   List.map_map,Function.comp_def,eval_mul]
 simp_rw [hc,hs,mul_add]
 simp only [List.sum_map_add,mul_zero,add_zero]
 ring
def Zen:Zhr:=Zh5 17
def Zeo:Zhr:=Zh5 18
def Zep:Zhr:=Zh5 19
def Zeq:Zhr:=Zh5 20
def Zer:Zhr:=Zh5 21
def Zes:Zhr:=Zh5 22
def Zet:Zhr:=Zh5 23
def Zeu:Zhr:=Zh5 24
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zev (v:ℕ→ℝ):eval v (Zj [Zeh (0:Fin 8)])=eval v Zen:=bernVal v _ 17 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zew (v:ℕ→ℝ):eval v (Zj [Zeh (1:Fin 8)])=eval v Zeo:=bernVal v _ 18 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zex (v:ℕ→ℝ):eval v (Zj [Zeh (2:Fin 8)])=eval v Zep:=bernVal v _ 19 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zey (v:ℕ→ℝ):eval v (Zj [Zeh (3:Fin 8)])=eval v Zeq:=bernVal v _ 20 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zez (v:ℕ→ℝ):eval v (Zj [Zeh (4:Fin 8)])=eval v Zer:=bernVal v _ 21 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zf0 (v:ℕ→ℝ):eval v (Zj [Zeh (5:Fin 8)])=eval v Zes:=bernVal v _ 22 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zf1 (v:ℕ→ℝ):eval v (Zj [Zeh (6:Fin 8)])=eval v Zet:=bernVal v _ 23 (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zf2 (v:ℕ→ℝ):eval v (Zj [Zeh (7:Fin 8)])=eval v Zeu:=bernVal v _ 24 (by decide +kernel)
def Zge:List Zhr:= [Zen,Zeo,Zep,Zeq,Zer,Zes,Zet,Zeu]
def bernstein:Zhr:=Zj Zge
abbrev Zl (v:ℕ → ℝ):eval v bernstein=eval v Zk:=by
 have h0:=Zev v
 have h1:=Zew v
 have h2:=Zex v
 have h3:=Zey v
 have h4:=Zez v
 have h5:=Zf0 v
 have h6:=Zf1 v
 have h7:=Zf2 v
 simp only [Z2x,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
 simp only [bernstein,Zge,Z2x,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
 rw [←h0,←h1,←h2,←h3,←h4,←h5,←h6,←h7]
 simpa only [Zem,add_zero] using (Zeg v).symm
def dualCode:Zhr:=
 Zj [mul (varCode 30)
   (Zj [Zcv,scale (-1) Zco,
     scale (-1) (mul (varCode 29) weightRaw)]),
   qFiveRaw,scale (-1) (varCode 29),
   scale (-1/2) (powerCode (subCode (varCode 29) (constCode 1)) 2)]
def dual:Zhr:=dualCode
abbrev Z23:dualCode=dual:=by delta dual <;> rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 50000 in
def quotient:Zhr:=Zh5 26
def Zax:Zhr:=subCode (mul (varCode 29) (varCode 30)) (constCode 1)
def Zgf (m:List ℕ):Fin 8:= ⟨m.count 30%8,Nat.mod_lt _ (by decide)⟩
def Zgg (i:Fin 8) (p:Zhr):Zhr:=p.filter (fun a=>decide (Zgf a.1=i))
abbrev Zgh (v:ℕ → ℝ) (p:Zhr) :
   eval v p=∑ i:Fin 8,eval v (Zgg i p):=by
 induction p with
 | nil=>simp [Zgg,eval]
 | cons a p ih=>
   have h (i:Fin 8):eval v (Zgg i (a::p))=
       (if Zgf a.1=i then (a.2:ℝ)*(a.1.map v).prod else 0)+eval v (Zgg i p):=by
     by_cases hi:Zgf a.1=i <;> simp [Zgg,hi,eval]
   calc
     _ = (a.2:ℝ)*(a.1.map v).prod+∑ i:Fin 8,eval v (Zgg i p):=by rw [eval_cons,ih]
     _ = ∑ i:Fin 8,((if Zgf a.1=i then (a.2:ℝ)*(a.1.map v).prod else 0)+eval v (Zgg i p)):=by
       rw [Finset.sum_add_distrib]
       simp
     _ = _:=Finset.sum_congr rfl (fun i hi=>(h i).symm)
def Zgk (i:Fin 8):Fin 8:=i-1
abbrev Zgl (f:Fin 8 → ℝ):(∑ i,f (Zgk i))=∑ i,f i:=by
 exact Equiv.sum_comp (Equiv.subRight (1:Fin 8)) f
def Zgm (p n:ℝ) (A B W Q U V R T:Fin 8 → ℝ) (i:Fin 8):ℝ:=
 p*(A (Zgk i)-B (Zgk i)-n*W (Zgk i))+Q i-U i-(1/2)*V i-R i-
   ((n*p)*T (Zgk i)-T i)
abbrev Zgn (p n:ℝ) (A B W Q U V R T:Fin 8 → ℝ) :
   (∑ i,Zgm p n A B W Q U V R T i)=
     p*((∑ i,A i)-(∑ i,B i)-n*(∑ i,W i))+(∑ i,Q i)-(∑ i,U i)-(1/2)*(∑ i,V i)-
       (∑ i,R i)-((n*p)*(∑ i,T i)-(∑ i,T i)):=by
 simp only [Zgm,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
   ←Finset.mul_sum,Zgl]
abbrev Zh7 (v:ℕ → ℝ) (t:Fin 27) :
   eval v (Zh5 t)=∑ k,eval v (Zh6 t k):=by
 rw [Zh5,hPoly,rawH5,List.map_flatten,Zfu]
 simp only [List.map_ofFn,List.sum_ofFn,Function.comp_apply,Zh6,hPoly]
abbrev Zhh (v:ℕ → ℝ):eval v qFiveRaw=4*eval v Zdz:=by
 rw [qFiveRaw,eval_scale]
 norm_num
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8e (v:ℕ → ℝ) :
   eval v (Fg.integral Fh.qFive)=eval v qFiveRaw:=by
 have hw:(Fh.weight.drop 0).take 1=
     [(constCode (1/4),fun _=>(⟨0,0,0⟩:FU.Zht))]:=by decide +kernel
 have h:=Fh.Zhi v (1/4) Z6c Fh.qFive
 change eval v (integral (Fh.tensorProduct
   [(constCode (1/4),fun _=>(⟨0,0,0⟩:FU.Zht))] Fh.qFive))=
     ((1/4:ℚ):ℝ)*eval v (integral Fh.qFive) at h
 rw [←hw] at h
 change eval v (integral (Zdt 0))=_ at h
 rw [Ze5] at h
 rw [Zhh]
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h
 linarith only [h]
def Zh8 (k:Fin 8) (ts:List (Fin 27)):Zhr:=(ts.map (fun t=>Zh6 t k)).flatten
def Zh9 (ts:List (Fin 27)):Zhr:=Zj (ts.map Zh5)
abbrev Zha (v:ℕ → ℝ) (ts:List (Fin 27)) :
   (∑ k,eval v (Zh8 k ts))=eval v (Zh9 ts):=by
 simp only [Zh8,Zh9,Zfu,Z2x,List.map_map,Function.comp_def]
 induction ts with
 | nil=>simp
 | cons t ts ih=>
   simp only [List.map_cons,List.sum_cons]
   rw [Finset.sum_add_distrib,←Zh7,ih]
def liftVar (k:ℕ) (p:Zhr):Zhr:=p.map fun t=>(monomMul [k] t.1,t.2)
abbrev liftVarVal (v:ℕ→ℝ) (k:ℕ) (p:Zhr):eval v (liftVar k p)=v k * eval v p:=by
 induction p with
 | nil=>simp [liftVar]
 | cons a p ih=>
   simp only [liftVar,List.map_cons,eval_cons,Zcd,List.prod_cons,List.map_nil,List.prod_nil]
   rw [show eval v (List.map (fun t=>(monomMul [k] t.1,t.2)) p)=_ from ih]
   ring
def Zhb (k:Fin 8):Zhr:=scale 2 (liftVar 29 (Zh6 5 k)++Zh8 k [13,14,15,0,1,2,3])
def Zhc (k:Fin 8):Zhr:=Zh8 k [17,18,19,20,21,22,23,24]
abbrev Zhd (v:ℕ → ℝ) :
   (∑ k,eval v (Zhb k))=eval v Zcv:=by
 simp only [Zhb,eval_scale,Rat.cast_ofNat,eval_append,liftVarVal,←Finset.mul_sum]
 rw [Finset.sum_add_distrib,←Finset.mul_sum,←Zh7,Zha]
 simp only [Zh9,Zcv,Zgd,Z2x,Zfu,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_scale,Rat.cast_ofNat,add_zero,
   Zdd,Zde,Zdf,Zdg,Zdh,Zdi,Zdz,Zff,Zfg,Zfh,Zfi,eval_mul,eval_var,eval_nil]
 ring
abbrev Zhe (v:ℕ → ℝ) :
   (∑ k,eval v (Zhc k))=eval v bernstein:=by
 simpa only [Zhc,Zh9,bernstein,Zge,List.map_cons,List.map_nil,
   Zen,Zeo,Zep,Zeq,Zer,
   Zes,Zet,Zeu] using
     (Zha v [17,18,19,20,21,22,23,24])
def Zgo (i:Fin 8):Zhr:=[
 liftVar 30 [Zhb (Zgk i),
   scale (-1) (Zh8 (Zgk i) [5,6,7,8,9,10]),
   scale (-1) (liftVar 29 (Zgg (Zgk i) weightRaw))].flatten,
 scale 4 (Zh6 5 i),scale (-1) (Zgg i (varCode 29)),
 scale (-1/2) (Zgg i (powerCode (subCode (varCode 29) (constCode 1)) 2)),
 scale (-1) (Zhc i),
 scale (-1) (liftVar 29 (liftVar 30 (Zh6 26 (Zgk i)))++scale (-1) (Zh6 26 i))].flatten
def shiftR (k:ℕ) (r:Raw):Raw:=r.map fun x=>(monomMul [k] x.1,x.2)
abbrev shiftVal (v:ℕ→ℝ) (k:ℕ) (r:Raw):valR v (shiftR k r)=v k*valR v r:=by
 induction r with
 | nil=>simp [valR,shiftR]
 | cons a r ih=>
   simp only [valR,shiftR,List.map_cons,List.sum_cons,Zcd,List.map_nil,List.prod_nil,List.prod_cons] at ih ⊢
   rw [ih];ring
def rawH8 (k:Fin 8) (ts:List (Fin 27)):Raw:=keyRows (ts.map (fun t=>rawH t k))
abbrev rawH8Val (v:ℕ→ℝ) (k:Fin 8) (ts:List (Fin 27)):valR v (rawH8 k ts)=933120*eval v (Zh8 k ts):=by
 rw [rawH8,keyRowsVal,←rawSum,sumVal,Zh8,Zfu]
 simp only [List.map_map,Function.comp_def,Zh6,hVal]
 exact (List.sum_map_mul_left ts (fun t=>eval v (hPoly (rawH t k))) _)
abbrev rawHVal (v:ℕ→ℝ) (t:Fin 27) (k:Fin 8):valR v (rawH t k)=933120*eval v (hPoly (rawH t k)):=hVal v _
def smallGo (i:Fin 8):Zhr:=
 liftVar 30 (scale (-1) (liftVar 29 (Zgg (Zgk i) weightRaw)))++
 scale (-1) (Zgg i (varCode 29))++
 scale (-1/2) (Zgg i (powerCode (subCode (varCode 29) (constCode 1)) 2))
def goRaw (i:Fin 8):Raw:=
 let j:=Zgk i
 keyRows [shiftR 30 (rawScale 2 (shiftR 29 (rawH 5 j))),
 shiftR 30 (rawScale 2 (rawH8 j [13,14,15,0,1,2,3])),
 shiftR 30 (rawScale (-1) (rawH8 j [5,6,7,8,9,10])),
 rawScale 4 (rawH 5 i),
 rawScale (-1) (rawH8 i [17,18,19,20,21,22,23,24]),
 rawScale (-1) (shiftR 29 (shiftR 30 (rawH 26 j))),
 rawH 26 i,joinR (terms (smallGo i) 933120)]
abbrev pairSum (v:ℕ→ℝ) (a b:Raw):valR v (a++b)=valR v a+valR v b:=by simp [valR]
abbrev goRawVal (v:ℕ→ℝ) (i:Fin 8) (h:fits (smallGo i) 933120=true):
 valR v (goRaw i)=933120*eval v (Zgo i):=by
 unfold goRaw
 dsimp only
 rw [keyRowsVal]
 simp only [List.flatten_cons,List.flatten_nil,List.append_nil,joinVal,pairSum,rawScaleVal,shiftVal,rawH8Val,rawHVal,termVal v _ _ h]
 simp only [Zgo,smallGo,Zhb,Zhc,Zh6,Zfu,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,add_zero,
   eval_append,eval_scale,liftVarVal,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
 ring
def goCheck (i:Fin 8):Bool:=
 fits (smallGo i) 933120 && (goRaw i).all fun t=>t.2==0
abbrev goVal (v:ℕ→ℝ) (i:Fin 8) (h:goCheck i=true):eval v (Zgo i)=0:=by
 simp only [goCheck,Bool.and_eq_true] at h
 have hz:valR v (goRaw i)=0:=by
   unfold valR
   apply List.sum_eq_zero
   intro t ht
   obtain ⟨z,hz,rfl⟩:=List.mem_map.mp ht
   exact by rw [beq_iff_eq.mp (List.all_eq_true.mp h.2 z hz)];simp
 rw [goRawVal v i h.1] at hz
 linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zgr:goCheck (0:Fin 8)=true:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zgs:goCheck (1:Fin 8)=true:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zgt:goCheck (2:Fin 8)=true:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zgu:goCheck (3:Fin 8)=true:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zgv:goCheck (4:Fin 8)=true:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zgw:goCheck (5:Fin 8)=true:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zgx:goCheck (6:Fin 8)=true:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Zgy:goCheck (7:Fin 8)=true:=by decide +kernel
abbrev Zgp (v:ℕ→ℝ) (i:Fin 8):eval v (Zgo i)=0:=by
 apply goVal
 fin_cases i
 · exact Zgr
 · exact Zgs
 · exact Zgt
 · exact Zgu
 · exact Zgv
 · exact Zgw
 · exact Zgx
 · exact Zgy
abbrev Zgq (v:ℕ → ℝ) :
   (∑ i,eval v (Zgo i))=eval v dual-eval v bernstein-eval v (mul Zax quotient):=by
 let A:=fun i=>eval v (Zhb i)
 let B:=fun i=>eval v (Zh8 i [5,6,7,8,9,10])
 let W:=fun i=>eval v (Zgg i weightRaw)
 let Q:=fun i=>eval v (scale 4 (Zh6 5 i))
 let U:=fun i=>eval v (Zgg i (varCode 29))
 let V:=fun i=>eval v (Zgg i (powerCode (subCode (varCode 29) (constCode 1)) 2))
 let R:=fun i=>eval v (Zhc i)
 let T:=fun i=>eval v (Zh6 26 i)
 have h (i:Fin 8):eval v (Zgo i)=Zgm (v 30) (v 29) A B W Q U V R T i:=by
   simp only [Zgo,Zgm,A,B,W,Q,U,V,R,T,Zfu,liftVarVal,eval_append,
     List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_mul,eval_scale,eval_var,
     Z3n,Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero]
   norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
   ring
 simp_rw [h]
 rw [Zgn]
 dsimp only [A,B,W,Q,U,V,R,T]
 simp only [eval_scale,←Finset.mul_sum]
 rw [Zhd,Zhe,Zha,←Zh7,←Zh7,
   ←Zgh,←Zgh,←Zgh]
 simp only [dual,dualCode,Zcv,bernstein,Zco,Zdu,qFiveRaw,quotient,Zax,Z2x,Zfu,Zh9,Zdz,Ze0,Ze1,Ze2,Ze3,Ze4,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_mul,eval_scale,eval_var,
   Z3n,eval_const,Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero]
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
 ring
abbrev Z8m (v:ℕ → ℝ):eval v dual=eval v bernstein+eval v (mul Zax quotient):=by
 have h:=Zgq v
 simp only [Zgp,Finset.sum_const_zero] at h
 linarith only [h]
abbrev eval_dual (v:ℕ → ℝ) (hv:v 29*v 30=1):eval v dual=eval v bernstein:=by
 have h:=Z8m v
 have hc:eval v Zax=0:=by
   rw [Zax,Z3n,eval_mul,eval_var,eval_var,eval_const,hv]
   norm_num
 simpa only [eval_mul,hc,zero_mul,add_zero] using h
end FX
namespace Fd
def sign (x:ℝ):ℝ:=if 0 ≤ x then 1 else -1
abbrev sign_cases (x:ℝ):sign x = -1 ∨ sign x = 1:=by
 unfold sign
 split <;> simp
abbrev sign_sq (x:ℝ):(sign x)^2 = 1:=by
 rcases sign_cases x with h | h <;> norm_num [h]
abbrev Z9z {x y:ℝ} (hc:x^2+y^2=1) :
   |sign x-x| ≤ y^2:=by
 have hx : -1 ≤ x ∧ x ≤ 1:=by
   constructor <;> nlinarith [sq_nonneg y,sq_nonneg (x-1),sq_nonneg (x+1)]
 by_cases h:0 ≤ x
 · have hp:0 ≤ x*(1-x):=mul_nonneg h (by linarith [hx.2])
   rw [sign,if_pos h,abs_of_nonneg (by linarith [hx.2]:0 ≤ 1-x)]
   nlinarith
 · have hn:x ≤ 0:=le_of_not_ge h
   have hp:0 ≤ (-x)*(1+x):=mul_nonneg (by linarith) (by linarith [hx.1])
   rw [sign,if_neg h,abs_of_nonpos (by linarith [hx.1] : -1-x ≤ 0)]
   nlinarith
abbrev Za1 {x y:ℝ} (hc:x^2+y^2=1) :
   2*x*(sign x-x)+(sign x-x)^2=y^2:=by
 nlinarith [sign_sq x]
abbrev Zas {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1)
   (hX : |∑ i,x i| ≤ 1) (hK : ∑ i,(y i)^2 ≤ 3/2) :
   (∑ i,sign (x i)) = -1 ∨ (∑ i,sign (x i)) = 1:=by
 classical
 let P:=Finset.univ.filter (fun i:Fin n=>sign (x i) = 1)
 have hpoint (i:Fin n):sign (x i) =
     2*(if sign (x i)=1 then (1:ℝ) else 0)-1:=by
   rcases sign_cases (x i) with h | h <;> norm_num [h]
 have hsum : ∑ i,sign (x i)=2*(P.card:ℝ)-(n:ℝ):=by
   calc
     ∑ i,sign (x i) = ∑ i,(2*(if sign (x i)=1 then (1:ℝ) else 0)-1):=
       Finset.sum_congr rfl (fun i _=>hpoint i)
     _ = 2*(∑ i,if sign (x i)=1 then (1:ℝ) else 0)-(n:ℝ):=by
       rw [Finset.sum_sub_distrib,← Finset.mul_sum]
       simp
     _ = 2*(P.card:ℝ)-(n:ℝ):=by simp [P]
 have herr : |∑ i,(sign (x i)-x i)| ≤ 3/2:=by
   exact (Finset.abs_sum_le_sum_abs _ _).trans
     ((Finset.sum_le_sum (fun i _=>Z9z (hc i))).trans hK)
 have hbound : |∑ i,sign (x i)| ≤ 5/2:=by
   calc
     |∑ i,sign (x i)| = |(∑ i,x i)+∑ i,(sign (x i)-x i)| :=by
       rw [Finset.sum_sub_distrib]; congr 1; ring
     _ ≤ |∑ i,x i|+|∑ i,(sign (x i)-x i)| :=abs_add_le _ _
     _ ≤ 5/2:=by linarith
 have hreal:(-3:ℝ) < 2*(P.card:ℝ)-(n:ℝ) ∧
     2*(P.card:ℝ)-(n:ℝ) < 3:=by
   rw [hsum] at hbound
   constructor <;> linarith [(abs_le.mp hbound).1,(abs_le.mp hbound).2]
 have hint:(-3:ℤ) < 2*(P.card:ℤ)-(n:ℤ) ∧
     2*(P.card:ℤ)-(n:ℤ) < 3:=by exact_mod_cast hreal
 have hcases:2*(P.card:ℤ)-(n:ℤ) = -1 ∨
     2*(P.card:ℤ)-(n:ℤ) = 1:=by
   rcases hn with ⟨k,hk⟩
   omega
 rcases hcases with h | h
 · left; rw [hsum]; exact_mod_cast h
 · right; rw [hsum]; exact_mod_cast h
abbrev Zd1 {n:ℕ} (w f:Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
   (∑ i,w i*f i)^2 ≤ (∑ i,w i)*(∑ i,w i*(f i)^2):=by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · exact fun i _=>hw i
 · intro i hi
   exact mul_nonneg (hw i) (sq_nonneg (f i))
 · intro i hi
   nlinarith [sq_nonneg (w i*f i)]
end Fd
namespace F1
abbrev Z6j {n:ℕ} (a:Fin n → ℝ) (ha : ∀ i,0 ≤ a i) :
   ∑ i,(a i)^2 ≤ (∑ i,a i)^2:=by
 exact Finset.sum_sq_le_sq_sum_of_nonneg (fun i _=>ha i)
end F1
namespace F1
abbrev Zbc (n:ℕ) : ∀ a:Fin n → ℝ,
   (∀ i,0 ≤ a i) →
   0 ≤ (∑ i,a i)^3-3*(∑ i,a i)*(∑ i,(a i)^2)+2*(∑ i,(a i)^3):=by
 induction n with
 | zero=>intro a ha; simp
 | succ n ih=>
   intro a ha
   let b:Fin n → ℝ:=fun i=>a i.succ
   have h1:=ih b (fun i=>ha i.succ)
   have h2:=Z6j b (fun i=>ha i.succ)
   have h3:0 ≤ 3*a 0*((∑ i,b i)^2-∑ i,(b i)^2):=
     mul_nonneg (mul_nonneg (by norm_num) (ha 0)) (sub_nonneg.mpr h2)
   rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
   change 0 ≤ (a 0+∑ i,b i)^3-3*(a 0+∑ i,b i)*((a 0)^2+∑ i,(b i)^2)+
     2*((a 0)^3+∑ i,(b i)^3)
   nlinarith
end F1
namespace Fe
abbrev Zw {f t q:ℝ} {m:ℕ} (ht:0 ≤ t) (hq0:0 ≤ q)
   (hq1:q ≤ 1) (hid:1-f^2=t^m*q) :
   -1 ≤ f ∧ f ≤ 1 ∧ 1-f^2 ≤ t^m:=by
 have hd0:0 ≤ t^m*q:=mul_nonneg (pow_nonneg ht m) hq0
 have hs:f^2 ≤ 1:=by nlinarith
 have hlo : -1 ≤ f:=by nlinarith [sq_nonneg (f+1)]
 have hhi:f ≤ 1:=by nlinarith [sq_nonneg (f-1)]
 refine ⟨hlo,hhi,?_⟩
 calc
   1-f^2 = t^m*q:=hid
   _ ≤ t^m*1:=mul_le_mul_of_nonneg_left hq1 (pow_nonneg ht m)
   _ = t^m:=mul_one _
def S1 (t:ℝ):ℝ:=1+t/2
def Q1 (t:ℝ):ℝ:=3/4+t/4
def R1 (_t:ℝ):ℝ:=1/4
def S2 (t:ℝ):ℝ:=1+t/2+3*t^2/8
def Q2 (t:ℝ):ℝ:=5/8+15*t/64+9*t^2/64
def R2 (t:ℝ):ℝ:=3/8+9*t/64
def S3 (t:ℝ):ℝ:=1+t/2+3*t^2/8+5*t^3/16
def Q3 (t:ℝ):ℝ:=35/64+7*t/32+35*t^2/256+25*t^3/256
def R3 (t:ℝ):ℝ:=29/64+15*t/64+25*t^2/256
abbrev Zam {x y:ℝ} (hc:x^2+y^2=1) :
   -1 ≤ x*S1 (y^2) ∧ x*S1 (y^2) ≤ 1 ∧
     1-(x*S1 (y^2))^2 ≤ y^4:=by
 have ht0:0 ≤ y^2:=sq_nonneg y
 have ht1:y^2 ≤ 1:=by nlinarith [sq_nonneg x]
 have hx:x^2=1-y^2:=by linarith
 have hq0:0 ≤ Q1 (y^2):=by unfold Q1; positivity
 have hr0:0 ≤ R1 (y^2):=by unfold R1; positivity
 have hrem:1-Q1 (y^2)=(1-y^2)*R1 (y^2):=by unfold Q1 R1; ring
 have hrem0:0 ≤ (1-y^2)*R1 (y^2):=mul_nonneg (sub_nonneg.mpr ht1) hr0
 have hq1:Q1 (y^2) ≤ 1:=by linarith
 have hid:1-(x*S1 (y^2))^2=(y^2)^2*Q1 (y^2):=by
   rw [mul_pow,hx]
   unfold S1 Q1
   ring
 have h:=Zw ht0 hq0 hq1 hid
 convert h using 1 <;> ring
abbrev odd_sign1 {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1) :
   1 ≤ (∑ i,x i*S1 ((y i)^2))^2+∑ i,(y i)^4:=by
 have hb (i:Fin n):=Zam (hc i)
 have hodd:=FR.Z6q hn
   (fun i=>x i*S1 ((y i)^2)) (fun i=> ⟨(hb i).1,(hb i).2.1⟩)
 exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _=>(hb i).2.2)))
abbrev Zan {x y:ℝ} (hc:x^2+y^2=1) :
   -1 ≤ x*S2 (y^2) ∧ x*S2 (y^2) ≤ 1 ∧
     1-(x*S2 (y^2))^2 ≤ y^6:=by
 have ht0:0 ≤ y^2:=sq_nonneg y
 have ht1:y^2 ≤ 1:=by nlinarith [sq_nonneg x]
 have hx:x^2=1-y^2:=by linarith
 have hq0:0 ≤ Q2 (y^2):=by unfold Q2; positivity
 have hr0:0 ≤ R2 (y^2):=by unfold R2; positivity
 have hrem:1-Q2 (y^2)=(1-y^2)*R2 (y^2):=by unfold Q2 R2; ring
 have hrem0:0 ≤ (1-y^2)*R2 (y^2):=mul_nonneg (sub_nonneg.mpr ht1) hr0
 have hq1:Q2 (y^2) ≤ 1:=by linarith
 have hid:1-(x*S2 (y^2))^2=(y^2)^3*Q2 (y^2):=by
   rw [mul_pow,hx]
   unfold S2 Q2
   ring
 have h:=Zw ht0 hq0 hq1 hid
 convert h using 1 <;> ring
abbrev odd_sign2 {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1) :
   1 ≤ (∑ i,x i*S2 ((y i)^2))^2+∑ i,(y i)^6:=by
 have hb (i:Fin n):=Zan (hc i)
 have hodd:=FR.Z6q hn
   (fun i=>x i*S2 ((y i)^2)) (fun i=> ⟨(hb i).1,(hb i).2.1⟩)
 exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _=>(hb i).2.2)))
abbrev Zao {x y:ℝ} (hc:x^2+y^2=1) :
   -1 ≤ x*S3 (y^2) ∧ x*S3 (y^2) ≤ 1 ∧
     1-(x*S3 (y^2))^2 ≤ y^8:=by
 have ht0:0 ≤ y^2:=sq_nonneg y
 have ht1:y^2 ≤ 1:=by nlinarith [sq_nonneg x]
 have hx:x^2=1-y^2:=by linarith
 have hq0:0 ≤ Q3 (y^2):=by unfold Q3; positivity
 have hr0:0 ≤ R3 (y^2):=by unfold R3; positivity
 have hrem:1-Q3 (y^2)=(1-y^2)*R3 (y^2):=by unfold Q3 R3; ring
 have hrem0:0 ≤ (1-y^2)*R3 (y^2):=mul_nonneg (sub_nonneg.mpr ht1) hr0
 have hq1:Q3 (y^2) ≤ 1:=by linarith
 have hid:1-(x*S3 (y^2))^2=(y^2)^4*Q3 (y^2):=by
   rw [mul_pow,hx]
   unfold S3 Q3
   ring
 have h:=Zw ht0 hq0 hq1 hid
 convert h using 1 <;> ring
abbrev odd_sign3 {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1) :
   1 ≤ (∑ i,x i*S3 ((y i)^2))^2+∑ i,(y i)^8:=by
 have hb (i:Fin n):=Zao (hc i)
 have hodd:=FR.Z6q hn
   (fun i=>x i*S3 ((y i)^2)) (fun i=> ⟨(hb i).1,(hb i).2.1⟩)
 exact hodd.trans (add_le_add le_rfl (Finset.sum_le_sum (fun i _=>(hb i).2.2)))
end Fe
namespace FH
abbrev Z7 {X U K:ℝ} (hX : |X| ≤ 1) (hU : |U| ≤ K) :
   |X*U| ≤ K:=by
 calc
   |X * U| = |X| * |U| :=abs_mul _ _
   _ ≤ 1*K:=mul_le_mul hX hU (abs_nonneg U) (by norm_num)
   _=K:=one_mul _
abbrev Zbe {X Y U Z K:ℝ} (hX : |X| ≤ 1) (hU : |U| ≤ K)
   (hY:Y^2 ≤ K) :
   X^2+Y^2-9*K ≤ (X-4*U)^2+(3*Y-4*Z)^2:=by
 have hprod:X*U ≤ K:=(le_abs_self _).trans (Z7 hX hU)
 nlinarith [sq_nonneg (4*U),sq_nonneg (3*Y-4*Z)]
abbrev Z47 {X Y U U₂ Z Z₅ K:ℝ} (hX : |X| ≤ 1)
   (hU : |U| ≤ K) (hU₂ : |U₂| ≤ K) (hY:Y^2 ≤ K) :
   X^2+Y^2-57*K ≤ (X-12*U+16*U₂)^2+(5*Y-20*Z+16*Z₅)^2:=by
 have hprod:X*U ≤ K:=(le_abs_self _).trans (Z7 hX hU)
 have hprod₂ : -K ≤ X*U₂:=(abs_le.mp (Z7 hX hU₂)).1
 nlinarith [sq_nonneg (12*U-16*U₂),sq_nonneg (5*Y-20*Z+16*Z₅)]
abbrev Z45 {N K S B C D F H:ℝ}
   (hC:C ≤ N^2) (hF:F ≤ N^2)
   (hB:S-9*K ≤ B) (hD:S-57*K ≤ D)
   (hH:H=(173/960:ℝ)*N^2-(577/15360:ℝ)*S-
     (1057/6144:ℝ)*(N-2*K)^2+(223/6144:ℝ)*B-
     (31/3840:ℝ)*C+(13/10240:ℝ)*D-(1/10240:ℝ)*F) :
   (1057/1536:ℝ)*K*(N-K)-(2043/5120:ℝ)*K ≤ H:=by
 rw [hH]
 nlinarith
abbrev Zac {N K S B J:ℝ} (hB:S-9*K ≤ B)
   (hJ:J=K*(N-K)/4+(B-S)/32) :
   K*(N-K)/4-9*K/32 ≤ J:=by
 rw [hJ]
 linarith
abbrev Z63 {d K E:ℝ} (hd:0 ≤ d) (hdmax:d ≤ 2/15)
   (hKd:d*K ≤ 1/3) (hE:E ≤ 0)
   (hLower : -1/2+
     (3*d^4+62*d^3+553*d^2+2806*d+8456)*K*(2/3-d*K)/12288 ≤ E) :
   K ≤ 3/2:=by
 by_contra h
 have hK:(3/2:ℝ) < K:=lt_of_not_ge h
 let P:ℝ:=3*d^4+62*d^3+553*d^2+2806*d+8456
 let B:ℝ:=K*(2/3-d*K)
 have hcorner:0 ≤ (K-3/2)*(2/3-d*K-3*d/2):=
   mul_nonneg (by linarith) (by linarith)
 have hB:1-9*d/4 ≤ B:=by dsimp [B]; nlinarith [hcorner]
 have hP0:0 ≤ P:=by dsimp [P]; positivity
 have hP:8456+2806*d ≤ P:=by
   have hr:0 ≤ 3*d^4+62*d^3+553*d^2:=by positivity
   dsimp [P]
   linarith
 have hb0:0 ≤ 1-9*d/4:=by linarith
 have hPB:=mul_le_mul hP hB hb0 hP0
 have hfactor:0 ≤ (2/15-d)*(16220+(12627/2:ℝ)*(2/15+d)):=by
   apply mul_nonneg (by linarith)
   positivity
 have hM:(463582/75:ℝ) ≤ (8456+2806*d)*(1-9*d/4):=by
   nlinarith [hfactor]
 have hLB : -1/2+P*B/12288 ≤ E:=by
   simpa only [P,B,mul_assoc] using hLower
 nlinarith
abbrev Z3v {N K S H d E:ℝ} (hd:0 ≤ d) (hK:0 ≤ K)
   (hKmax:K ≤ 3/2) (hOdd:1 ≤ S+K)
   (hH:(1057/1536:ℝ)*K*(N-K)-(2043/5120:ℝ)*K ≤ H)
   (hE:(S-1)/2+d*H ≤ E) :
   K*(-1/2+d*((1057/1536:ℝ)*(N-3/2)-(2043/5120:ℝ))) ≤ E:=by
 have hmul:=mul_le_mul_of_nonneg_left hH hd
 have hrem:0 ≤ d*(1057/1536:ℝ)*K*(3/2-K):=by
   apply mul_nonneg
   · positivity
   · linarith
 nlinarith
abbrev Z5p {K V W T X Y U Z:ℝ}
   (hP:0 ≤ K+X^2-1-X*U/2+V/2+(U^2-W)/16)
   (hU:U^2 ≤ (3/2:ℝ)*V) (hZ:Z^2 ≤ (3/2:ℝ)*(K-V)) :
   (127/5760:ℝ)*K+Y^2/4+(49/1920:ℝ)*V+W/1152+T/960 ≤
     (X^2-1)/2+Y^2-K/4-(X*U+Y*Z)/4+
     (4627/5760:ℝ)*K+(559/1920:ℝ)*V-(35/1152:ℝ)*W+T/960:=by
 have hs:0 ≤ (3/4:ℝ)*(Y-Z/6)^2:=by positivity
 nlinarith
end FH
namespace FQ
namespace Data
variable {n:ℕ} (c:Data n)
def rootFour (t:ℝ):ℝ:=
 t*(1+(1-t)/2+3*(1-t)^2/8+5*(1-t)^3/16)
abbrev rootFour_le {x:ℝ} (hx0:0 ≤ x) (hx1:x ≤ 1):rootFour (x^2) ≤ x:=by
 have hpoly:0 ≤ x*(1-x)^4*(5*x^3+20*x^2+29*x+16)/16:=by positivity
 have hid:x-rootFour (x^2)=x*(1-x)^4*(5*x^3+20*x^2+29*x+16)/16:=by
   unfold rootFour
   ring
 linarith
abbrev Z6w (i:Fin n) :
   c.u i ≤ (c.y i)^2-(c.x i)^2*(c.y i)^2/2-
     3*(c.x i)^2*(c.y i)^4/8-5*(c.x i)^2*(c.y i)^6/16:=by
 have hroot:=rootFour_le (abs_nonneg (c.x i)) (c.abs_x i)
 rw [sq_abs] at hroot
 have hu:c.u i ≤ 1-|c.x i| :=by
   have hx:=c.Z7l i
   have ha:=c.alignment i
   rcases c.signs i with hs | hs
   · have hn:c.x i ≤ 0:=by rw [hs] at ha;linarith
     simp only [u,hs,abs_of_nonpos hn]
     linarith [hx.1]
   · have hn:0 ≤ c.x i:=by rw [hs] at ha;simpa using ha
     simp only [u,hs,abs_of_nonneg hn]
     linarith
 have hid:1-rootFour ((c.x i)^2)=
     (c.y i)^2-(c.x i)^2*(c.y i)^2/2-
     3*(c.x i)^2*(c.y i)^4/8-5*(c.x i)^2*(c.y i)^6/16:=by
   rw [show (c.x i)^2=1-(c.y i)^2 by linarith [c.circle i]]
   unfold rootFour
   ring
 linarith
abbrev oriented_L1 :
   0 ≤ c.X+c.K-c.raw 5/2-3*c.raw 6/8-5*c.raw 7/16-1:=by
 have h:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>c.Z6w i)
 rw [c.sum_u] at h
 simp_rw [mul_assoc] at h
 simp only [Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum] at h
 have h':1-c.X ≤ c.K-c.raw 5/2-3*c.raw 6/8-5*c.raw 7/16:=by
   simpa only [raw,moment,pow_zero,mul_one,K] using h
 linarith
abbrev Z1r (i:Fin n) {lam:ℝ} (hlam0 : -1/2 ≤ lam) (hlam1:lam ≤ 1) :
   -1 ≤ c.x i*(1-lam*(c.y i)^2) ∧ c.x i*(1-lam*(c.y i)^2) ≤ 1:=by
 have hy:(c.y i)^2 ≤ 1:=by nlinarith [c.circle i,sq_nonneg (c.x i)]
 have hlo:0 ≤ 1-lam*(c.y i)^2:=by
   have h:=mul_nonneg (sub_nonneg.mpr hlam1) (sq_nonneg (c.y i))
   nlinarith
 have hhi:1-lam*(c.y i)^2 ≤ 1+(c.y i)^2/2:=by
   have h:=mul_nonneg (show 0 ≤ lam+1/2 by linarith) (sq_nonneg (c.y i))
   nlinarith
 have habscircle : |c.x i|^2+(c.y i)^2=1:=by rw [sq_abs];exact c.circle i
 have hsign:=(Fe.Zam habscircle).2.1
 have hb : |c.x i*(1-lam*(c.y i)^2)| ≤ 1:=by
   rw [abs_mul,abs_of_nonneg hlo]
   exact (mul_le_mul_of_nonneg_left hhi (abs_nonneg _)).trans (by
     simpa only [Fe.S1] using hsign)
 exact abs_le.mp hb
abbrev Z6p {lam:ℝ} (hlam0 : -1/2 ≤ lam) (hlam1:lam ≤ 1) :
   0 ≤ c.K+c.X^2-1-2*lam*c.X*c.raw 3+2*lam*c.raw 5+
     lam^2*((c.raw 3)^2-c.raw 6):=by
 have h:=FR.Z6q c.odd
   (fun i=>c.x i*(1-lam*(c.y i)^2))
   (fun i=>c.Z1r i hlam0 hlam1)
 have hs:(∑ i,c.x i*(1-lam*(c.y i)^2))=c.X-lam*c.raw 3:=by
   simp only [raw,moment,pow_one,pow_zero,mul_one,X]
   calc
     _ = ∑ i,(c.x i-lam*(c.x i*(c.y i)^2)):=
       Finset.sum_congr rfl (fun i _=>by ring)
     _ = _:=by rw [Finset.sum_sub_distrib,Finset.mul_sum]
 have hd:(∑ i,(1-(c.x i*(1-lam*(c.y i)^2))^2))=
     c.K+2*lam*c.raw 5-lam^2*c.raw 6:=by
   simp only [raw,moment,pow_zero,mul_one,K]
   rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
   apply Finset.sum_congr rfl
   intro i hi
   linear_combination -(c.circle i)
 rw [hs,hd] at h
 nlinarith
abbrev Z3s (a b:ℕ):0 ≤ c.moment (2*a) (2*b) 0:=by
 unfold moment
 apply Finset.sum_nonneg
 intro i hi
 rw [show 2*a=a*2 by omega,show 2*b=b*2 by omega,pow_mul,pow_mul]
 positivity
abbrev Zav (i:Fin n):(c.x i)^2*(c.y i)^2/2 ≤ c.x i*c.u i:=by
 let a:=c.sigma i*c.x i
 have ha:0 ≤ a:=c.alignment i
 have hpos:0 ≤ a*(1-a)^2*(a+2)/2:=by positivity
 have hid:c.x i*c.u i-(c.x i)^2*(c.y i)^2/2=a*(1-a)^2*(a+2)/2:=by
   have hy:(c.y i)^2=1-(c.x i)^2:=by linarith [c.circle i]
   rcases c.signs i with hs | hs <;> dsimp [a,u] <;> rw [hs,hy] <;> ring
 linarith
abbrev Z8q:c.raw 5/2 ≤ c.raw 22 ∧ c.raw 22 ≤ c.K/2:=by
 have hlow:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>c.Zav i)
 have hsum:(∑ i,(c.u i)^2)=c.K-2*c.raw 22:=by
   simp only [K,raw,moment,pow_one,pow_zero,mul_one]
   simp_rw [c.Za1]
   simp_rw [mul_assoc]
   rw [Finset.sum_sub_distrib,Finset.mul_sum]
 have hnon:0 ≤ ∑ i,(c.u i)^2:=Finset.sum_nonneg (fun i _=>sq_nonneg _)
 constructor
 · simpa only [raw,moment,pow_one,pow_zero,mul_one,←Finset.sum_div] using hlow
 · linarith
end Data
export Data (rootFour rootFour_le Z6w oriented_L1 Z1r Z6p Z3s Zav Z8q)
end FQ
namespace F3
abbrev Z61 {K E:ℝ} (hKmax:K ≤ 7/2) (hE:E ≤ 0)
   (hLower : -1/2+(11627/153600:ℝ)*K*(7-K) ≤ E):K ≤ 9/8:=by
 by_contra h
 have hK:(9/8:ℝ) < K:=lt_of_not_ge h
 have hp:0 ≤ (K-9/8)*(47/8-K):=mul_nonneg (by linarith) (by linarith)
 nlinarith
end F3
namespace FQ.Data
open FQ
variable {n:ℕ} (c:Data n)
abbrev sum_y_four:(∑ i,(c.y i)^4)=c.K-c.raw 5:=by
 have h:=c.Z6b 2
 simpa only [moment,raw,pow_zero,one_mul,mul_one,K] using h
abbrev sum_y_six:(∑ i,(c.y i)^6)=c.K-c.raw 5-c.raw 6:=by
 have h:=c.Z6b 4
 simp only [moment,raw,pow_zero,one_mul,mul_one] at h
 rw [c.sum_y_four] at h
 simpa only [raw,moment,pow_zero,mul_one,K] using h
abbrev sum_y_eight:(∑ i,(c.y i)^8)=c.K-c.raw 5-c.raw 6-c.raw 7:=by
 have h:=c.Z6b 6
 simp only [moment,raw,pow_zero,one_mul,mul_one] at h
 rw [c.sum_y_six] at h
 simpa only [raw,moment,pow_zero,mul_one,K] using h
abbrev cauchy_U:(c.raw 3)^2 ≤ (3/2:ℝ)*c.raw 5:=by
 have h:=Fd.Zd1 (fun i=>(c.y i)^2) c.x (fun i=>sq_nonneg _)
 have hu:(∑ i,(c.y i)^2*c.x i)=c.raw 3:=by
   simp only [raw,moment,pow_one,pow_zero,mul_one]
   exact Finset.sum_congr rfl (fun i _=>by ring)
 have hv:(∑ i,(c.y i)^2*(c.x i)^2)=c.raw 5:=by
   simp only [raw,moment,pow_zero,mul_one]
   exact Finset.sum_congr rfl (fun i _=>by ring)
 rw [hu,hv] at h
 change (c.raw 3)^2 ≤ c.K*c.raw 5 at h
 have hv0:0 ≤ c.raw 5:=by simpa only [raw] using c.Z3s 1 1
 exact h.trans (mul_le_mul_of_nonneg_right c.minor hv0)
abbrev cauchy_Z:(c.raw 4)^2 ≤ (3/2:ℝ)*(c.K-c.raw 5):=by
 have h:=Fd.Zd1 (fun i=>(c.y i)^2) c.y (fun i=>sq_nonneg _)
 have hz:(∑ i,(c.y i)^2*c.y i)=c.raw 4:=by
   simp only [raw,moment,pow_zero,one_mul,mul_one]
   exact Finset.sum_congr rfl (fun i _=>by ring)
 have h4:(∑ i,(c.y i)^2*(c.y i)^2)=c.K-c.raw 5:=by
   rw [←c.sum_y_four]
   exact Finset.sum_congr rfl (fun i _=>by ring)
 rw [hz,h4] at h
 change (c.raw 4)^2 ≤ c.K*(c.K-c.raw 5) at h
 have hv0:0 ≤ c.K-c.raw 5:=by
   rw [←c.sum_y_four]
   exact Finset.sum_nonneg (fun i _=>by positivity)
 exact h.trans (mul_le_mul_of_nonneg_right c.minor hv0)
def Z5m:ℝ:=
 (c.X^2-1)/2+c.Y^2-c.K/4-(c.X*c.raw 3+c.Y*c.raw 4)/4+
 (4627/5760:ℝ)*c.K+(559/1920:ℝ)*c.raw 5-(35/1152:ℝ)*c.raw 6+c.raw 7/960
abbrev Z5o :
   (127/5760:ℝ)*c.K+c.Y^2/4+(49/1920:ℝ)*c.raw 5+c.raw 6/1152+c.raw 7/960 ≤
     c.Z5m:=by
 have h:=c.Z6p (lam:=1/4) (by norm_num) (by norm_num)
 have hp:0 ≤ c.K+c.X^2-1-c.X*c.raw 3/2+c.raw 5/2+((c.raw 3)^2-c.raw 6)/16:=by
   convert h using 1 <;> ring
 exact FH.Z5p hp c.cauchy_U c.cauchy_Z
abbrev Z5n:c.K/64 ≤ c.Z5m:=by
 have h:=c.Z5o
 have hv:0 ≤ c.raw 5:=by simpa only [raw] using c.Z3s 1 1
 have hw:0 ≤ c.raw 6:=by simpa only [raw] using c.Z3s 1 2
 have ht:0 ≤ c.raw 7:=by simpa only [raw] using c.Z3s 1 3
 nlinarith [c.Z2,sq_nonneg c.Y]
abbrev Z6s:1 ≤ (c.X+c.raw 3/2)^2+c.K-c.raw 5:=by
 have h:=Fe.odd_sign1 c.odd c.x c.y c.circle
 have hp (i:Fin n):c.x i*Fe.S1 ((c.y i)^2)=
     c.x i+c.x i*(c.y i)^2/2:=by unfold Fe.S1;ring
 have hs:(∑ i,c.x i*Fe.S1 ((c.y i)^2))=c.X+c.raw 3/2:=by
   simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div]
   simp only [X,raw,moment,pow_one,pow_zero,mul_one]
 rw [hs,c.sum_y_four] at h
 linarith
abbrev Z6u:1 ≤ (c.X+c.raw 3/2+3*c.raw 11/8)^2+c.K-c.raw 5-c.raw 6:=by
 have h:=Fe.odd_sign2 c.odd c.x c.y c.circle
 have hp (i:Fin n):c.x i*Fe.S2 ((c.y i)^2)=
     c.x i+c.x i*(c.y i)^2/2+(3/8:ℝ)*(c.x i*(c.y i)^4):=by
   unfold Fe.S2
   ring
 have hs:(∑ i,c.x i*Fe.S2 ((c.y i)^2))=
     c.X+c.raw 3/2+3*c.raw 11/8:=by
   simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
   simp only [X,raw,moment,pow_one,pow_zero,mul_one]
   ring
 rw [hs,c.sum_y_six] at h
 linarith
abbrev Z6t :
   1 ≤ (c.X+c.raw 3/2+3*c.raw 11/8+5*c.raw 12/16)^2+c.K-c.raw 5-c.raw 6-c.raw 7:=by
 have h:=Fe.odd_sign3 c.odd c.x c.y c.circle
 have hp (i:Fin n):c.x i*Fe.S3 ((c.y i)^2)=
     c.x i+c.x i*(c.y i)^2/2+(3/8:ℝ)*(c.x i*(c.y i)^4)+
       (5/16:ℝ)*(c.x i*(c.y i)^6):=by
   unfold Fe.S3
   ring
 have hs:(∑ i,c.x i*Fe.S3 ((c.y i)^2))=
     c.X+c.raw 3/2+3*c.raw 11/8+5*c.raw 12/16:=by
   simp_rw [hp,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
   simp only [X,raw,moment,pow_one,pow_zero,mul_one]
   ring
 rw [hs,c.sum_y_eight] at h
 linarith
end FQ.Data
namespace Fa
open FV FP FQ
def difference (p q:Zhr):Zhr:=subCode p q
def square (p:Zhr):Zhr:=mul p p
def xCode:Zhr:=difference (constCode 1) (varCode 1)
def firstCode:Zhr:=difference (difference (constCode 1) (square xCode)) (square (varCode 2))
def l1Code:Zhr:=Zj [varCode 0,scale (-1) (varCode 1),
 scale (-1/2) (varCode 5),scale (-3/8) (varCode 6),scale (-5/16) (varCode 7)]
@[simp] lemma Z34 (v:ℕ → ℝ) (p q:Zhr) :
   eval v (difference p q)=eval v p-eval v q:=by
 exact Z3n v p q
@[simp] lemma eval_square (v:ℕ → ℝ) (p:Zhr) :
   eval v (square p)=(eval v p)^2:=by rw [square,eval_mul,pow_two]
@[simp] lemma eval_x {n:ℕ} (c:Data n):eval c.raw xCode=c.X:=by
 simp only [xCode,Z34,eval_const,eval_var,raw,moment,pow_one,pow_zero,mul_one,X]
 norm_num
def linearCode (κ:ℚ) (j:Fin 20):Zhr:=
 match j.val with
 | 0=>varCode 1
 | 1=>varCode 0
 | 2=>difference (constCode κ) (varCode 0)
 | 3=>varCode 5
 | 4=>varCode 6
 | 5=>varCode 7
 | 6=>difference (varCode 0) (varCode 5)
 | 7=>difference (difference (varCode 0) (varCode 5)) (varCode 6)
 | 8=>difference (difference (difference (varCode 0) (varCode 5))
     (varCode 6)) (varCode 7)
 | 9=>difference (varCode 5) (varCode 6)
 | 10=>difference (varCode 6) (varCode 7)
 | 11=>difference (varCode 0) (varCode 1)
 | 12=>add (constCode 1) (varCode 2)
 | 13=>difference (constCode 1) (varCode 2)
 | 14=>varCode 22
 | 15=>difference (scale (1/2) (varCode 0)) (varCode 22)
 | 16=>difference (varCode 22) (scale (1/2) (varCode 5))
 | 17=>add (constCode 1) xCode
 | 18=>difference (constCode (3/2)) (varCode 0)
 | _=>constCode 1
abbrev Z5r {n:ℕ} (c:Data n) (κ:ℚ) (hκ:c.K ≤ (κ:ℝ))
   (j:Fin 20):0 ≤ eval c.raw (linearCode κ j):=by
 have hK:=c.Z2
 have hKmax:=c.K_le
 have hX:=abs_le.mp c.abs_X
 have hY:=abs_le.mp c.abs_Y
 have ht:=abs_le.mp (c.raw_bound 1 (by norm_num) (by norm_num))
 have hV:0 ≤ c.raw 5:=by simpa only [raw] using c.Z3s 1 1
 have hW:0 ≤ c.raw 6:=by simpa only [raw] using c.Z3s 1 2
 have hT:0 ≤ c.raw 7:=by simpa only [raw] using c.Z3s 1 3
 have h4:=c.Z6b 2
 have h6:=c.Z6b 4
 have h8:=c.Z6b 6
 have hVdiff:=c.Z6a 2 2 0
 have hWdiff:=c.Z6a 2 4 0
 have h40:=c.Z3s 0 2
 have h60:=c.Z3s 0 3
 have h80:=c.Z3s 0 4
 have h42:=c.Z3s 2 1
 have h44:=c.Z3s 2 2
 change 0 ≤ c.moment 0 4 0 at h40
 change 0 ≤ c.moment 0 6 0 at h60
 change 0 ≤ c.moment 0 8 0 at h80
 change 0 ≤ c.moment 4 2 0 at h42
 change 0 ≤ c.moment 4 4 0 at h44
 have hH:=c.Z8q
 have htX:c.raw 1=1-c.X:=by simp only [raw,moment,pow_one,pow_zero,mul_one,X]
 have hKraw:=c.raw_K
 have hYraw:=c.raw_Y
 change c.moment 0 4 0=c.raw 0-c.raw 5 at h4
 change c.moment 0 6 0=c.moment 0 4 0-c.raw 6 at h6
 change c.moment 0 8 0=c.moment 0 6 0-c.raw 7 at h8
 change c.moment 4 2 0=c.raw 5-c.raw 6 at hVdiff
 change c.moment 4 4 0=c.raw 6-c.raw 7 at hWdiff
 fin_cases j <;>
   norm_num [linearCode,Z34,eval_add,eval_scale,eval_const,eval_var,eval_x] <;>
   linarith
def signedIndex (i:Fin 28):ℕ:=if i.val<2 then i.val else i.val+1
abbrev Zat (i:Fin 28):signedIndex i<29:=by
 unfold signedIndex
 split_ifs <;> omega
abbrev Zau (i:Fin 28):signedIndex i ≠ 2:=by
 unfold signedIndex
 split_ifs <;> omega
def Z8p (i:Fin 28) (negative:Bool):Zhr:=
 add (varCode 0) (scale (if negative then -1 else 1) (varCode (signedIndex i)))
abbrev Z8r {n:ℕ} (c:Data n) (i:Fin 28) (negative:Bool) :
   0 ≤ eval c.raw (Z8p i negative):=by
 have h:=abs_le.mp (c.raw_bound (signedIndex i) (Zat i) (Zau i))
 rw [Z8p,eval_add,eval_scale,eval_var,eval_var,c.raw_K]
 cases negative <;> norm_num <;> linarith
def Zo (i:Fin 28) (imaginary negative:Bool):Zhr:=
 add (varCode 0) (scale (if negative then -1 else 1)
   (mul (if imaginary then varCode 2 else xCode) (varCode (signedIndex i))))
abbrev Zt {n:ℕ} (c:Data n) (i:Fin 28)
   (imaginary negative:Bool):0 ≤ eval c.raw (Zo i imaginary negative):=by
 have hi:=c.raw_bound (signedIndex i) (Zat i) (Zau i)
 have hX:=abs_le.mp (FH.Z7 c.abs_X hi)
 have hY:=abs_le.mp (FH.Z7 c.abs_Y hi)
 cases imaginary <;> cases negative <;>
   norm_num [Zo,eval_add,eval_scale,eval_mul,eval_var,eval_x,c.raw_K,c.raw_Y] <;>
   linarith
abbrev Z49 {n:ℕ} (c:Data n):0 ≤ eval c.raw firstCode:=by
 have h:=c.first
 change c.X^2+c.Y^2 ≤ 1 at h
 rw [firstCode,Z34,Z34,eval_const,eval_square,eval_square,
   eval_x,eval_var,c.raw_Y]
 norm_num
 linarith
abbrev Z5k {n:ℕ} (c:Data n):0 ≤ eval c.raw l1Code:=by
 have h:=c.oriented_L1
 rw [l1Code,Z2x]
 norm_num [eval_scale,eval_var]
 rw [c.raw_K]
 have htX:c.raw 1=1-c.X:=by simp only [raw,moment,pow_one,pow_zero,mul_one,X]
 rw [htX]
 linarith
end Fa
namespace F7
open FV
inductive Nonnegative (α:Type*) where
 | leaf (a:α)
 | mul (a b:Nonnegative α)
 | scale (numerator denominator:ℕ) (a:Nonnegative α)
 | square (p:Zhr)
deriving Repr
def Nonnegative.polynomial {α:Type*} (atom:α → Zhr):Nonnegative α → Zhr
 | .leaf a=>atom a
 | .mul a b=>FV.mul (a.polynomial atom) (b.polynomial atom)
 | .scale n d a=>FV.scale ((n:ℚ)/(d:ℚ)) (a.polynomial atom)
 | .square p=>FV.mul p p
abbrev Nonnegative.sound {α:Type*} (v:ℕ → ℝ) (atom:α → Zhr)
   (hatom : ∀ a,0 ≤ eval v (atom a)) (e:Nonnegative α) :
   0 ≤ eval v (e.polynomial atom):=by
 induction e with
 | leaf a=>exact hatom a
 | mul a b ha hb=>
   rw [Nonnegative.polynomial,eval_mul]
   exact mul_nonneg ha hb
 | scale n d a ha=>
   rw [Nonnegative.polynomial,eval_scale]
   exact mul_nonneg (by positivity) ha
 | square p=>
   rw [Nonnegative.polynomial,eval_mul]
   exact mul_self_nonneg _
end F7
namespace Fc
open FV FQ FP Fa FU
def sumCode (ps:List Zhr):Zhr:=Zj ps
@[simp] lemma Z3o (v:ℕ → ℝ) (ps:List Zhr) :
   eval v (sumCode ps)=(ps.map (eval v)).sum:=Z2x v ps
def leadingCode:Zhr:=sumCode [
 scale (1/2) (subCode (square xCode) (constCode 1)),square (varCode 2),
 scale (-1/4) (varCode 0),scale (-1/4) (mul xCode (varCode 3)),
 scale (-1/4) (mul (varCode 2) (varCode 4)),scale (4627/5760) (varCode 0),
 scale (559/1920) (varCode 5),scale (-35/1152) (varCode 6),scale (1/960) (varCode 7)]
abbrev Z39 {n:ℕ} (c:Data n):eval c.raw leadingCode=c.Z5m:=by
 simp only [leadingCode,Z3o,List.map_cons,List.map_nil,List.sum_cons,
   List.sum_nil,eval_scale,Z3n,eval_square,eval_mul,eval_x,eval_const,
   eval_var,c.raw_K,c.raw_Y]
 unfold Data.Z5m
 norm_num
 ring
def refinedCode:Zhr:=subCode leadingCode (sumCode [scale (127/5760) (varCode 0),
 scale (1/4) (square (varCode 2)),scale (49/1920) (varCode 5),
 scale (1/1152) (varCode 6),scale (1/960) (varCode 7)])
def lambda:Fin 7 → ℚ:= ![-1/2,-1/4,0,1/8,1/4,1/2,1]
def oddCubeCode (j:Fin 7):Zhr:=sumCode [varCode 0,square xCode,constCode (-1),
 scale (-2*lambda j) (mul xCode (varCode 3)),scale (2*lambda j) (varCode 5),
 scale ((lambda j)^2) (subCode (square (varCode 3)) (varCode 6))]
abbrev Z6n {n:ℕ} (c:Data n) (j:Fin 7) :
   0 ≤ eval c.raw (oddCubeCode j):=by
 have hlo:(-1/2:ℝ) ≤ (lambda j:ℝ):=by fin_cases j <;> norm_num [lambda]
 have hhi:(lambda j:ℝ) ≤ 1:=by fin_cases j <;> norm_num [lambda]
 have h:=c.Z6p hlo hhi
 convert h using 1
 simp only [oddCubeCode,Z3o,List.map_cons,List.map_nil,List.sum_cons,
   List.sum_nil,eval_scale,Z3n,eval_square,eval_mul,eval_x,eval_const,
   eval_var,c.raw_K,c.raw_Y,Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,
   Rat.cast_one,add_zero]
 ring
def signPart:Fin 3 → Zhr
 | ⟨0,_⟩ =>sumCode [xCode,scale (1/2) (varCode 3)]
 | ⟨1,_⟩ =>sumCode [xCode,scale (1/2) (varCode 3),scale (3/8) (varCode 11)]
 | ⟨2,_⟩ =>sumCode [xCode,scale (1/2) (varCode 3),scale (3/8) (varCode 11),
     scale (5/16) (varCode 12)]
def Zaq:Fin 3 → Zhr
 | ⟨0,_⟩ =>subCode (varCode 0) (varCode 5)
 | ⟨1,_⟩ =>subCode (subCode (varCode 0) (varCode 5)) (varCode 6)
 | ⟨2,_⟩ =>subCode (subCode (subCode (varCode 0) (varCode 5)) (varCode 6)) (varCode 7)
def oddSignCode (j:Fin 3):Zhr:=sumCode [square (signPart j),Zaq j,constCode (-1)]
abbrev Z6o {n:ℕ} (c:Data n) (j:Fin 3) :
   0 ≤ eval c.raw (oddSignCode j):=by
 have h1:=c.Z6s
 have h2:=c.Z6u
 have h3:=c.Z6t
 fin_cases j <;>
   norm_num [oddSignCode,signPart,Zaq,Z3o,Z3n,
     eval_square,eval_x,eval_var,eval_const,eval_scale,c.raw_K] <;> nlinarith
def thirdCode:Zhr:=sumCode [
 square (subCode xCode (scale 4 (varCode 3))),
 square (subCode (scale 3 (varCode 2)) (scale 4 (varCode 4))),
 scale (-1) (square xCode),scale (-1) (square (varCode 2)),scale 9 (varCode 0)]
def fifthCode:Zhr:=sumCode [
 square (sumCode [xCode,scale (-12) (varCode 3),scale 16 (varCode 11)]),
 square (sumCode [scale 5 (varCode 2),scale (-20) (varCode 4),scale 16 (varCode 13)]),
 scale (-1) (square xCode),scale (-1) (square (varCode 2)),scale 57 (varCode 0)]
abbrev Zbd {n:ℕ} (c:Data n):0 ≤ eval c.raw thirdCode:=by
 have hU:=c.raw_bound 3 (by norm_num) (by norm_num)
 have h:=FH.Zbe (Z:=c.raw 4) c.abs_X hU c.Y_square_le
 norm_num [thirdCode,Z3o,Z3n,eval_square,eval_x,eval_var,
   eval_const,eval_scale,c.raw_K,c.raw_Y]
 linarith
abbrev Z46 {n:ℕ} (c:Data n):0 ≤ eval c.raw fifthCode:=by
 have hU:=c.raw_bound 3 (by norm_num) (by norm_num)
 have hU2:=c.raw_bound 11 (by norm_num) (by norm_num)
 have h:=FH.Z47 (Z:=c.raw 4) (Z₅:=c.raw 13) c.abs_X hU hU2 c.Y_square_le
 norm_num [fifthCode,Z3o,Z3n,eval_square,eval_x,eval_var,
   eval_const,eval_scale,c.raw_K,c.raw_Y]
 nlinarith
def Zf:Fin 4 → Fin 13:= ![6,10,11,12]
def massCode (j:Fin 4):Zhr:=integral (Zb0 (Zf j))
def secondCode (j:Fin 4):Zhr:=integral
 (pointMul (Zb0 (Zf j)) (Zb0 (Zf j)))
def Zbb (j:Fin 4):Zhr:=integral
 (pointMul (pointMul (Zb0 (Zf j)) (Zb0 (Zf j)))
   (Zb0 (Zf j)))
def Zd (j:Fin 4):Zhr:=subCode (square (massCode j)) (secondCode j)
def newtonCode (j:Fin 4):Zhr:=sumCode [mul (square (massCode j)) (massCode j),
 scale (-3) (mul (massCode j) (secondCode j)),scale 2 (Zbb j)]
abbrev Zg (j:Fin 4) :
   (∀ a ∈ Zb0 (Zf j),a.2.degree ≤ 8) ∧
   (∀ a ∈ pointMul (Zb0 (Zf j)) (Zb0 (Zf j)),
     a.2.degree ≤ 8) ∧
   (∀ a ∈ pointMul (pointMul (Zb0 (Zf j))
     (Zb0 (Zf j))) (Zb0 (Zf j)),a.2.degree ≤ 8):=by
 fin_cases j <;> decide
abbrev eval_mass {n:ℕ} (c:Data n) (j:Fin 4) :
   eval c.raw (massCode j)=∑ i,pointValue c i (Zb0 (Zf j)):=
 eval_integral c _ (Zg j).1
abbrev eval_second {n:ℕ} (c:Data n) (j:Fin 4) :
   eval c.raw (secondCode j)=∑ i,(pointValue c i (Zb0 (Zf j)))^2:=by
 rw [secondCode,eval_integral c _ (Zg j).2.1]
 simp only [Z7f,pow_two]
abbrev Z3p {n:ℕ} (c:Data n) (j:Fin 4) :
   eval c.raw (Zbb j)=∑ i,(pointValue c i (Zb0 (Zf j)))^3:=by
 rw [Zbb,eval_integral c _ (Zg j).2.2]
 simp only [Z7f,pow_succ,pow_zero,one_mul]
abbrev Z60 {n:ℕ} (c:Data n) (j:Fin 4):0 ≤ eval c.raw (massCode j):=by
 rw [eval_mass]
 exact Finset.sum_nonneg (fun i _=>Zb1 c _ i)
abbrev Ze {n:ℕ} (c:Data n) (j:Fin 4) :
   0 ≤ eval c.raw (Zd j):=by
 rw [Zd,Z3n,eval_square,eval_mass,eval_second]
 exact sub_nonneg.mpr (F1.Z6j _
   (fun i=>Zb1 c _ i))
abbrev Z6h {n:ℕ} (c:Data n) (j:Fin 4) :
   0 ≤ eval c.raw (newtonCode j):=by
 have h:=F1.Zbc n
   (fun i=>pointValue c i (Zb0 (Zf j)))
   (fun i=>Zb1 c _ i)
 norm_num [newtonCode,Z3o,eval_mul,eval_square,eval_scale,eval_mass,
   eval_second,Z3p]
 nlinarith
inductive Atom where
 | linear (j:Fin 20)
 | rawBound (j:Fin 28) (negative:Bool)
 | boundedProduct (j:Fin 28) (imaginary negative:Bool)
 | oddCube (j:Fin 7)
 | oddSign (j:Fin 3)
 | first | l1 | knownLeading | refinedLeading | minorImag | third | fifth
 | mass (j:Fin 4)
 | atomicSquare (j:Fin 4)
 | newton (j:Fin 4)
 | nonpositiveEnergy | zero
deriving DecidableEq,Repr
def Atom.polynomial (κ:ℚ) (energy:Zhr):Atom → Zhr
 | .linear j=>linearCode κ j
 | .rawBound j s=>Z8p j s
 | .boundedProduct j b s=>Zo j b s
 | .oddCube j=>oddCubeCode j
 | .oddSign j=>oddSignCode j
 | .first=>firstCode
 | .l1=>l1Code
 | .knownLeading=>subCode leadingCode (scale (1/64) (varCode 0))
 | .refinedLeading=>refinedCode
 | .minorImag=>subCode (varCode 0) (square (varCode 2))
 | .third=>thirdCode
 | .fifth=>fifthCode
 | .mass j=>massCode j
 | .atomicSquare j=>Zd j
 | .newton j=>newtonCode j
 | .nonpositiveEnergy=>scale (-1) energy
 | .zero=> []
abbrev Atom.sound {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (hκ:c.K ≤ (κ:ℝ)) (hE:eval c.raw energy ≤ 0) (a:Atom) :
   0 ≤ eval c.raw (a.polynomial κ energy):=by
 cases a with
 | linear j=>exact Z5r c κ hκ j
 | rawBound j s=>exact Z8r c j s
 | boundedProduct j b s=>exact Zt c j b s
 | oddCube j=>exact Z6n c j
 | oddSign j=>exact Z6o c j
 | first=>exact Z49 c
 | l1=>exact Z5k c
 | knownLeading=>
   have h:=c.Z5n
   rw [Atom.polynomial,Z3n,Z39,eval_scale,eval_var,c.raw_K]
   norm_num
   linarith
 | refinedLeading=>
   have h:=c.Z5o
   norm_num [Atom.polynomial,refinedCode,Z3n,Z39,Z3o,
     eval_scale,eval_square,eval_var,c.raw_K,c.raw_Y]
   linarith
 | minorImag=>
   simpa only [Atom.polynomial,Z3n,eval_var,eval_square,c.raw_K,c.raw_Y]
     using sub_nonneg.mpr c.Y_square_le
 | third=>exact Zbd c
 | fifth=>exact Z46 c
 | mass j=>exact Z60 c j
 | atomicSquare j=>exact Ze c j
 | newton j=>exact Z6h c j
 | nonpositiveEnergy=>simpa only [Atom.polynomial,eval_scale,Rat.cast_neg,
     Rat.cast_one,neg_one_mul] using neg_nonneg.mpr hE
 | zero=>simp only [Atom.polynomial,eval_nil,le_refl]
abbrev Z43 {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (hκ:c.K ≤ (κ:ℝ)) (hE:eval c.raw energy ≤ 0)
   (e:F7.Nonnegative Atom) :
   0 ≤ eval c.raw (e.polynomial (Atom.polynomial κ energy)):=
 e.sound c.raw _ (Atom.sound c κ energy hκ hE)
end Fc
namespace FY
open FV
def oddVariable:ℕ → Bool
 | 2 | 4 | 8 | 9 | 10 | 13 | 14 | 15 | 17 | 19 | 21 | 23 | 25 | 27=>true
 | _=>false
def reflected (v:ℕ → ℝ) (i:ℕ):ℝ:=
 if oddVariable i then -v i else v i
def Zap:List ℕ → ℚ
 | []=>1
 | i::m=>(if oddVariable i then -1 else 1)*Zap m
def oddMask (i:ℕ):Bool:=(178972436 >>> i)%2==1
def parity:List ℕ→Bool
 | []=>true
 | i::m=>if oddMask i then !(parity m) else parity m
abbrev sameMask (i:ℕ):oddMask i=oddVariable i:=by
 by_cases h:i<30
 · exact (show ∀ j:Fin 30,oddMask j.val=oddVariable j.val by decide +kernel) ⟨i,h⟩
 obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega:30 ≤ i)
 rw [hj]
 unfold oddMask
 rw [Nat.shiftRight_add]
 change ((0 >>> j)%2==1) = _
 rw [Nat.add_comm 30 j]
 simp only [Nat.zero_shiftRight,Nat.zero_mod,oddVariable]
 rfl
abbrev parityOk (m:List ℕ):parity m=true ↔ Zap m=1:=by
 have h:Zap m=if parity m then 1 else -1:=by
   induction m with
   | nil=>rfl
   | cons i m ih=>cases ho:oddVariable i <;> cases hp:parity m <;> simp [parity,sameMask,Zap,ho,hp,ih]
 rw [h]
 cases hp:parity m <;> norm_num
def evenCode (p:Zhr):Zhr:=p.filter (fun a=>parity a.1)
abbrev Z91 (v:ℕ → ℝ) (m:List ℕ) :
   ((m.map (reflected v)).prod)=(Zap m:ℝ)*(m.map v).prod:=by
 induction m with
 | nil=>simp [Zap]
 | cons i m ih=>
   simp only [List.map_cons,List.prod_cons,Zap,Rat.cast_mul]
   rw [ih]
   cases hi:oddVariable i <;> simp only [reflected,hi,Bool.false_eq_true,
     if_false,if_true,Rat.cast_one,Rat.cast_neg,one_mul,neg_mul] <;> ring
abbrev eval_even (v:ℕ → ℝ) (p:Zhr) :
   eval v (evenCode p)=(eval v p+eval (reflected v) p)/2:=by
 induction p with
 | nil=>simp [evenCode]
 | cons a p ih=>
   have hsign : Zap a.1 = 1 ∨ Zap a.1 = -1 := by
     generalize a.1 = m
     induction m with
     | nil=>exact Or.inl rfl
     | cons j m ih=>
       rcases ih with h|h <;> cases ho:oddVariable j <;> simp [Zap,ho,h]
   unfold evenCode at ih ⊢
   rw [List.filter_cons,eval_cons,eval_cons,Z91]
   simp only [parityOk]
   rcases hsign with h|h <;> norm_num [h,eval_cons,ih] <;> ring
end FY
namespace FQ
variable {n:ℕ}
def Data.reflection (c:Data n):Data n:= {
 x:=c.x
 y:=fun i=> -c.y i
 sigma:=c.sigma
 circle:=fun i=>by simpa only [neg_sq] using c.circle i
 signs:=c.signs
 alignment:=c.alignment
 population:=c.population
 centered:=by simp only [mul_neg,Finset.sum_neg_distrib,c.centered,neg_zero]
 odd:=c.odd
 first:=by simpa only [Finset.sum_neg_distrib,neg_sq] using c.first
 minor:=by simpa only [neg_sq] using c.minor }
abbrev Z92 (c:Data n):c.reflection.K=c.K:=by simp only [K,Data.reflection,neg_sq]
abbrev moment_reflection (c:Data n) (a b d:ℕ) :
   c.reflection.moment a b d=(-1:ℝ)^b*c.moment a b d:=by
 change (∑ i,(c.x i)^a*(-c.y i)^b*(c.u i)^d)=
   (-1:ℝ)^b*(∑ i,(c.x i)^a*(c.y i)^b*(c.u i)^d)
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw [show (-c.y i)^b=(-1:ℝ)^b*(c.y i)^b from neg_pow _ _]
 ring
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z8s (c:Data n) (i:ℕ) :
   c.reflection.raw i=FY.reflected c.raw i:=by
 by_cases hi:i<30
 · interval_cases i <;>
     norm_num [raw,moment_reflection,FY.reflected,
       FY.oddVariable]
 · obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega:30 ≤ i)
   have hieq:i=j+30:=by omega
   rw [hieq]
   rfl
abbrev Z35 (c:Data n) (p:FV.Zhr) :
   FV.eval c.raw (FY.evenCode p)=
     (FV.eval c.raw p+FV.eval c.reflection.raw p)/2:=by
 rw [FY.eval_even]
 have he:FY.reflected c.raw=c.reflection.raw:=
   funext (fun i=>(Z8s c i).symm)
 rw [he]
end FQ
namespace FL
def Positive {κ:Type*} [Fintype κ] (M:κ → κ → ℝ):Prop:=
 ∀ a:κ → ℝ,0 ≤ ∑ i,∑ j,a i*a j*M i j
abbrev Z7r {κ:Type*} [Fintype κ] {M N:κ → κ → ℝ}
   (hM:Positive M) (h : ∀ i j,M i j=N i j):Positive N:=by
 intro a
 simpa only [h] using hM a
abbrev Z7v {ι κ:Type*} [Fintype ι] [Fintype κ]
   (w:ι → ℝ) (f:κ → ι → ℝ) (hw : ∀ i,0 ≤ w i) :
   Positive (fun a b=> ∑ i,w i*f a i*f b i):=by
 intro a
 rw [FU.Z8x]
 exact Finset.sum_nonneg (fun i _=>mul_nonneg (hw i) (sq_nonneg _))
abbrev Z5q {ι κ:Type*} [Fintype ι] [Fintype κ]
   (w:ι → ℝ) (f:κ → ι → ℝ) (a:κ → ℝ) :
   (∑ j,a j*(∑ i,w i*f j i))=∑ i,w i*(∑ j,a j*f j i):=by
 simp_rw [Finset.mul_sum]
 rw [Finset.sum_comm]
 exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
abbrev Z7s {n:ℕ} {κ:Type*} [Fintype κ]
   (w:Fin n → ℝ) (f:κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
   Positive (fun a b=>(∑ i,w i)*(∑ i,w i*f a i*f b i)-
     (∑ i,w i*f a i)*(∑ i,w i*f b i)):=by
 intro a
 simp_rw [mul_sub,Finset.sum_sub_distrib]
 have hfirst:(∑ i,∑ j,a i*a j*((∑ k,w k)*(∑ k,w k*f i k*f j k)))=
     (∑ k,w k)*(∑ i,∑ j,a i*a j*(∑ k,w k*f i k*f j k)):=by
   calc
     _ = ∑ i,∑ j,(∑ k,w k)*(a i*a j*(∑ k,w k*f i k*f j k)):=
       Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
     _ = _:=by simp_rw [←Finset.mul_sum]
 have hsecond:(∑ i,∑ j,a i*a j*((∑ k,w k*f i k)*(∑ k,w k*f j k)))=
     (∑ i,a i*(∑ k,w k*f i k))^2:=by
   rw [pow_two,Finset.sum_mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by ring))
 rw [hfirst,hsecond,FU.Z8x,Z5q]
 have h:=Fd.Zd1 w (fun k=> ∑ i,a i*f i k) hw
 linarith
abbrev Z3z {n:ℕ} (A:Fin n → Fin n → ℝ) :
   (∑ i,∑ j,if j=i then 0 else A i j)=(∑ i,∑ j,A i j)-∑ i,A i i:=by
 have he (i:Fin n):(∑ j,if j=i then 0 else A i j)=(∑ j,A i j)-A i i:=by
   have hpoint (j:Fin n):A i j=(if j=i then 0 else A i j)+(if j=i then A i j else 0):=by
     by_cases h:j=i <;> simp [h]
   have hs:=Finset.sum_congr rfl (fun j (_:j ∈ Finset.univ)=>hpoint j)
   rw [Finset.sum_add_distrib] at hs
   have hd:(∑ j,if j=i then A i j else 0)=A i i:=by simp
   rw [hd] at hs
   linarith
 simp_rw [he]
 rw [Finset.sum_sub_distrib]
abbrev Z7o {n:ℕ} {κ:Type*} [Fintype κ]
   (w:Fin n → ℝ) (f g:κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
   Positive (fun a b=>
     (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)-
     ∑ i,(w i)^2*f a i*g a i*f b i*g b i):=by
 have h:=Z7v
   (fun ij:Fin n × Fin n=>if ij.2=ij.1 then 0 else w ij.1*w ij.2)
   (fun a ij=>f a ij.1*g a ij.2)
   (fun ij=>by split_ifs <;> first | exact le_rfl | exact mul_nonneg (hw _) (hw _))
 apply Z7r h
 intro a b
 simp only [Fintype.sum_prod_type]
 have he:(∑ i,∑ j,
     (if j=i then 0 else w i*w j)*(f a i*g a j)*(f b i*g b j))=
     ∑ i,∑ j,if j=i then 0 else (w i*f a i*f b i)*(w j*g a j*g b j):=by
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   by_cases hji:j=i <;> simp only [hji,if_true,if_false,zero_mul] <;> ring
 rw [he,Z3z,←Finset.sum_mul_sum]
 congr 1
 exact Finset.sum_congr rfl (fun i _=>by ring)
end FL
namespace FL
abbrev Z1m {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,if j=i then A i j k else 0)=∑ i,∑ k,A i i k:=by
 apply Finset.sum_congr rfl
 intro i hi
 have he (j:Fin n):(∑ k,if j=i then A i j k else 0)=
     if j=i then (∑ k,A i j k) else 0:=by
   by_cases h:j=i <;> simp [h]
 simp_rw [he]
 simp
abbrev Z1l {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,if k=i then A i j k else 0)=∑ i,∑ j,A i j i:=by simp
abbrev Z1n {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,if k=j then A i j k else 0)=∑ i,∑ j,A i j j:=by simp
abbrev Z1k {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,if j=i ∧ k=i then A i j k else 0)=∑ i,A i i i:=by
 apply Finset.sum_congr rfl
 intro i hi
 have he (j:Fin n):(∑ k,if j=i ∧ k=i then A i j k else 0)=
     if j=i then A i j i else 0:=by
   by_cases h:j=i <;> simp [h]
 simp_rw [he]
 simp
abbrev Zbs {n:ℕ} (A:Fin n → Fin n → Fin n → ℝ) :
   (∑ i,∑ j,∑ k,A i j k)-
     (∑ i,∑ k,A i i k)-(∑ i,∑ j,A i j i)-
     (∑ i,∑ j,A i j j)+2*(∑ i,A i i i)=
     ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0:=by
 classical
 have hp (i j k:Fin n) :
     A i j k-(if j=i then A i j k else 0)-(if k=i then A i j k else 0)-
       (if k=j then A i j k else 0)+2*(if j=i ∧ k=i then A i j k else 0)=
       if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0:=by
   by_cases h1:j=i
   · subst j
     by_cases h2:k=i
     · subst k; simp <;> ring
     · simp [h2,Ne.symm h2] <;> ring
   · by_cases h2:k=i
     · subst k; simp [h1,Ne.symm h1] <;> ring
     · by_cases h3:k=j
       · subst k; simp [h1,Ne.symm h1] <;> ring
       · simp [h1,h2,h3,Ne.symm h1,Ne.symm h2,Ne.symm h3]
 have hs:(∑ i,∑ j,∑ k,
     (A i j k-(if j=i then A i j k else 0)-(if k=i then A i j k else 0)-
       (if k=j then A i j k else 0)+2*(if j=i ∧ k=i then A i j k else 0)))=
       ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0:=by
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl
     (fun j _=>Finset.sum_congr rfl (fun k _=>hp i j k)))
 simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum] at hs
 rw [Z1m,Z1l,Z1n,Z1k] at hs
 exact hs
abbrev Z8a {n:ℕ} (f g h:Fin n → ℝ) :
   (∑ i,∑ j,∑ k,f i*g j*h k)=(∑ i,f i)*(∑ j,g j)*(∑ k,h k):=by
 calc
   _ = ∑ i,∑ j,(f i*g j)*(∑ k,h k):=by simp_rw [Finset.mul_sum]
   _ = (∑ i,∑ j,f i*g j)*(∑ k,h k):=by simp_rw [Finset.sum_mul]
   _ = _:=by rw [←Finset.sum_mul_sum]
abbrev Z7p {n:ℕ} {κ:Type*} [Fintype κ]
   (w:Fin n → ℝ) (f g h:κ → Fin n → ℝ) (hw : ∀ i,0 ≤ w i) :
   Positive (fun a b=>
     (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)*(∑ i,w i*h a i*h b i)-
     (∑ i,(w i)^2*f a i*f b i*g a i*g b i)*(∑ i,w i*h a i*h b i)-
     (∑ i,(w i)^2*f a i*f b i*h a i*h b i)*(∑ i,w i*g a i*g b i)-
     (∑ i,(w i)^2*g a i*g b i*h a i*h b i)*(∑ i,w i*f a i*f b i)+
     2*(∑ i,(w i)^3*f a i*f b i*g a i*g b i*h a i*h b i)):=by
 classical
 have hpsd:=Z7v
   (fun ijk:Fin n × Fin n × Fin n=>
     if ijk.1 ≠ ijk.2.1 ∧ ijk.1 ≠ ijk.2.2 ∧ ijk.2.1 ≠ ijk.2.2
     then w ijk.1*w ijk.2.1*w ijk.2.2 else 0)
   (fun a ijk=>f a ijk.1*g a ijk.2.1*h a ijk.2.2)
   (fun ijk=>by
     split_ifs
     · exact mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)
     · exact le_rfl)
 apply Z7r hpsd
 intro a b
 simp only [Fintype.sum_prod_type]
 let A:Fin n → Fin n → Fin n → ℝ:=fun i j k=>
   w i*w j*w k*(f a i*g a j*h a k)*(f b i*g b j*h b k)
 have he:(∑ i,∑ j,∑ k,
     (if i ≠ j ∧ i ≠ k ∧ j ≠ k then w i*w j*w k else 0)*
       (f a i*g a j*h a k)*(f b i*g b j*h b k))=
     ∑ i,∑ j,∑ k,if i ≠ j ∧ i ≠ k ∧ j ≠ k then A i j k else 0:=by
   apply Finset.sum_congr rfl
   intro i hi
   apply Finset.sum_congr rfl
   intro j hj
   apply Finset.sum_congr rfl
   intro k hk
   split_ifs <;> simp only [A,zero_mul]
 rw [he,←Zbs]
 have hall:(∑ i,∑ j,∑ k,A i j k)=
     (∑ i,w i*f a i*f b i)*(∑ i,w i*g a i*g b i)*(∑ i,w i*h a i*h b i):=by
   rw [←Z8a]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl
     (fun j _=>Finset.sum_congr rfl (fun k _=>by dsimp [A];ring)))
 have h12:(∑ i,∑ k,A i i k)=
     (∑ i,(w i)^2*f a i*f b i*g a i*g b i)*(∑ i,w i*h a i*h b i):=by
   rw [Finset.sum_mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun k _=>by dsimp [A];ring))
 have h13:(∑ i,∑ j,A i j i)=
     (∑ i,(w i)^2*f a i*f b i*h a i*h b i)*(∑ i,w i*g a i*g b i):=by
   rw [Finset.sum_mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by dsimp [A];ring))
 have h23:(∑ i,∑ j,A i j j)=
     (∑ i,w i*f a i*f b i)*(∑ i,(w i)^2*g a i*g b i*h a i*h b i):=by
   rw [Finset.sum_mul_sum]
   exact Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>by dsimp [A];ring))
 have h123:(∑ i,A i i i)=∑ i,(w i)^3*f a i*f b i*g a i*g b i*h a i*h b i:=
   Finset.sum_congr rfl (fun i _=>by dsimp [A];ring)
 rw [hall,h12,h13,h23,h123]
 ring
end FL
namespace FM
open FV FU FQ
inductive Weight where
 | standard (j:Fin 13)
 | mul (a b:Weight)
 | scale (numerator denominator:ℕ) (a:Weight)
deriving DecidableEq,Repr
def Weight.polynomial:Weight → Zhu
 | .standard j=>Zb0 j
 | .mul a b=>pointMul a.polynomial b.polynomial
 | .scale a b w=>pointScale ((a:ℚ)/(b:ℚ)) w.polynomial
abbrev Weight.sound {n:ℕ} (c:Data n) (w:Weight) (i:Fin n) :
   0 ≤ pointValue c i w.polynomial:=by
 induction w with
 | standard j=>exact Zb1 c j i
 | mul a b ha hb=>
   rw [Weight.polynomial,Z7f]
   exact mul_nonneg ha hb
 | scale a b w hw=>
   rw [Weight.polynomial,Z7g]
   exact mul_nonneg (by positivity) hw
abbrev Degrees (w:Zhu):Prop:= ∀ a ∈ w,a.2.degree ≤ 8
def shortWord:ℕ→ℕ
 | 0=>0x203e7fa20677e99fe1000000000000000001feb81a9fa900000000001fed81b1fa47f8a0200000000000000000020287f1e026000000000000007fbe06e7e960230000000000000080fa0277f19fe100000000000000000202b7f2a02900000000000000000202d7f3202400000000000000000000080a9fc90000000000000080b1fc47f8a0200000000000000000000007fa202700000000000000000202f7f3a0250000000000000000000007f9e02600000000000000000202e7f1602300000000000000000203e7f99fe10000000000000000000007fae02a0000000000000000000007fb602c0000000000000000000007faa0290000000000000000000007fb20240000000000000000000000001fe9000000000000000001fe47f8a02000000000000000000000000020280000000000000000000007fbe02e00000000000000000000000020270000000000000000000007fba02500000000000000000000000020260000000000000000000007f9602300000000000000000000080f9fe1000000000000000000000000202b000000000000000000000000202d000000000000000000000000202a000000000000000000000000202c0000000000000000000000002029000000000000000000000000202400000000000000000000000000000000000000000000000007f8a020000000000000007fa1fe77f9a021000000000000000000000000202f000000000000000001fe77f9a021000000000000000000000000202e0000000000000000000007f9a021000000000000000000000000202500000000000000000000000020210000000000000000000000002023000000000000000000000000203e
 | 1=>0x7ff607b7ee6037000000000000007fda0747eca030000000000000007fd60737ec602200000000000000000203d7f6e03900000000000000000203c7f6a03800000000000000000203b7f660370000000000000000020367f520320000000000000000020357f4e0310000000000000000020347f4a0300000000000000000020337f460220000000000000000000007ff603b0000000000000000000007ff203a0000000000000000000007fee0390000000000000000000007fea0380000000000000000000007fe60370000000000000000000007fda0340000000000000000000007fd60330000000000000000000007fd20320000000000000000000007fce0310000000000000000000007fca0300000000000000000000007fc6022000000000000000000000000203d000000000000000000000000203c000000000000000000000000203b000000000000000000000000203a00000000000000000000000020390000000000000000000000002038000000000000000000000000203700000000000000000000000020360000000000000000000000002035000000000000000000000000203400000000000000000000000020330000000000000000000000002032000000000000000000000000203100000000000000000000000020300000000000000000000000002022
 | 2=>0x205d7d6e0d97f5e0287f1e02600020567d520d27f4202b7f2a02900020557d4e0d180b5fcc8091fc200000000001fdd826dfd97fa202700000007f7209a7f6202f7f3a02500000000001fdb8265fd77f9e02600000000001fd68251fd27fae02a00000000001fd5824dfd17fb602c00000000001fd48249fd07faa02900000000001fd38245fec8091fc200000000000000000205d7f6e028000000000000008171fda7fbe02e00000000000000000205b7f66027000000000000008169fd87fba0250000000000000000020597f5e0260000000000000000020567f5202b0000000000000000020557f4e02d0000000000000000020547f4a02a0000000000000000020537f4602c0000000000000000020527f420290000000000000000020518091fc200000000001fdd7fa1fe77f9a0210000000000000000000007f7202f000000000000007f6dfe77f9a0210000000000000000000007f6a02e000000000000000001fd97f9a0210000000000000000000007f620250000000000000000000007f5e021
 | 3=>0x1fbd856deb9825dfc8821dfc60001fb68551eb28241fcb8229fc90001fb5854deb17f3608c7f120820000000000207d7cee0998121fc7000000081f1f3a8261fcf8239fc50000000000207b7ce6097811dfc6000000000020767cd2092812dfca000000000020757cce0918135fcc000000000020747cca0908129fc9000000000020737cc604c7f12082000000000000000001fbd826dfc8000000000000007ef209a813dfce000000000000000001fbb8265fc7000000000000007eea0988139fc5000000000000000001fb9825dfc6000000000000000001fb68251fcb000000000000000001fb5824dfcd000000000000000001fb48249fca000000000000000001fb38245fcc000000000000000001fb28241fc9000000000000000001fb17f12082
 | 4=>0x209d786e2997c5e0687c9e086000209678522927c4206b7caa0890002095784e29181b5f2c8211f0200000000001f9d866df197ea208700000007e7219a7c6206f7cba08500000000001f9b8665f177e9e08600000000001f968651f127eae08a00000000001f95864df117eb608c00000000001f948649f107eaa08900000000001f938645fac8211f0200000008275f1b81a1fe77f9a021000000000000008271f1a7ebe08e0000000000209b7c660677f9a021000000000000008269f187eba085000000000000008265f17819a021
 | 5=>0x1f7d8cedb99885df88861df060001f768cd1b928841f8b8629f090001f758ccdb917e3618c7c12202000000000020bd766e2198221f07000000082f1d9a8861f8f8639f05000000000020bb7666217821df06000000000020b67652212822df0a000000000020b5764e2118235f0c000000000020b4764a2108229f09000000000020b3764608c7c12202
 | 6=>0x20dd6d6e819705e0a8761e20600020d66d5281270420ab762a20900020d56d4e81182b5d8c8811c020001f5d906dc197da21e77f9a02100000007d7241a70620af763a20500000007d6e419705df67879a021
 | 7=>0x1f3d9c6d219a05df48901dc060001f369c51212a041f4b9029c090001f359c4d2117d3640c7012802
 | 8=>0x847561be06501783a19e79f9a021
 | _=>0
def shortRow:ℕ→ℕ→Zhr
 | 0,_=>[]
 | n+1,w=>
   if w=0 then [] else
    let i:=w%32
    let c:=((w/32%512:ℕ):ℤ)-256
    (if i=0 then [] else [i-1],(c:ℚ))::shortRow n (w/16384)
def shortMom (a b d:ℕ):Zhr:=
 let k:=a*(9-d)-a*(a-1)/2+b
 shortRow 8 ((shortWord d >>> (112*k))%2^112)
def shortCheck (d:ℕ):Prop:=∀ a b:Fin 9,a.val+b.val+d≤8→
 shortMom a.val b.val d=(FP.reduceCode a.val b.val d).filter (fun t=>t.2!=0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short0:shortCheck 0:=by unfold shortCheck;decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short1:shortCheck 1:=by unfold shortCheck;decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short2:shortCheck 2:=by unfold shortCheck;decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short3:shortCheck 3:=by unfold shortCheck;decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short4:shortCheck 4:=by unfold shortCheck;decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short5:shortCheck 5:=by unfold shortCheck;decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short6:shortCheck 6:=by unfold shortCheck;decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short7:shortCheck 7:=by unfold shortCheck;decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
abbrev short8:shortCheck 8:=by unfold shortCheck;decide +kernel
abbrev shortAll (d:Fin 9):shortCheck d.val:=by
 fin_cases d
 · exact short0
 · exact short1
 · exact short2
 · exact short3
 · exact short4
 · exact short5
 · exact short6
 · exact short7
 · exact short8
abbrev shortVal (v:ℕ→ℝ) (a b d:ℕ) (h:a+b+d≤8):
 eval v (shortMom a b d)=eval v (FP.reduceCode a b d):=by
 rw [shortAll ⟨d,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ h]
 generalize FP.reduceCode a b d=p
 induction p with
 | nil=>rfl
 | cons x p ih=>by_cases hx:x.2=0 <;> simp [hx,ih]
def swiftScale (c:ℚ) (p:Zhr):Zhr:=if c==1 then p else scale c p
abbrev swiftEval (v:ℕ→ℝ) (c:ℚ) (p:Zhr):eval v (swiftScale c p)=c*eval v p:=by
 unfold swiftScale
 split
 · next h=>rw [beq_iff_eq.mp h];simp
 · exact eval_scale _ _ _
def quickIntegral (w:Zhu):Zhr:=(w.map fun t=>swiftScale t.1 (shortMom t.2.a t.2.b t.2.d)).flatten
abbrev quickVal (v:ℕ→ℝ) (w:Zhu) (h:Degrees w):eval v (quickIntegral w)=eval v (integral w):=by
 rw [quickIntegral,integral,FX.Zfu,Z2x]
 apply congrArg List.sum
 simp only [List.map_map,Function.comp_apply]
 apply List.map_congr_left
 intro a ha
 simp only [Function.comp_apply]
 rw [swiftEval,eval_scale,shortVal v _ _ _ (h _ ha)]
def Zal (w:Zhu) (e:Zht):Zhr:=quickIntegral (shift w e)
abbrev Z3m {n:ℕ} (c:Data n) (w:Zhu) (e:Zht)
   (h:Degrees (shift w e)) :
   eval c.raw (Zal w e)=∑ i,pointValue c i w*e.value c i:=
 (quickVal c.raw _ h).trans (Z38 c w e h)
def pointMatrix {r:ℕ} (w:Weight) (f:Fin r → Zht):Fin r → Fin r → Zhr:=
 fun i j=>Zal w.polynomial ((f i).add (f j))
abbrev Z7j {n r:ℕ} (c:Data n) (w:Weight) (f:Fin r → Zht)
   (h : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j)))) :
   FL.Positive (fun i j=>eval c.raw (pointMatrix w f i j)):=
 by
   apply FL.Z7r (Z4p c w.polynomial f (fun i=>w.sound c i) h)
   intro i j
   exact (quickVal c.raw _ (h i j)).symm
def Z1s {r:ℕ} (w:Weight) (f:Fin r → Zht):Fin r → Fin r → Zhr:=
 fun i j=>subCode (mul (quickIntegral w.polynomial) (pointMatrix w f i j))
   (mul (Zal w.polynomial (f i)) (Zal w.polynomial (f j)))
abbrev Z1t {n r:ℕ} (c:Data n) (w:Weight) (f:Fin r → Zht)
   (hm:Degrees w.polynomial)
   (hf : ∀ i,Degrees (shift w.polynomial (f i)))
   (hff : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j)))) :
   FL.Positive (fun i j=>eval c.raw (Z1s w f i j)):=by
 have hp:=FL.Z7s (fun i=>pointValue c i w.polynomial)
   (fun a i=>(f a).value c i) (fun i=>w.sound c i)
 apply FL.Z7r hp
 intro i j
 rw [Z1s,Z3n,eval_mul,eval_mul,
   quickVal c.raw _ hm,eval_integral c _ hm,Z3m c _ _ (hf i),Z3m c _ _ (hf j),
   pointMatrix,Z3m c _ _ (hff i j)]
 have he:(∑ k,pointValue c k w.polynomial*((f i).add (f j)).value c k)=
     ∑ k,pointValue c k w.polynomial*(f i).value c k*(f j).value c k:=by
   exact Finset.sum_congr rfl (fun k _=>by rw [Zht.value_add];ring)
 rw [he]
def pairMatrix {r:ℕ} (w:Weight) (f g:Fin r → Zht):Fin r → Fin r → Zhr:=
 fun i j=>subCode (mul (pointMatrix w f i j) (pointMatrix w g i j))
   (Zal (pointMul w.polynomial w.polynomial)
     (((f i).add (g i)).add ((f j).add (g j))))
abbrev Z6y {n r:ℕ} (c:Data n) (w:Weight) (f g:Fin r → Zht)
   (hf : ∀ i j,Degrees (shift w.polynomial ((f i).add (f j))))
   (hg : ∀ i j,Degrees (shift w.polynomial ((g i).add (g j))))
   (hdiag : ∀ i j,Degrees (shift (pointMul w.polynomial w.polynomial)
     (((f i).add (g i)).add ((f j).add (g j))))) :
   FL.Positive (fun i j=>eval c.raw (pairMatrix w f g i j)):=by
 have hp:=FL.Z7o (fun i=>pointValue c i w.polynomial)
   (fun a i=>(f a).value c i) (fun a i=>(g a).value c i) (fun i=>w.sound c i)
 apply FL.Z7r hp
 intro i j
 rw [pairMatrix,Z3n,eval_mul,pointMatrix,pointMatrix,
   Z3m c _ _ (hf i j),Z3m c _ _ (hg i j),
   Z3m c _ _ (hdiag i j)]
 simp only [Zht.value_add,Z7f]
 congr 1
 · congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk <;> ring
 · exact Finset.sum_congr rfl (fun k _=>by ring)
def Z57 (w:Weight) (f g h:Zht):Zhr:=
 Zal (w.polynomial)
   ((f.add g).add h)
def Z56 (w:Weight) (f g:Zht):Zhr:=
 Zal (w.polynomial) (f.add g)
def Z58 {r:ℕ} (w:Weight) (f g h:Fin r → Zht):Fin r → Fin r → Zhr:=
 fun i j=>Fc.sumCode [
   mul (mul (pointMatrix w f i j) (pointMatrix w g i j)) (pointMatrix w h i j),
   scale (-1) (mul (Z56 w ((f i).add (f j)) ((g i).add (g j)))
     (pointMatrix w h i j)),
   scale (-1) (mul (Z56 w ((f i).add (f j)) ((h i).add (h j)))
     (pointMatrix w g i j)),
   scale (-1) (mul (Z56 w ((g i).add (g j)) ((h i).add (h j)))
     (pointMatrix w f i j)),
   scale 2 (Z57 w ((f i).add (f j)) ((g i).add (g j)) ((h i).add (h j)))]
abbrev Z59 {n r:ℕ} (c:Data n) (w:Weight) (f g h:Fin r → Zht)
   (hidem : ∀ i,pointValue c i w.polynomial=0 ∨ pointValue c i w.polynomial=1)
   (hpoint : ∀ v ∈ [f,g,h],∀ i j,Degrees (shift w.polynomial ((v i).add (v j))))
   (hpair : ∀ v ∈ [f,g,h],∀ z ∈ [f,g,h],∀ i j,
     Degrees (shift (w.polynomial) (((v i).add (v j)).add ((z i).add (z j)))))
   (htriple : ∀ i j,Degrees (shift
     (w.polynomial)
     ((((f i).add (f j)).add ((g i).add (g j))).add ((h i).add (h j))))) :
   FL.Positive (fun i j=>eval c.raw (Z58 w f g h i j)):=by
 have hp:=FL.Z7p (fun i=>pointValue c i w.polynomial)
   (fun a i=>(f a).value c i) (fun a i=>(g a).value c i)
   (fun a i=>(h a).value c i) (fun i=>w.sound c i)
 have h2 (i:Fin n):(pointValue c i w.polynomial)^2=pointValue c i w.polynomial:=by
   rcases hidem i with hi | hi <;> norm_num [hi]
 have h3 (i:Fin n):(pointValue c i w.polynomial)^3=pointValue c i w.polynomial:=by
   rcases hidem i with hi | hi <;> norm_num [hi]
 simp_rw [h2,h3] at hp
 apply FL.Z7r hp
 intro i j
 have hf:=hpoint f (by simp) i j
 have hg:=hpoint g (by simp) i j
 have hh:=hpoint h (by simp) i j
 have hfg:=hpair f (by simp) g (by simp) i j
 have hfh:=hpair f (by simp) h (by simp) i j
 have hgh:=hpair g (by simp) h (by simp) i j
 have hone (v:Fin r → Zht)
     (hv:Degrees (shift w.polynomial ((v i).add (v j)))) :
     eval c.raw (pointMatrix w v i j)=
       ∑ k,pointValue c k w.polynomial*(v i).value c k*(v j).value c k:=by
   rw [pointMatrix,Z3m c _ _ hv]
   exact Finset.sum_congr rfl (fun k _=>by rw [Zht.value_add];ring)
 have htwo (v z:Fin r → Zht)
     (hvz:Degrees (shift (w.polynomial)
       (((v i).add (v j)).add ((z i).add (z j))))) :
     eval c.raw (Z56 w ((v i).add (v j)) ((z i).add (z j)))=
       ∑ k,pointValue c k w.polynomial*(v i).value c k*(v j).value c k*
         (z i).value c k*(z j).value c k:=by
   rw [Z56,Z3m c _ _ hvz]
   exact Finset.sum_congr rfl (fun k _=>by
     simp only [Zht.value_add,Z7f]
     ring)
 have hthree:eval c.raw (Z57 w ((f i).add (f j))
     ((g i).add (g j)) ((h i).add (h j)))=
       ∑ k,pointValue c k w.polynomial*(f i).value c k*(f j).value c k*
         (g i).value c k*(g j).value c k*(h i).value c k*(h j).value c k:=by
   rw [Z57,Z3m c _ _ (htriple i j)]
   exact Finset.sum_congr rfl (fun k _=>by
     simp only [Zht.value_add,Z7f]
     ring)
 simp only [Z58,Fc.Z3o,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,eval_mul,eval_scale,Rat.cast_neg,Rat.cast_one,
   Rat.cast_ofNat]
 rw [hone f hf,hone g hg,hone h hh,htwo f g hfg,htwo f h hfh,htwo g h hgh,hthree]
 ring
def Z5a:Fin 3 → Weight
 | ⟨0,_⟩ => .standard 0
 | ⟨1,_⟩ => .scale 1 2 (.standard 7)
 | ⟨2,_⟩ => .scale 1 2 (.standard 8)
abbrev Z5b {n:ℕ} (c:Data n) (j:Fin 3) (i:Fin n) :
   pointValue c i (Z5a j).polynomial=0 ∨
     pointValue c i (Z5a j).polynomial=1:=by
 rcases c.signs i with hs | hs <;> fin_cases j <;>
   norm_num [Z5a,Weight.polynomial,pointScale,Zb0,
     pointValue,Zht.value,u,hs] <;>
   first | (left;ring1) | (right;ring1)
end FM
namespace FN
open FV FQ
abbrev Z42 {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (hκ:c.K ≤ (κ:ℝ)) (hE:eval c.raw energy ≤ 0)
   (hER:eval c.reflection.raw energy ≤ 0)
   (e:F7.Nonnegative Fc.Atom) :
   0 ≤ eval c.raw (FY.evenCode
     (e.polynomial (Fc.Atom.polynomial κ energy))):=by
 rw [Z35]
 have h1:=Fc.Z43 c κ energy hκ hE e
 have hrκ:c.reflection.K ≤ (κ:ℝ):=by rw [Z92];exact hκ
 have h2:=Fc.Z43 c.reflection κ energy hrκ hER e
 positivity
end FN
namespace Fb
open FV FQ
structure Descriptor where
 numerator:ℕ
 denominator:ℕ
 expression:F7.Nonnegative Fc.Atom
deriving Repr
def Descriptor.polynomial (κ:ℚ) (energy:Zhr) (d:Descriptor):Zhr:=
 scale ((d.numerator:ℚ)/(d.denominator:ℚ))
   (FY.evenCode (d.expression.polynomial (Fc.Atom.polynomial κ energy)))
abbrev Descriptor.sound {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (hκ:c.K ≤ (κ:ℝ)) (hE:eval c.raw energy ≤ 0)
   (hER:eval c.reflection.raw energy ≤ 0) (d:Descriptor) :
   0 ≤ eval c.raw (d.polynomial κ energy):=by
 rw [Descriptor.polynomial,eval_scale]
 exact mul_nonneg (by positivity)
   (FN.Z42 c κ energy hκ hE hER d.expression)
end Fb
namespace FD
open FV FU FM FQ FP
abbrev NN:=F7.Nonnegative Fc.Atom
def nnCode (κ:ℚ) (e:NN):Zhr:=
 e.polynomial (Fc.Atom.polynomial κ [])
abbrev Z6i {n:ℕ} (c:Data n) (κ:ℚ)
   (hκ:c.K ≤ (κ:ℝ)) (e:NN):0 ≤ eval c.raw (nnCode κ e):=
 Fc.Z43 c κ [] hκ (by simp) e
open FX
def rankRow (r:ℤ) (a:List ℕ × ℤ) (p:Raw):Keyed:=
 let w:=r*a.2
 let m:=monomMul a.1 a.1
 ((encode m,m),w*a.2)::p.map fun b=>
   let n:=monomMul a.1 b.1
   ((encode n,n),2*w*b.2)
def rankRaw (r:ℤ):Raw→List Keyed
 | []=>[]
 | a::p=> rankRow r a p::rankRaw r p
abbrev rankVal (v:ℕ→ℝ) (r:ℤ) (p:Raw):keyVal v (rankRaw r p).flatten=(r:ℝ)*(valR v p*valR v p):=by
 induction p with
 | nil=>simp [rankRaw,keyVal,valR]
 | cons a p ih=>
   have hv:keyVal v (rankRow r a p)=
     (r:ℝ)*((a.2:ℝ)*(a.1.map v).prod)*((a.2:ℝ)*(a.1.map v).prod+2*valR v p):=by
     clear ih
     induction p with
     | nil=>simp only [rankRow,keyVal,List.map_nil,List.sum_nil,List.map_cons,List.sum_cons,Int.cast_mul,Zcd,valR];ring
     | cons b p ih=>
       simp only [rankRow,keyVal,List.map_cons,List.sum_cons,Zcd,Int.cast_mul,Int.cast_ofNat] at ih ⊢
       simp only [valR,List.map_cons,List.sum_cons] at ih ⊢
       linarith only [ih]
   rw [rankRaw,List.flatten_cons,show ∀ a b,keyVal v (a++b)=keyVal v a+keyVal v b from fun a b=>by simp [keyVal],hv,ih]
   simp only [valR,List.map_cons,List.sum_cons]
   ring
def toCode (p:Raw):Zhr:=p.map fun x=>(x.1,(x.2:ℚ))
abbrev toCodeVal (v:ℕ→ℝ) (p:Raw):eval v (toCode p)=valR v p:=by
 induction p with
 | nil=>rfl
 | cons a p ih=>simp only [toCode,List.map_cons,eval_cons,Rat.cast_intCast,valR,List.sum_cons] at ih ⊢;rw [ih]
abbrev Rows (n:ℕ):=List (ℤ × (Fin n→Raw))
def forms {n:ℕ} (v:ℕ→ℝ) (m:(Fin n→Raw)→Zhr) (xs:Rows n):ℝ:=
 (xs.map fun x=>(x.1:ℝ)*eval v (m x.2)).sum
def rawRows (p q:Raw):Raw:=keyRows (pairsRaw p q)
abbrev rawRowsVal (v:ℕ→ℝ) (p q:Raw):valR v (rawRows p q)=valR v p*valR v q:=by
 rw [rawRows,keyRowsVal,pairsVal]
def outerRaw (e:Zhr) (p:List (ℤ×Raw)):Option Raw:=
 if fits e 16 then
   some (rawRows (terms e 16) (unkey (treeR 40 (p.flatMap fun x=>rankRaw x.1 x.2))))
 else none
abbrev outerVal (v:ℕ→ℝ) (e:Zhr) (p:List (ℤ×Raw)) (r:Raw) (h:outerRaw e p=some r):
 valR v r=16*(p.map fun x=>(x.1:ℝ)*(eval v e*(valR v x.2*valR v x.2))).sum:=by
 unfold outerRaw at h
 split at h
 · next hh=>
   cases h
   rw [rawRowsVal,termVal v _ _ hh,unkeyVal,treeVal]
   clear hh
   induction p with
   | nil=>simp
   | cons x p ih=>
     simp only [List.map_cons,List.sum_cons,List.flatMap_cons]
     rw [List.map_append,List.sum_append,←keySumVal,rankVal]
     rw [mul_add,ih]
     norm_num
     ring
 · contradiction
structure Matrix (κ:ℚ) where
 size:ℕ
 code:(Fin size → Raw) → Zhr
 positive : ∀ {n:ℕ} (c:Data n),c.K ≤ (κ:ℝ) →
   ∀ a,0 ≤ eval c.raw (code a)
 quick:Rows size→Option Raw
 sound:∀ v a r,quick a=some r→valR v r=16*forms v code a
def Matrix.zero (κ:ℚ):Matrix κ:=
 ⟨0,fun _=> [],by intro n c hκ a; simp,fun _=>some [],by intro v a r h;cases h;simp [valR,forms]⟩
def flatMul (p q:Zhr):Zhr:=p.flatMap fun a=>q.map fun b=>(monomMul a.1 b.1,a.2*b.2)
abbrev flatMulVal (v:ℕ→ℝ) (p q:Zhr):eval v (flatMul p q)=eval v p*eval v q:=by
 induction p with
 | nil=>simp [flatMul]
 | cons a p ih=>
   simp only [flatMul,List.flatMap_cons,eval_append,eval_cons,add_mul] at ih ⊢
   rw [ih]
   congr 1
   clear ih
   induction q with
   | nil=>simp
   | cons b q ih=>simp only [List.map_cons,eval_cons,Zcd,Rat.cast_mul,ih];ring
def qmul (p q t:Zhr):Zhr:=
 match p,q with
 | [],_ => []
 | _,[] => []
 | [([],a)],[([],b)]=>scale (a*b) t
 | _,_=>flatMul (flatMul p q) t
abbrev qmulVal (v:ℕ→ℝ) (p q t:Zhr):eval v (qmul p q t)=eval v p*eval v q*eval v t:=by
 unfold qmul
 split <;> simp only [eval_nil,eval_cons,List.map_nil,List.prod_nil,add_zero,mul_one,zero_mul,mul_zero,flatMulVal,eval_scale,Rat.cast_mul]
def quadratic {r:ℕ} (M:Fin r→Fin r→Zhr) (a:Fin r→Zhr):Zhr:=
 ((List.ofFn fun i=>List.ofFn fun j=>
    qmul (a i) (a j) (M i j)).flatten).flatten
abbrev quadraticVal (v:ℕ→ℝ) {r:ℕ} (M:Fin r→Fin r→Zhr) (a:Fin r→Zhr):
 eval v (quadratic M a)=∑ i,∑ j,eval v (a i)*eval v (a j)*eval v (M i j):=by
 have h (i j:Fin r):eval v (qmul (a i) (a j) (M i j))=
     eval v (a i)*eval v (a j)*eval v (M i j):=by
   exact qmulVal _ _ _ _
 simp only [quadratic,FX.Zfu,List.map_flatten,List.sum_flatten,List.map_ofFn,List.sum_ofFn,
   Function.comp_apply,h]
def exponentAt (f:Array Zht) (i:Fin f.size):Zht:=
 f.getD i.val ⟨0,0,0⟩
def rawLeg (p:Raw) (m:List ℕ):Raw:=
 match p with
 | []=>[]
 | [([],z)]=>[(m,z)]
 | _=>p.map fun x=>(monomMul x.1 m,x.2)
def Matrix.outer (κ:ℚ) (e:NN) (f:Array (List ℕ)):Matrix κ:=
 let leg:=fun a:Fin f.size→Raw=>(List.ofFn fun i=>rawLeg (a i) (f.getD i.val [])).flatten
 ⟨f.size,fun a=>flatMul (nnCode κ e) (flatMul (toCode (leg a)) (toCode (leg a))),by
   intro n c hκ a
   rw [flatMulVal,flatMulVal]
   exact mul_nonneg (Z6i c κ hκ e) (mul_self_nonneg _),
   fun xs=>outerRaw (nnCode κ e) (xs.map fun x=>(x.1,leg x.2)),by
     intro v xs r h
     rw [outerVal v _ _ _ h]
     simp only [forms,List.map_map,Function.comp_apply,flatMulVal,toCodeVal]
     rfl⟩
abbrev isPoint (w:Weight) (f:Array Zht):Prop:=
  ∀ i j:Fin f.size,
     Degrees (shift w.polynomial ((exponentAt f i).add (exponentAt f j)))
def dotRaw (v w:Raw) (r:ℤ):Raw:=
 match v,w with
 | [],_=>[]
 | _,[]=>[]
 | [([],a)],[([],b)]=>[([],r*a*b)]
 | _,_=>rawScale r (rawMul v w)
def fastDot (a b:Raw) (r:ℤ) (z:Raw):Raw:=
 match a,b with
 | [],_=>z
 | _,[]=>z
 | [([],u)],[([],v)]=>match z with
   | [([],w)]=>[([],r*u*v+w)]
   | _=>([],r*u*v)::z
 | _,_=>dotRaw a b r++z
def dotList {n:ℕ} (i j:Fin n):Rows n→Raw
 | []=>[]
 | (r,f)::xs=>fastDot (f i) (f j) r (dotList i j xs)
abbrev dotVal (v:ℕ→ℝ) (a b:Raw) (r:ℤ):
 valR v (dotRaw a b r)=(r:ℝ)*(valR v a*valR v b):=by
 unfold dotRaw
 split
 · simp [valR]
 · simp [valR]
 · simp [valR];ring
 · rw [rawScaleVal,rawVal]
abbrev fastDotVal (v:ℕ→ℝ) (a b:Raw) (r:ℤ) (z:Raw):
 valR v (fastDot a b r z)=(r:ℝ)*(valR v a*valR v b)+valR v z:=by
 unfold fastDot
 split
 · simp [valR]
 · simp [valR]
 · split
   · simp [valR];ring
   · simp [valR];ring
 · rw [show ∀ x y,valR v (x++y)=valR v x+valR v y from fun x y=>by simp [valR],dotVal]
abbrev dotListVal (v:ℕ→ℝ) {n:ℕ} (i j:Fin n) (xs:Rows n):
 valR v (dotList i j xs)=(xs.map fun x=>(x.1:ℝ)*(valR v (x.2 i)*valR v (x.2 j))).sum:=by
 induction xs with
 | nil=>rfl
 | cons a xs ih=>
   rw [dotList,fastDotVal,ih]
   rfl
def mulFast (q p:Raw):Raw:=match p with
 | []=>[]
 | [([],z)]=>if z=0 then [] else rawScale z q
 | _=>rawRows q p
abbrev mulFastVal (v:ℕ→ℝ) (q p:Raw):valR v (mulFast q p)=valR v q*valR v p:=by
 unfold mulFast
 split
 · simp [valR]
 · split
   · next h=>simp [h,valR]
   · rw [rawScaleVal]; simp [valR]; ring
 · exact rawRowsVal _ _ _

def active {n:ℕ} (xs:Rows n) (i:Fin n):Bool:=xs.any fun x=>!(x.2 i).isEmpty
def dotSparse {n:ℕ} (xs:Rows n) (i j:Fin n):Raw:=
 if active xs i && active xs j then dotList i j xs else []
abbrev dotSparseVal (v:ℕ→ℝ) {n:ℕ} (xs:Rows n) (i j:Fin n):
 valR v (dotSparse xs i j)=valR v (dotList i j xs):=by
 unfold dotSparse
 split
 · rfl
 · next h=>
   have hz:∀ x ∈ xs,(x.2 i)=[] ∨ (x.2 j)=[]:=by
     intro x hx
     by_contra hn
     have h1:active xs i=true:=List.any_eq_true.mpr ⟨x,hx,by simp [List.isEmpty_iff,show x.2 i≠[] from fun e=>hn (.inl e)]⟩
     have h2:active xs j=true:=List.any_eq_true.mpr ⟨x,hx,by simp [List.isEmpty_iff,show x.2 j≠[] from fun e=>hn (.inr e)]⟩
     simp [h1,h2] at h
   rw [dotListVal]
   simp only [valR,List.map_nil,List.sum_nil]
   symm
   apply List.sum_eq_zero
   intro a ha
   obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
   rcases hz x hx with he|he <;> simp [he]
def rowR:ℕ→ℕ→Raw
 | 0,_=>[]
 | n+1,w=>
    if w=0 then [] else
    let i:=w%32
    let c:=((w/32%512:ℕ):ℤ)-256
    (if i=0 then [] else [i-1],c)::rowR n (w/16384)
def momentR (a b d:ℕ):Raw:=
 let k:=a*(9-d)-a*(a-1)/2+b
 rowR 8 ((shortWord d >>> (112*k))%2^112)
abbrev rowVal (v:ℕ→ℝ) (n w:ℕ):
 valR v (rowR n w)=eval v (shortRow n w):=by
 induction n generalizing w with
 | zero=>rfl
 | succ n ih=>
   rw [rowR,shortRow]
   split
   · rfl
   · simp only [valR,List.map_cons,List.sum_cons,eval_cons,Rat.cast_intCast] at ih ⊢
     rw [ih]
abbrev trimRVal (v:ℕ→ℝ) (p:Raw):valR v (p.filter fun x=>x.2!=0)=valR v p:=by
 induction p with
 | nil=>rfl
 | cons a p ih=>by_cases h:a.2=0 <;> simp [valR,h] at ih ⊢ <;> rw [ih]

def shrinkMom (w:Zhu) (p:Raw):Raw:=
 if w.length≤1 then p else (joinR p).filter fun x=>x.2!=0
def intMom (w:Zhu) (e:Zht) (factor:ℕ):Raw:=
 shrinkMom w (w.flatMap fun t=>
   let a:=t.2.add e
   rawScale (t.1.num*((factor/t.1.den:ℕ):ℤ)) (momentR a.a a.b a.d))
abbrev integralMomVal (v:ℕ→ℝ) (w:Zhu) (e:Zht) (k:ℕ)
 (h:∀ t∈w,k%t.1.den=0):
 valR v (intMom w e k)=k*eval v (Zal w e):=by
 have h0 (p:Raw):valR v (shrinkMom w p)=valR v p:=by
   unfold shrinkMom
   split
   · rfl
   · rw [trimRVal,joinVal]
 rw [intMom,h0]
 clear h0
 unfold Zal quickIntegral shift
 induction w with
 | nil=>simp [valR]
 | cons t w ih=>
   simp only [List.flatMap_cons,List.map_cons,List.flatten_cons,eval_append,mul_add]
   rw [FX.pairSum,rawScaleVal,ih (fun a ha=>h a (by simp [ha])),swiftEval]
   have hd:((k/t.1.den:ℕ):ℝ)*t.1.den=k:=by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (h t (by simp)))
   have hn:(t.1.den:ℝ)≠0:=by exact_mod_cast t.1.den_nz
   unfold momentR shortMom
   rw [rowVal,Int.cast_mul,Int.cast_natCast,Rat.cast_def,←hd]
   field_simp
   <;> ring
def pairMom {n:ℕ} (w:Weight) (f g:Fin n→Zht) (i j:Fin n):Raw:=
 let a:=(f i).add (f j)
 let b:=(g i).add (g j)
 rawMul (intMom w.polynomial a 4) (intMom w.polynomial b 4)++
 rawScale (-1) (intMom (pointMul w.polynomial w.polynomial) (a.add b) 16)
abbrev pairMomVal (v:ℕ→ℝ) {n:ℕ} (w:Weight) (f g:Fin n→Zht) (i j:Fin n)
 (h:∀ t∈w.polynomial,4%t.1.den=0)
 (hh:∀ t∈pointMul w.polynomial w.polynomial,16%t.1.den=0):
 valR v (pairMom w f g i j)=16*eval v (pairMatrix w f g i j):=by
 rw [pairMom,FX.pairSum,rawVal,rawScaleVal,integralMomVal v _ _ _ h,integralMomVal v _ _ _ h,integralMomVal v _ _ _ hh]
 rw [pairMatrix,Z3n,eval_mul,pointMatrix,pointMatrix]
 have he:((f i).add (f j)).add ((g i).add (g j))=((f i).add (g i)).add ((f j).add (g j)):=by
   simp only [FU.Zht.add]
   congr 1 <;> omega
 rw [he]
 norm_num
 ring
def selected {n:ℕ} (xs:Rows n):List (Fin n):=(List.ofFn id).filter (active xs)
abbrev selectedSum {n:ℕ} (xs:Rows n) (g:Fin n→ℝ) (h:∀ i,active xs i=false → g i=0):
 ((selected xs).map g).sum=∑ i,g i:=by
 rw [selected,←List.sum_ofFn]
 change _=(List.ofFn (g ∘ id)).sum
 rw [←List.map_ofFn]
 induction (List.ofFn (n:=n) id) with
 | nil=>rfl
 | cons i l ih=>cases e:active xs i <;> simp [e,ih,h]
def pointRawBatch {n:ℕ} (m:Fin n→Fin n→Raw) (xs:List (ℤ×(Fin n→Raw))):Option Raw:=
 let inds:=selected xs
 some (keyRows ((inds.map fun i=>(inds.map fun j=>
   if i.val>j.val then [] else
   let f:=dotList i j xs
   let r:=mulFast (m i j) f
   if i.val=j.val then r else rawScale 2 r))).flatten)
abbrev pointRawBatchVal (v:ℕ→ℝ) {n:ℕ} (m:Fin n→Fin n→Zhr)
 (r:Fin n→Fin n→Raw) (hr:∀ i j,valR v (r i j)=16*eval v (m i j))
 (hs:∀ i j,eval v (m i j)=eval v (m j i)) (xs:List (ℤ × (Fin n→Raw))) (q:Raw)
 (h:pointRawBatch r xs=some q):
 valR v q=16*(xs.map fun x=>(x.1:ℝ)*eval v (quadratic m (fun i=>toCode (x.2 i)))).sum:=by
 unfold pointRawBatch at h
 cases h
 let y:=fun (i j:Fin n)=>
    if i.val>j.val then [] else
    let f:=dotList i j xs
    let r:=mulFast (r i j) f
    if i.val=j.val then r else rawScale 2 r
 let f:=fun i j=>xs.map fun x=>(x.1:ℝ)*(valR v (x.2 i)*valR v (x.2 j)*eval v (m i j))
 have ht (i j:Fin n):valR v (mulFast (r i j) (dotList i j xs))=16*(f i j).sum:=by
   have heq:valR v (mulFast (r i j) (dotList i j xs))=valR v (dotList i j xs)*(16*eval v (m i j)):=by
     rw [mulFastVal,hr,mul_comm]
   rw [heq,dotListVal]
   dsimp [f]
   clear heq
   induction xs with
   | nil=>simp
   | cons a xs ih=>
     simp only [List.map_cons,List.sum_cons] at ih ⊢
     linarith only [ih]
 have hval (i j:Fin n):valR v (y i j)+valR v (y j i)=32*(f i j).sum:=by
   have hs' : f j i=f i j:=by
     simp only [f,hs j i]
     apply List.map_congr_left
     intro x _
     rw [mul_comm (valR v (x.2 j)) (valR v (x.2 i))]
   simp only [y]
   split_ifs <;> try omega
   all_goals simp only [rawScaleVal,ht,hs',show valR v []=0 from rfl,Int.cast_ofNat]
   all_goals first | omega | ring
 have hsum (t:List Raw):valR v t.flatten=(t.map (valR v)).sum:=sumVal v t
 have hz (i j:Fin n) (h:active xs i=false ∨ active xs j=false):valR v (y i j)=0:=by
   have ht':dotSparse xs i j=[]:=by rcases h with h|h <;> simp [dotSparse,h]
   have h0:valR v (dotList i j xs)=0:=by rw [←dotSparseVal,ht'];rfl
   simp only [y]
   split_ifs <;> simp only [mulFastVal,rawScaleVal,h0,mul_zero,show valR v []=0 from rfl]
 change valR v (keyRows ((selected xs).map (fun i=>(selected xs).map (y i))).flatten)=_
 rw [keyRowsVal]
 simp only [List.flatten_flatten]
 rw [hsum]
 simp only [List.map_map]
 change ((selected xs).map fun i=>valR v ((selected xs).map (y i)).flatten).sum=_
 have hseq (i:Fin n):valR v ((selected xs).map (y i)).flatten=∑ j,valR v (y i j):=by
   rw [hsum,List.map_map]
   exact selectedSum xs (fun j=>valR v (y i j)) (fun j h=>hz _ j (.inr h))
 rw [selectedSum xs _ (fun i hi=>by rw [hseq]; exact Finset.sum_eq_zero fun j _=>hz i j (.inl hi))]
 simp only [hseq]
 have hv:=Finset.sum_congr (rfl:Finset.univ=Finset.univ) fun i _=>
   Finset.sum_congr (rfl:Finset.univ=Finset.univ) fun j _=>hval i j
 simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hv
 rw [Finset.sum_comm (f:=fun i j=>valR v (y j i))] at hv
 have heq:∑ i,∑ j,(f i j).sum=(xs.map fun x=>(x.1:ℝ)*eval v (quadratic m (fun i=>toCode (x.2 i)))).sum:=by
   clear hv ht hval hz hseq y
   induction xs with
   | nil=>simp [f]
   | cons a xs ih=>
     simp only [f,List.map_cons,List.sum_cons,Finset.sum_add_distrib,quadraticVal,toCodeVal,Finset.mul_sum] at ih ⊢
     exact congrArg (_+·) ih
 rw [←heq]
 linarith only [hv]
def covMom {n:ℕ} (w:Weight) (f:Fin n→Zht) (i j:Fin n):Raw:=
 let a:=f i
 let b:=f j
 rawMul (intMom w.polynomial ⟨0,0,0⟩ 4) (intMom w.polynomial (a.add b) 4)++
 rawScale (-1) (rawMul (intMom w.polynomial a 4) (intMom w.polynomial b 4))
abbrev covMomVal (v:ℕ→ℝ) {n:ℕ} (w:Weight) (f:Fin n→Zht) (i j:Fin n)
 (h:∀ t∈w.polynomial,4%t.1.den=0):
 valR v (covMom w f i j)=16*eval v (Z1s w f i j):=by
 rw [covMom,FX.pairSum,rawVal,rawScaleVal,rawVal]
 simp only [integralMomVal v _ _ _ h,Z1s,Z3n,eval_mul,pointMatrix,Zal]
 have hz:shift w.polynomial ⟨0,0,0⟩=w.polynomial:=by
   simp only [shift]
   conv => rhs; rw [←List.map_id w.polynomial]
   apply List.map_congr_left
   intro a _
   simp [FU.Zht.add]
 rw [hz]
 norm_num
 ring
def pointMom {n:ℕ} (w:Weight) (f:Fin n→Zht) (i j:Fin n):Raw:=
 intMom w.polynomial ((f i).add (f j)) 16
abbrev pointMomVal (v:ℕ→ℝ) {n:ℕ} (w:Weight) (f:Fin n→Zht) (i j:Fin n)
 (h:∀ t∈w.polynomial,16%t.1.den=0):
 valR v (pointMom w f i j)=16*eval v (pointMatrix w f i j):=by
 rw [pointMom,pointMatrix,integralMomVal v _ _ _ h];norm_num
def Matrix.point (κ:ℚ) (w:Weight) (f:Array Zht)
   (h:isPoint w f:=by
    set_option maxHeartbeats 0 in
     set_option maxRecDepth 50000 in
      decide +kernel)
   (h1:∀ t∈w.polynomial,16%t.1.den=0:=by decide +kernel):Matrix κ:=
   ⟨f.size,fun a=>quadratic (pointMatrix w (exponentAt f)) (fun i=>toCode (a i)),by
     intro n c hκ a
     rw [quadraticVal]
     exact Z7j c w _ h _,pointRawBatch (pointMom w (exponentAt f)),by
     intro v a r hr
     apply pointRawBatchVal v _ _ (fun i j=>pointMomVal v w (exponentAt f) i j h1) _ _ _ hr
     intro i j
     simp only [pointMatrix,FU.Zht.add,Nat.add_comm]⟩
abbrev isCovariance (w:Weight) (f:Array Zht):Prop:=
 Degrees w.polynomial ∧
     (∀ i:Fin f.size,Degrees (shift w.polynomial (exponentAt f i))) ∧
     (∀ i j:Fin f.size,
       Degrees (shift w.polynomial ((exponentAt f i).add (exponentAt f j))))
def Matrix.covariance (κ:ℚ) (w:Weight) (f:Array Zht)
   (h:isCovariance w f:=by
    set_option maxHeartbeats 0 in
     set_option maxRecDepth 50000 in
      decide +kernel)
   (h1:∀ t∈w.polynomial,4%t.1.den=0:=by decide +kernel):Matrix κ:=
   ⟨f.size,fun a=>quadratic (Z1s w (exponentAt f)) (fun i=>toCode (a i)),by
     intro n c hκ a
     rw [quadraticVal]
     exact Z1t c w _ h.1 h.2.1 h.2.2 _,pointRawBatch (covMom w (exponentAt f)),by
     intro v a r hr
     apply pointRawBatchVal v _ _ (fun i j=>covMomVal v w (exponentAt f) i j h1) _ _ _ hr
     intro i j
     simp only [Z1s,Z3n,eval_mul,pointMatrix,FU.Zht.add,Nat.add_comm]
     ring⟩
abbrev isPair (w:Weight) (f g:Array Zht):Prop:=
 let r:=f.size
 let F:Fin r → Zht:=fun i=>f.getD i.val ⟨0,0,0⟩
 let G:Fin r → Zht:=fun i=>g.getD i.val ⟨0,0,0⟩
 (∀ i j,Degrees (shift w.polynomial ((F i).add (F j)))) ∧
     (∀ i j,Degrees (shift w.polynomial ((G i).add (G j)))) ∧
     (∀ i j,Degrees (shift (pointMul w.polynomial w.polynomial)
       (((F i).add (G i)).add ((F j).add (G j)))))
def Matrix.pair (κ:ℚ) (w:Weight) (f g:Array Zht)
   (h:isPair w f g:=by
    set_option maxHeartbeats 0 in
     set_option maxRecDepth 50000 in
      decide +kernel)
   (h1:∀ t∈w.polynomial,4%t.1.den=0:=by decide +kernel)
   (h2:∀ t∈pointMul w.polynomial w.polynomial,16%t.1.den=0:=by decide +kernel):Matrix κ:=
 let r:=f.size
 let F:Fin r → Zht:=fun i=>f.getD i.val ⟨0,0,0⟩
 let G:Fin r → Zht:=fun i=>g.getD i.val ⟨0,0,0⟩
 ⟨r,fun a=>quadratic (pairMatrix w F G) (fun i=>toCode (a i)),by
     intro n c hκ a
     rw [quadraticVal]
     exact Z6y c w F G h.1 h.2.1 h.2.2 _,pointRawBatch (pairMom w F G),by
     intro v a r hr
     apply pointRawBatchVal v _ _ (fun i j=>pairMomVal v w F G i j h1 h2) _ _ _ hr
     intro i j
     simp only [pairMatrix,pointMatrix,FU.Zht.add,Nat.add_comm]⟩
abbrev isTriple (j:Fin 3) (f g h:Array Zht):Prop:=
 let r:=f.size
 let F:Fin r → Zht:=fun i=>f.getD i.val ⟨0,0,0⟩
 let G:Fin r → Zht:=fun i=>g.getD i.val ⟨0,0,0⟩
 let H:Fin r → Zht:=fun i=>h.getD i.val ⟨0,0,0⟩
 let w:=Z5a j
 (∀ v ∈ [F,G,H],∀ i k,
     Degrees (shift w.polynomial ((v i).add (v k)))) ∧
     (∀ v ∈ [F,G,H],∀ z ∈ [F,G,H],∀ i k,
       Degrees (shift w.polynomial (((v i).add (v k)).add ((z i).add (z k))))) ∧
     (∀ i k,Degrees (shift w.polynomial
       ((((F i).add (F k)).add ((G i).add (G k))).add ((H i).add (H k)))))
def triMom {n:ℕ} (w:Weight) (f g h:Fin n→Zht) (i j:Fin n):Raw:=
 let a:=(f i).add (f j)
 let b:=(g i).add (g j)
 let c:=(h i).add (h j)
 let z:=intMom w.polynomial
 rawScale 2 (rawMul (rawMul (z a 2) (z b 2)) (z c 2))++
 rawScale (-1) (rawMul (z (a.add b) 4) (z c 4))++
 rawScale (-1) (rawMul (z (a.add c) 4) (z b 4))++
 rawScale (-1) (rawMul (z (b.add c) 4) (z a 4))++
 rawScale 2 (z ((a.add b).add c) 16)
abbrev triMomVal (v:ℕ→ℝ) {n:ℕ} (w:Weight) (f g h:Fin n→Zht) (i j:Fin n)
 (ha:∀ t∈w.polynomial,2%t.1.den=0)
 (hb:∀ t∈w.polynomial,4%t.1.den=0)
 (hc:∀ t∈w.polynomial,16%t.1.den=0):
 valR v (triMom w f g h i j)=16*eval v (Z58 w f g h i j):=by
 simp only [triMom,FX.pairSum,rawScaleVal,rawVal,integralMomVal v _ _ _ ha,integralMomVal v _ _ _ hb,
   integralMomVal v _ _ _ hc,Z58,Fc.sumCode,Z2x,eval_mul,eval_scale,pointMatrix,Z56,Z57,
   List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
 norm_num
 ring
def Matrix.triple (κ:ℚ) (j:Fin 3) (f g h:Array Zht)
   (hc:isTriple j f g h:=by
    set_option maxHeartbeats 0 in
     set_option maxRecDepth 50000 in
      decide +kernel)
   (h1:∀ t∈(Z5a j).polynomial,2%t.1.den=0:=by decide +kernel)
   (h2:∀ t∈(Z5a j).polynomial,4%t.1.den=0:=by decide +kernel)
   (h3:∀ t∈(Z5a j).polynomial,16%t.1.den=0:=by decide +kernel):Matrix κ:=
 let r:=f.size
 let F:Fin r → Zht:=fun i=>f.getD i.val ⟨0,0,0⟩
 let G:Fin r → Zht:=fun i=>g.getD i.val ⟨0,0,0⟩
 let H:Fin r → Zht:=fun i=>h.getD i.val ⟨0,0,0⟩
 let w:=Z5a j
 ⟨r,fun a=>quadratic (Z58 w F G H) (fun i=>toCode (a i)),by
     intro n c hκ a
     rw [quadraticVal]
     exact Z59 c w F G H (Z5b c j)
       hc.1 hc.2.1 hc.2.2 _,pointRawBatch (triMom w F G H),by
     intro v a r hr
     apply pointRawBatchVal v _ _ (fun i j=>triMomVal v w F G H i j h1 h2 h3) _ _ _ hr
     intro i j
     simp only [Z58,pointMatrix,FU.Zht.add,Nat.add_comm]⟩
def divR (q:Raw):Raw:=q.map fun x=>(x.1,x.2/8)
abbrev divRVal (v:ℕ→ℝ) (q:Raw) (h:q.all (fun x=>x.2%8==0)=true):
 8*valR v (divR q)=valR v q:=by
 induction q with
 | nil=>simp [valR,divR]
 | cons x q ih=>
   simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
   simp only [valR,divR,List.map_cons,List.sum_cons,mul_add] at ih ⊢
   rw [ih h.2]
   have he:((x.2/8:ℤ):ℝ)*8=(x.2:ℝ):=by exact_mod_cast Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero h.1)
   rw [←he]
   ring
def localRaw (e:Zhr) (q:Raw):Option Raw:=
 if fits e 1 then some (rawRows (terms e 1) q)
 else if fits e 8 && q.all (fun x=>x.2%8==0) then some (rawRows (terms e 8) (divR q)) else none
abbrev localRawVal (v:ℕ→ℝ) (e:Zhr) (q r:Raw) (h:localRaw e q=some r):valR v r=eval v e*valR v q:=by
 unfold localRaw at h
 split at h
 · next hb=>cases h;rw [rawRowsVal,termVal v _ _ hb];norm_num
 · split at h
   · next hh=>
     cases h
     simp only [Bool.and_eq_true] at hh
     rw [rawRowsVal,termVal v _ _ hh.1,←divRVal v _ hh.2]
     norm_num
     ring
   · contradiction
def Matrix.localize (κ:ℚ) (e:NN) (M:Matrix κ):Matrix κ:=
 ⟨M.size,fun a=>flatMul (nnCode κ e) (M.code a),by
   intro n c hκ a
   rw [flatMulVal]
   exact mul_nonneg (Z6i c κ hκ e) (M.positive c hκ a),fun a=>
     (M.quick a).bind (localRaw (nnCode κ e)),by
   intro v a r h
   cases hm:M.quick a with
   | none=>simp [hm] at h
   | some q=>
     simp only [hm,Option.bind_some] at h
     rw [localRawVal v _ _ _ h,M.sound _ _ _ hm]
     simp only [forms,flatMulVal]
     clear h hm
     induction a with
     | nil=>simp
     | cons x a ih=>
       simp only [List.map_cons,List.sum_cons,mul_add] at ih ⊢
       rw [ih]
       ring⟩
def directionValue (r:ℕ×ℕ) (i:ℕ):Raw:=
 let k:=r.1
 let w:=(r.2 >>> (k*i))%2^k
 if w=0 then [] else [([],signed w)]
def Matrix.gram (M:Matrix κ) (r:ℕ×ℕ):Zhr:=
 FY.evenCode
   (M.code (fun i=>directionValue r i.val))
abbrev Matrix.Z4r {n:ℕ} (c:Data n) (κ:ℚ)
   (hκ:c.K ≤ (κ:ℝ)) (M:Matrix κ) (r:ℕ×ℕ) :
   0 ≤ eval c.raw (M.gram r):=by
 rw [Matrix.gram,Z35]
 have h1:=M.positive c hκ (fun i=>directionValue r i.val)
 have hrκ:c.reflection.K ≤ (κ:ℝ):=by rw [Z92]; exact hκ
 have h2:=M.positive c.reflection hrκ (fun i=>directionValue r i.val)
 positivity
abbrev Entry:=ℕ×ℕ×(ℕ×ℕ)
inductive Term where
 | scalar (numerator exponent template:ℕ)
 | gram (family:ℕ) (xs:List Entry)
def gramPoly (M:Matrix κ) (x:Entry):Zhr:=scale ((x.1:ℚ)/x.2.1) (M.gram x.2.2)
def Term.polynomial (κ:ℚ) (energy:Zhr) (templates:ℕ→Fb.Descriptor)
   (families:ℕ→ Matrix κ):Term → Zhr
 | .scalar a e t=>scale ((a:ℚ)/2^e) ((templates t).polynomial κ energy)
 | .gram f xs=>(xs.map (gramPoly (families f))).flatten
abbrev Term.sound {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (templates:ℕ→Fb.Descriptor) (families:ℕ→ Matrix κ)
   (hκ:c.K ≤ (κ:ℝ))
   (hE:eval c.raw energy ≤ 0) (hER:eval c.reflection.raw energy ≤ 0) (t:Term) :
   0 ≤ eval c.raw (t.polynomial κ energy templates families):=by
 cases t with
 | scalar a e t=>
   rw [Term.polynomial,eval_scale]
   exact mul_nonneg (by positivity) ((templates t).sound c κ energy hκ hE hER)
 | gram f xs=>
   rw [Term.polynomial,FX.Zfu]
   induction xs with
   | nil=>simp
   | cons x xs ih=>
     rw [List.map_cons,List.map_cons,List.sum_cons,gramPoly,eval_scale]
     exact add_nonneg (mul_nonneg (by positivity) (Matrix.Z4r c κ hκ _ _)) ih
open FX
def den:ℕ:=1744786769896095344492544000000000000000
def fromRaw (p:Raw):Zhr:=p.filterMap fun t=>
 if t.2=0 then none else some (t.1,(t.2:ℚ)/(den:ℚ))
abbrev fromVal (v:ℕ→ℝ) (p:Raw):eval v (fromRaw p)=valR v p/den:=by
 induction p with
 | nil=>simp [valR,fromRaw]
 | cons a p ih=>
   by_cases h:a.2=0
   · simp [fromRaw,valR,h] at ih ⊢
     exact ih
   · simp [fromRaw,valR,h] at ih ⊢
     rw [ih]
     ring
def weight (x:Entry):ℤ:=(x.1:ℤ)*(den/(16*x.2.1):ℕ)
def rows (M:Matrix κ) (xs:List Entry):Rows M.size:=
 xs.map fun x=>(weight x,fun i=>directionValue x.2.2 i.val)
def good (x:Entry):Bool:=decide (0<x.2.1 ∧ den%(16*x.2.1)=0)
def gramRaw (M:Matrix κ) (xs:List Entry):Option Raw:=
 if xs.all good then (M.quick (rows M xs)).map fun q=>q.filter fun t=>FY.parity t.1 else none
abbrev valEven (v:ℕ→ℝ) (p:Raw):valR v (p.filter fun t=>FY.parity t.1)=
  (valR v p+valR (FY.reflected v) p)/2:=by
  induction p with
  | nil=>simp [valR]
  | cons t p ih=>
    simp only [valR,List.filter_cons,List.map_cons,List.sum_cons,FY.Z91] at ih ⊢
    cases ht:FY.parity t.1
    · have hx:FY.Zap t.1 = -1:=by
        have hx':FY.Zap t.1=1∨FY.Zap t.1= -1:=by
          clear ih ht
          induction t.1 with
          | nil=>exact .inl rfl
          | cons i m ih=>cases ho:FY.oddVariable i <;> rcases ih with e|e <;> simp [FY.Zap,ho,e]
        exact hx'.resolve_left (fun he=>by have:= (FY.parityOk t.1).mpr he;rw [ht] at this;contradiction)
      simp only [Bool.false_eq_true,if_false,hx,Rat.cast_neg,Rat.cast_one]
      rw [ih];ring
    · simp only [if_true,(FY.parityOk t.1).mp ht,Rat.cast_one,List.map_cons,List.sum_cons]
      rw [ih];ring
abbrev gramRawVal (v:ℕ→ℝ) (M:Matrix κ) (xs:List Entry) (z:Raw) (h:gramRaw M xs=some z):
 valR v z=den*eval v (xs.map (gramPoly M)).flatten:=by
 unfold gramRaw at h
 split at h
 · next hb=>
   cases hq:M.quick (rows M xs) with
   | none=>simp [hq] at h
   | some q=>
     simp only [hq,Option.map_some,Option.some.injEq] at h
     rw [←h]
     rw [valEven,M.sound v _ _ hq,M.sound (FY.reflected v) _ _ hq,FX.Zfu]
     clear h hq
     induction xs with
     | nil=>simp [forms,rows]
     | cons x xs ih=>
       simp only [List.all_cons,Bool.and_eq_true,good,decide_eq_true_eq] at hb
       simp only [forms,rows,List.map_cons,List.sum_cons,gramPoly,eval_scale,Matrix.gram,FY.eval_even,
         weight,Int.cast_mul,Int.cast_natCast,Rat.cast_div,Rat.cast_natCast] at ih ⊢
       rw [mul_add,mul_add,add_add_add_comm,add_div,ih hb.2]
       have hd:((den/(16*x.2.1):ℕ):ℝ)*(16*x.2.1:ℝ)=den:=by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hb.1.2)
       have hx:(x.2.1:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt hb.1.1
       rw [←hd]
       field_simp
       <;> ring
 · contradiction
def atomD : Fc.Atom → ℕ
 | .nonpositiveEnergy=>1024000000000000000
 | .knownLeading | .refinedLeading=>5760
 | .oddSign _ | .oddCube _ | .l1=>256
 | .linear _ | .atomicSquare _ | .newton _ | .mass _=>8
 | _=>1
def scalarRaw (κ:ℚ) (energy:Zhr):NN→Option (ℕ×Raw)
 | .leaf a=>
   let p:=a.polynomial κ energy
   let d:=atomD a
   if fits p d then some (d,terms p d) else none
 | .mul a b=>match scalarRaw κ energy a,scalarRaw κ energy b with
   | some (d,r),some (e,s)=>some (d*e,rawMul r s)
   | _,_=>none
 | .square p=>if fits p 1 then some (1,rawMul (terms p 1) (terms p 1)) else none
 | _=>none
abbrev scalarVal (v:ℕ→ℝ) (κ:ℚ) (energy:Zhr) (t:NN) (d:ℕ) (r:Raw)
 (h:scalarRaw κ energy t=some (d,r)):
 valR v r=d*eval v (t.polynomial (Fc.Atom.polynomial κ energy)):=by
 induction t generalizing d r with
 | leaf a=>
   rw [scalarRaw] at h
   split at h
   · next hh=>cases h;exact termVal v _ _ hh
   · contradiction
 | mul a b ih ja=>
   rw [scalarRaw] at h
   split at h
   · next da x db y ha hb=>
     cases h
     rw [rawVal,ih _ _ ha,ja _ _ hb,F7.Nonnegative.polynomial,eval_mul,Nat.cast_mul]
     ring
   · contradiction
 | square p=>
   rw [scalarRaw] at h
   split at h
   · next hh=>cases h;rw [rawVal,termVal v _ _ hh,F7.Nonnegative.polynomial,eval_mul];norm_num
   · contradiction
 | scale => simp [scalarRaw] at h
def packScalar (κ:ℚ) (energy:Zhr) (a e:ℕ) (t:Fb.Descriptor):Option Raw:=
 match scalarRaw κ energy t.expression with
 | none=>none
 | some (d,r)=>
   let b:=d*t.denominator*2^e
   if 0<b ∧ den%b=0 then some (joinR (rawScale (a*t.numerator*(den/b):ℕ) (r.filter fun x=>FY.parity x.1))) else none
abbrev packScalarVal (v:ℕ→ℝ) (κ:ℚ) (energy:Zhr) (a e:ℕ) (t:Fb.Descriptor) (r:Raw)
 (h:packScalar κ energy a e t=some r):
 valR v r=den*eval v (scale ((a:ℚ)/2^e) (t.polynomial κ energy)):=by
 unfold packScalar at h
 split at h
 · contradiction
 · next d p hp=>
   dsimp only at h
   split at h
   · next hh=>
     cases h
     have hv:valR v (p.filter fun x=>FY.parity x.1)=d*eval v (FY.evenCode (t.expression.polynomial (Fc.Atom.polynomial κ energy))):=by
       rw [valEven,scalarVal v κ energy _ _ _ hp,scalarVal (FY.reflected v) κ energy _ _ _ hp,FY.eval_even]
       ring
     rw [joinVal,rawScaleVal,hv,Fb.Descriptor.polynomial,eval_scale,eval_scale]
     simp only [Int.cast_mul,Int.cast_natCast,Nat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast]
     have hb:((den/(d*t.denominator*2^e):ℕ):ℝ)*(d*t.denominator*2^e)=den:=by
       exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hh.2)
     have hd:0<d:=by
       rcases Nat.eq_zero_or_pos d with he|he
       · rw [he] at hh; simp at hh
       · exact he
     have hn:0<t.denominator:=by
       rcases Nat.eq_zero_or_pos t.denominator with he|he
       · rw [he] at hh; simp at hh
       · exact he
     rw [←hb]
     field_simp
   · contradiction
def packTerm (κ:ℚ) (energy:Zhr) (templates:ℕ→Fb.Descriptor)
   (families:ℕ→Matrix κ):Term→Option Raw
 | .scalar a e t=>packScalar κ energy a e (templates t)
 | .gram f xs=>gramRaw (families f) xs
abbrev packTermVal (v:ℕ→ℝ) (κ:ℚ) (energy:Zhr) (templates:ℕ→Fb.Descriptor)
   (families:ℕ→Matrix κ) (t:Term) (r:Raw)
   (h:packTerm κ energy templates families t=some r):
   valR v r=den*eval v (t.polynomial κ energy templates families):=by
 cases t with
 | scalar a e t=>
   exact packScalarVal v κ energy a e (templates t) r h
 | gram f xs=>exact gramRawVal v (families f) xs r h
def accum (κ:ℚ) (energy:Zhr) (templates:ℕ→Fb.Descriptor)
   (families:ℕ→Matrix κ) (ts:List Term):Raw:=
 let ps:=ts.map (packTerm κ energy templates families)
 if ps.all Option.isSome then keyRows (ps.filterMap id)
 else []
abbrev sumTermsVal (v:ℕ→ℝ) (κ:ℚ) (energy:Zhr) (templates:ℕ→Fb.Descriptor)
   (families:ℕ→Matrix κ) (ts:List Term):
   eval v (fromRaw (accum κ energy templates families ts))=
    if (ts.map (packTerm κ energy templates families)).all Option.isSome then
    (ts.map fun t=>eval v (t.polynomial κ energy templates families)).sum else 0:=by
 let f:=packTerm κ energy templates families
 let g:=fun t=>eval v (Term.polynomial κ energy templates families t)
 unfold accum
 dsimp only
 split
 · next h=>
   have hv:(List.map (valR v) ((ts.map f).filterMap id)).sum=
     (den:ℝ)*(ts.map g).sum:=by
     change (ts.map f).all Option.isSome=true at h
     induction ts with
     | nil=>simp
     | cons t ts ih=>
       simp only [List.map_cons,List.all_cons,Bool.and_eq_true] at h
       cases he:f t with
       | none=>simp [he] at h
       | some r=>
         simp only [List.map_cons,he,List.filterMap_cons,id_eq,List.map_cons,List.sum_cons,mul_add]
         rw [packTermVal v κ energy templates families t r he]
         exact congrArg (_+·) (ih h.2)
   rw [fromVal,keyRowsVal,←rawSum,sumVal,hv]
   exact mul_div_cancel_left₀ _ (by norm_num [den])
 · rfl
abbrev Zb6 {n:ℕ} (c:Data n) (κ:ℚ) (energy:Zhr)
   (templates:ℕ→Fb.Descriptor) (families:ℕ→ Matrix κ)
   (hκ:c.K ≤ (κ:ℝ))
   (hE:eval c.raw energy ≤ 0) (hER:eval c.reflection.raw energy ≤ 0) (ts:List Term) :
   0 ≤ eval c.raw (fromRaw (accum κ energy templates families ts)):=by
 rw [sumTermsVal]
 split
 · next h=>
   clear h
   have hall : ∀ t ∈ ts,0 ≤ eval c.raw (t.polynomial κ energy templates families):=
     fun t _=>t.sound c κ energy templates families hκ hE hER
   revert hall
   induction ts with
   | nil=>intro hall; simp
   | cons t ts ih=>
     intro hall
     have ht:=hall t (by simp)
     have hs:=ih (fun q hq=>hall q (by simp [hq]))
     simpa only [List.map_cons,List.sum_cons] using add_nonneg ht hs
 · exact le_rfl
end FD
namespace FF
open FD FV FU FP
def a0:Array (List ℕ):= #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14]]
def a1:Array (List ℕ):= #[[],[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14]]
def a2:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩,⟨1,3,0⟩,⟨0,4,0⟩]
def a3:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩]
def a4:Array Zht:= #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩]
def a5:Array Zht:= #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩]
def a6:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨1,2,0⟩,⟨0,3,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,1⟩,⟨1,1,1⟩,⟨0,2,1⟩]
def a7:Array (List ℕ):= #[[0],[1],[2],[3],[4],[5],[6],[7],[8],[9],[10],[11],[12],[13],[14],[15],[16],[17],[18],[19],[20],[21],[22],[23],[24],[25],[26],[27],[28]]
def a8:Array Zht:= #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩,⟨1,0,1⟩]
def a9:Array Zht:= #[⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩,⟨0,1,0⟩,⟨1,1,0⟩,⟨0,2,0⟩,⟨0,0,1⟩,⟨1,0,1⟩]
def a10:Array Zht:= #[⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩]
def a11:Array Zht:= #[⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩]
def a15:Array (List ℕ):= #[[],[1],[2],[3],[4],[11],[13]]
def a16:Array Zht:= #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩]
def a17:Array Zht:= #[⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
def a18:Array Zht:= #[⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩]
def linFamily (κ:ℚ) (i:ℕ):Matrix κ:=
 let w:=(if i<33 then (0xadedacecabebaaeaa9e9a8e8a7e7a3e3a2e20d0c8b8a8988878685848312818013 >>> (8*i)) else (0x7b3b7a3a79397838773776367535743473337232713170306f2f6e2e100f0e110b0605040302010013 >>> (8*(i-140))))%256
 let a:Fc.Atom:=if w/32%2=0 then .linear ⟨w%32%20,by omega⟩ else .rawBound ⟨w%32%28,by omega⟩ (w/64%2==1)
 Matrix.outer κ (.leaf a) (if i≥140 then a15 else if w≥128 then a1 else a0)
def m103 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.l1)) a1
def m104 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 0) a6
def m105 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 7) a6
def m106 (κ:ℚ):Matrix κ:=Matrix.covariance κ (.standard 7) a6
def m107 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 8) a6
def m108 (κ:ℚ):Matrix κ:=Matrix.covariance κ (.standard 8) a6
def m109 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 9) a6
def m110 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 10) a6
def m111 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 2) a6
def m112 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 3) a6
def m113 (κ:ℚ):Matrix κ:=Matrix.point κ (.standard 6) a6
def m114 (κ:ℚ):Matrix κ:=Matrix.outer κ (.leaf (.linear 19)) a7
def m115 (κ:ℚ):Matrix κ:=Matrix.pair κ (.standard 0) a8 a9
def m116 (κ:ℚ):Matrix κ:=Matrix.pair κ (.standard 10) a10 a11
def m117 (κ:ℚ):Matrix κ:=Matrix.pair κ (.standard 11) a10 a11
def m118 (κ:ℚ):Matrix κ:=Matrix.pair κ (.standard 12) a10 a11
def m181 (κ:ℚ):Matrix κ:=Matrix.triple κ 0 a16 a17 a18
def m182 (κ:ℚ):Matrix κ:=Matrix.triple κ 1 a16 a17 a18
def m183 (κ:ℚ):Matrix κ:=Matrix.triple κ 2 a16 a17 a18
def local33 (κ:ℚ) (i:ℕ):Matrix κ:=
 let w:Array NN:=#[(.leaf (.linear 19)),(.leaf (.linear 1)),(.leaf (.linear 0)),(.leaf (.linear 18)),(.square [([0],1)]),(.square [([1],1)]),(.leaf (.boundedProduct 0 false true))]
 let m:Array (Matrix κ):=#[(Matrix.point κ (.standard 0) a2),(Matrix.point κ (.standard 1) a3),(Matrix.point κ (.standard 2) a3),(Matrix.point κ (.standard 3) a3),(Matrix.point κ (.standard 4) a3),(Matrix.point κ (.standard 5) a3),(Matrix.point κ (.standard 6) a4)]
 Matrix.localize κ (w.getD (i%7) (.square [])) (m.getD (i/7) (FD.Matrix.zero κ))
def local82 (κ:ℚ) (i:ℕ):Matrix κ:=
 let w:Array NN:=#[(.leaf (.linear 19)),(.leaf (.linear 1)),(.leaf (.linear 0))]
 let m:Array (Matrix κ):=#[(Matrix.covariance κ (.standard 6) a4),(Matrix.covariance κ (.mul (.standard 6) (.standard 6)) a5),(Matrix.covariance κ (.mul (.standard 1) (.standard 6)) a5),(Matrix.covariance κ (.mul (.standard 6) (.standard 2)) a5),(Matrix.covariance κ (.mul (.standard 6) (.standard 3)) a5),(Matrix.covariance κ (.mul (.standard 6) (.standard 4)) a5),(Matrix.covariance κ (.mul (.standard 6) (.standard 5)) a5)]
 Matrix.localize κ (w.getD (i%3) (.square [])) (m.getD (i/3) (FD.Matrix.zero κ))
def local119 (κ:ℚ) (i:ℕ):Matrix κ:=
 let w:Array NN:=#[(.leaf (.linear 1)),(.leaf (.linear 0)),(.leaf (.linear 2))]
 let m:Array (Matrix κ):=#[(m106 κ),(m108 κ),(m115 κ),(m116 κ),(m117 κ),(m118 κ)]
 Matrix.localize κ (w.getD (i%3) (.square [])) (m.getD (i/3) (FD.Matrix.zero κ))
def families (κ:ℚ) (i:ℕ):Matrix κ:=
 if i<33 then linFamily κ i else
 if i<82 then local33 κ (i-33) else
 if i<103 then local82 κ (i-82) else
 if i<119 then (#[m103 κ,m104 κ,m105 κ,m106 κ,m107 κ,m108 κ,m109 κ,m110 κ,m111 κ,m112 κ,m113 κ,m114 κ,m115 κ,m116 κ,m117 κ,m118 κ]).getD (i-103) (FD.Matrix.zero κ) else
 if i<137 then local119 κ (i-119) else
 if i<140 then FD.Matrix.zero κ else
 if i<150 then linFamily κ i else
 if i=150 then FD.Matrix.zero κ else
 if i<182 then linFamily κ (i-1) else
 (#[m181 κ,m182 κ,m183 κ]).getD (i-182) (FD.Matrix.zero κ)
end FF
namespace FD
end FD
namespace FE
open FD Fb FP FV
def t0:NN:=(.leaf (.atomicSquare 2))
def t1:NN:=(.leaf (.atomicSquare 3))
def t2:NN:=(.leaf (.boundedProduct 10 false false))
def t3:NN:=(.leaf (.boundedProduct 10 false true))
def t4:NN:=(.leaf (.boundedProduct 11 false false))
def t5:NN:=(.leaf (.boundedProduct 11 false true))
def t6:NN:=(.leaf (.boundedProduct 12 false true))
def t7:NN:=(.leaf (.boundedProduct 12 true false))
def t8:NN:=(.leaf (.boundedProduct 12 true true))
def t9:NN:=(.leaf (.boundedProduct 13 true false))
def t10:NN:=(.leaf (.boundedProduct 13 true true))
def t11:NN:=(.leaf (.boundedProduct 2 false false))
def t12:NN:=(.leaf (.boundedProduct 2 false true))
def t13:NN:=(.leaf (.boundedProduct 3 false true))
def t14:NN:=(.leaf (.boundedProduct 3 true false))
def t15:NN:=(.leaf (.boundedProduct 3 true true))
def t16:NN:=(.leaf (.boundedProduct 7 false true))
def t17:NN:=(.leaf (.boundedProduct 7 true false))
def t18:NN:=(.leaf (.boundedProduct 7 true true))
def t19:NN:=(.leaf (.boundedProduct 8 false true))
def t20:NN:=(.leaf (.boundedProduct 8 true false))
def t21:NN:=(.leaf (.boundedProduct 8 true true))
def t22:NN:=(.leaf (.boundedProduct 9 false true))
def t23:NN:=(.leaf (.boundedProduct 9 true false))
def t24:NN:=(.leaf (.boundedProduct 9 true true))
def t25:NN:=(.leaf (.fifth))
def t26:NN:=(.leaf (.linear 0))
def t27:NN:=(.leaf (.linear 1))
def t28:NN:=(.leaf (.linear 10))
def t29:NN:=(.leaf (.linear 11))
def t30:NN:=(.leaf (.linear 14))
def t31:NN:=(.leaf (.linear 15))
def t32:NN:=(.leaf (.linear 16))
def t33:NN:=(.leaf (.linear 18))
def t34:NN:=(.leaf (.linear 2))
def t35:NN:=(.leaf (.linear 3))
def t36:NN:=(.leaf (.linear 4))
def t37:NN:=(.leaf (.linear 5))
def t38:NN:=(.leaf (.linear 6))
def t39:NN:=(.leaf (.linear 7))
def t40:NN:=(.leaf (.linear 8))
def t41:NN:=(.leaf (.linear 9))
def t42:NN:=(.leaf (.nonpositiveEnergy))
def t43:NN:=(.leaf (.oddCube 0))
def t44:NN:=(.leaf (.oddCube 1))
def t45:NN:=(.leaf (.oddCube 4))
def t46:NN:=(.leaf (.oddCube 5))
def t47:NN:=(.leaf (.oddSign 0))
def t48:NN:=(.leaf (.oddSign 1))
def t49:NN:=(.leaf (.oddSign 2))
def t50:NN:=(.leaf (.rawBound 10 false))
def t51:NN:=(.leaf (.rawBound 10 true))
def t52:NN:=(.leaf (.rawBound 11 false))
def t53:NN:=(.leaf (.rawBound 11 true))
def t54:NN:=(.leaf (.rawBound 13 false))
def t55:NN:=(.leaf (.rawBound 13 true))
def t56:NN:=(.leaf (.rawBound 14 true))
def t57:NN:=(.leaf (.rawBound 15 false))
def t58:NN:=(.leaf (.rawBound 15 true))
def t59:NN:=(.leaf (.rawBound 16 false))
def t60:NN:=(.leaf (.rawBound 17 false))
def t61:NN:=(.leaf (.rawBound 17 true))
def t62:NN:=(.leaf (.rawBound 19 true))
def t63:NN:=(.leaf (.rawBound 2 false))
def t64:NN:=(.leaf (.rawBound 2 true))
def t65:NN:=(.leaf (.rawBound 21 true))
def t66:NN:=(.leaf (.rawBound 23 false))
def t67:NN:=(.leaf (.rawBound 23 true))
def t68:NN:=(.leaf (.rawBound 24 false))
def t69:NN:=(.leaf (.rawBound 25 false))
def t70:NN:=(.leaf (.rawBound 25 true))
def t71:NN:=(.leaf (.rawBound 27 false))
def t72:NN:=(.leaf (.rawBound 27 true))
def t73:NN:=(.leaf (.rawBound 9 false))
def t74:NN:=(.leaf (.refinedLeading))
def t75:NN:=(.leaf (.third))
def baseTemplate (i:ℕ):NN:=
 let row:Array NN:=#[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16,t17,t18,t19,t20,t21,t22,t23,t24,t25,t26,t27,t28,t29,t30,t31,t32,t33,t34,t35,t36,t37,t38,t39,t40,t41,t42,t43,t44,t45,t46,t47,t48,t49,t50,t51,t52,t53,t54,t55,t56,t57,t58,t59,t60,t61,t62,t63,t64,t65,t66,t67,t68,t69,t70,t71,t72,t73,t74,t75,(.leaf (.boundedProduct 11 true true)),(.leaf (.boundedProduct 13 false true)),(.leaf (.boundedProduct 2 true true)),(.leaf (.first)),(.leaf (.knownLeading)),(.leaf (.l1)),(.leaf (.linear 17)),(.leaf (.oddCube 2)),(.leaf (.oddCube 3)),(.leaf (.oddCube 6)),(.leaf (.rawBound 12 false)),(.leaf (.rawBound 14 false)),(.leaf (.rawBound 16 true)),(.leaf (.rawBound 19 false)),(.leaf (.rawBound 21 false)),(.leaf (.rawBound 22 false)),(.leaf (.rawBound 22 true)),(.leaf (.rawBound 24 true)),(.leaf (.rawBound 8 true)),(.leaf (.rawBound 9 true))]
 row.getD i (.square [])
def pairTemplate (i:ℕ):Descriptor:=
 let t:=i-369
 let j:=if t<16896 then t/512 else (t-16896)/128+140
 let w:=(if j<33 then (0xadedacecabebaaeaa9e9a8e8a7e7a3e3a2e20d0c8b8a8988878685848312818013 >>> (8*j)) else (0x7b3b7a3a79397838773776367535743473337232713170306f2f6e2e100f0e110b0605040302010013 >>> (8*(j-140))))%256
 let a:Fc.Atom:=if w/32%2=0 then .linear ⟨w%32%20,by omega⟩ else .rawBound ⟨w%32%28,by omega⟩ (w/64%2==1)
 let legs:=if j≥140 then FF.a15 else if w≥128 then FF.a1 else FF.a0
 let n:=if t<16896 then 16 else 8
 let u:=legs.getD (t/2%n) []
 let v:=legs.getD (t/(2*n)%n) []
 ⟨1,1,.mul (.leaf a) (.square (if u=v then [(u,1)] else [(u,1),(v,if t%2=0 then 1 else -1)]))⟩
def templates (i:ℕ):Descriptor:=
 let u:ℕ:=(if i<192 then (if i<96 then (if i<48 then (if i<24 then 0x8a92804eca000065001131700018b00015800225e60112e50002ab0000b093a64a09d2a404a9520274890132448078f2214c9110a6448893253807921c04a94d826486c00264a0013240 else 0xa89800524c002226200d930007478009438005f1c001510000746000543000353400151a000a0d0004c68002234201a4c0007660005530003596c01a4b600925b00452dc000a32012524) else (if i<72 then 0x7448003a14002a0a000e84000a820006c600034300015180015cb800945c001e32000e99000d8a8006854001e2a001a9600180a0008258002a2c0014960007490006a4c0033260020130 else 0x7a4000bb14003c8a0010c41007e20004d0c0025860010c21008e11804cec0023766010ba10095d0004e8440263e00119e300d850008228001d1400150a0008850805220002210201b870)) else (if i<144 then (if i<120 then 0xe95d804eaec02657600d8220070111c43104d9f8806d2440368e199c470ccdb97806d23b03891d81b46ecce237467102123679089b4e844e274226cfa01387d009c3c7c0e233c6011c93 else 0xd878004c3400251a000e9a000d660004d2d801da0000db02008eb0804755c0235aa0002d40091611e3c9c0f1e4c09932604e9d281e4c9413264a0952a504c952025466c531b36001dabb) else (if i<168 then 0x16228007d10002588001ebe00081f0804cf80020424012a1100990080682800291400208b0007858004c2c001d100013060009430004c10002930001b19000ccc8003a58003722000e930 else 0x3c9118a6488c52a53809521c04c8ce0a74c6c13a33628cd9b1009520004a6c0dc488071dc403686209c43084e217626d0ba13681091c3c844da4422712211366d089b4e804000044022de0))) else (if i<288 then (if i<240 then (if i<216 then 0x94f8004a28001d16001b090009448004a1400250600129800074a8004a54002524000e900007678003a34002596c011b170092a00048b5002758400e2c24e95281e4c900f26462992a31 else 0x1810046b94f244809122314a8ce09e4c6c12a43609cd9b04a6cd8004c8c401b02400e01236ee181c42e84da34046d2d30000009004d10003e86000f3f00085f0804af800257600133a0) else (if i<264 then 0x91810048bc80235e60122e43c7918a64a6c0d9b3606d0c210096d80076f8001f7c000f3e0009108803a0c00403200129900090c8004a58003626001290000d8d0006d30003696c00e302 else 0x386d088076ec00351600198b001005800522c002416000e0b000d448006814004a9a001284000d4c8006e50003822002511000d480004668402698000dcc001025b003d2d801d96c013b16)) else (if i<336 then (if i<312 then 0xd85800682c002a1600000b000e0b8003664002720001b0d000d0d00080680024340011cb7008e8d274c900f254809919b10001300000940d9b8c06e1c403686189c3f0c0d9b7c07103b1 else 0x790880462c401b1600130800098c0006e5c0029320013150009898004a4c00262000149a000ce60005130003396c00054048912027488c52a44627104413766e01b78f00e234240123e0) else (if i<360 then 0xfe18007cfc0021b420130a000de70004a2000380e000f180008cc0806c48002a2400150f000a25b0048ca001c650012316006d61274a8c4da08826cfc30388dd880731400217a2010bb1 else 0x24490010e48007724004790002248000864080771c00218e201f460))))
 let w:=u >>> (25*(i%24))
 let a:=baseTemplate (w/16%128-1)
 let b:=w/2048%128
 let c:=w/262144%128
 let m:=if b=0 then a else .mul a (baseTemplate (b-1))
 if i<369 then ⟨#[1,2,4,8,16,32,64,128,256,5760,11520,1024000000000000000].getD (w%16) 1,1,
    if c=0 then m else .mul m (baseTemplate (c-1))⟩ else pairTemplate i
def Zag (κ:ℚ):ℕ→Matrix κ:=FF.families κ
def directionBlock (b:ℕ):ℕ×ℕ:=
 (if b<17 then (if b<8 then (if b<4 then (if b<2 then (if b<1 then (0x37e24e35718d31824e2d924e2b218d250b4f21624d1cb28f1aa94d18794e13ca8f0f1a8f088b8f06198d02724d00018d,0x18510000000060a008006d007fd94a414000032068014000d13fe840000000316b0240140003acb81889528000000056fa53005e801eeff94810c000081470034064e2238f58000000033fffd02a00000000008e800003500000013aff80000000905c0c0060000161252097000004500c064000000080000060000002000002000a0fa210f800000020700000066a00000000e8d90c00000002b200400000000689400000084006e800000002e80073000000ca0ffd8000000006e298820c00000000002b2c000400000000002c0000000b8803202aa29bfe000000005a7008017c0099cb041400000200402405ce) else (0x272285260244249a4523d14522e1852219452022471e2a471bf94e16fa9011fa900d9a8e0b694e066a9004614d00028e,0x200000000b800ff83800003b9a441ffa47ce2161f305460f8012b7fc000033eb80000ff8000041d70000031800000020183ee512ebc000000160881c000000027a004000000000194dd800000280c01200000001900040000000000163780000000833a5000003d800179e23204a000060100a0f8786ec00000000781e0800000000c0800e8000000007000001000307d8a02c5b00000000a88016a000710000b34446)) else (if b<3 then (0x4cef0a46fcca3ed74936f70931550928970a22054a1bc50a139f490d6d8907cd0906d94604aa8703c90700f347000146,0x8fa798800000000000000e843f4000eca94000000176fee2ee7574ac00000000000001948940000000003a583fc32400000341cc3c1000000000040c5b35c0fd77f80000000000000042c0a34c000000000000006543691b0a6c4aaa8f1f2f51be3ac00000000000000a8cc48000000000000002da34ff077893c0b3410e96ac00000000019cab800000000011cace061821ac0bcc000000000000010bf5abd7895a0000000028760b186c9ff48000000000000036600c000000000015136b467a800000224547de2b8000000000016eff00000000008c8f854973000004ee8437f860000000000d7bffbfa193ee600000000000000094981f280000000000000019be2765006f0701ca48eb68b000000000003ca474000000000001fa8f42c46c4fb60972520000000000476ee0000000001365409f2ec40341fc134001de0040000000e100c004ca0001e440010000000001a0183f8) else (0x6916c9632d495dd4c955170a4e854a48450a401f493a35493495092c26ca25458a1eb54a16d7090ef70908c58900070a,0x1f3db1bd80cc9a000000000000013374cec000000000000006dd7e2b2ab5086ae406468e0000000000133b5c000000000037b7a2868ec40473f13e8000000001b8584000000000fe9e0049c9f7f3bbc000000000000011a3de1d77880500000002553ddf05d4a230000000000000031ae2c00000000001291b2fc2fc000001d76a7217a800000000002aa450000000000db77280199000008601e5b5d80000000000920ac0c80c926c8000000000000009078733800000000000000e1b0a66726aa0c115bd26673000000000005e2a3000000000003fa1c6c9f429a3528c6dc00000000000dc70000000000301db8756da94ef978000000000000110b64ee4b16340000000afa64bc14d4cb0000000000000079ad680000000000053c68797db80000014c1f239bd6000000000003a8f2800000000014495c54369800002228dc9c28800000000002b2ad0a48f85b84000000000000034232c2c0000000000000360b458ad12ea02383b1f1886444400000000000000afd6da000000000000001e2e53085a80ec00c45c775fa800000000001e9c46000000000001642aa36894c06e5bf00000000000000ea659fc9fd3c3e000000075dc8024a91dbe00000000000000))) else (if b<6 then (if b<5 then (0x6d0d89644f0a5c2e8a55ed0a4dc74946768940d50938170a31358a2af50a2317091b7ec91595490cd70a06454a00050a,0x31527b114a4800000000001300180000000000026de8ce0a38e13f2a800000000000000a4c631017db58800000016e2a0328cead8c000000000000008e324e8000000000000461c448d7e1ee00000004da32b1023c90000000000000131d8e00000000001f88d4a7aa00000382a36a0340000000000fa190131b3b306000000000000001308f61f000000000000000b5381e62425ae8b722d6febb68d000000000000043cacc8000000000000288c79c58bbbd03baa0764740000000000b1f180000000002325bea8a3a01c2910000000000000012d562b879371cc0000003a84fd95a68d490000000000000017f6f500000000000afca319d11e0000005d58a4885b0000000000024ce3c000000000088806da1040000004abe519000000000003ba2dfe42d75ac800000000000003e7a3aac00000000000001cc4fa459ed9f81831162c7b2a8b00000000000000ba83e400000000000000e1893607a82da117580c9f4a00000000002ab418000000000072508d266e1fce219c0000000000000036072708ecf1f80000002c1b8608c4d6468000000000000004cda400000000007df8c340e42000001881f15dc3800000000007a7f800000000002de546454e0000017bac923a40000000000) else (0x72ff0a6ade8a62b7495ad70952f7094a86ca43f54a3db50a358f492f5d8929bd0920af4a17ef0a0f7eca079f090006c9,0x3e59ac7000000000000002e0738721ef74c00000004a717018c17c3b0000000000000036f616200000000000004e53145d959020000003a343efc4a95500000000000001d1dcf3c357dc000000000000000023cd874400000000000000f9b5c5af62b2adbec392efeb389d40000000000000001009140000000000000244ab9a1a68d0399c8c809252aa0400000000000002c1b72080000000000000012e91bd3813bc29dac058000000000000033b8e6547a2e30000000df7746c70188a80000000000000c2bc30000000000031fc8c11170000005d4e1b41f60000000000025df00000000002765c19170400000bf0c8e4ec0000000000392115d24541972000000000000003078e2ee000000000000002bc0e079e88a3200f22030139c00000000000cf7080000000000010230500da845fc85559d80000000000f5d580000000007de67288c901cce0dc000000000000003cafdb4282252ec000000112b57eb8cf4812000000000000000f76b4d600000000000000ea4bccf39cac160000000a7ec5904f7ef4800000000000001daa5f840000000000000dd36368f136cc0000000445c160649ad0800000000000001a9743cb00f5ee000000000000004aa6a2a80000000000000515f71da15013174512ac2eeb4a400000000000005cdb85a00000000000002a32935bcef81a)) else (if b<7 then (0x68bec962d5495d350954c6ca4e354a47f50a3fcf4939e5493445092c764a25958a1f054a16df490f46c909158900074a,0x32ca989a6a7e6600000000000001f76a56800000000000003910b81a760a3103d7a71f1000000000005e7b9000000000000ccc254a4293f7a1e7b6c0000000000a83cc0000000003de349f67da17e87b80000000000000ed0ba5de0351700000008781918030ee580000000000000a7df30000000000028f9cae7db0000006c6d985f5200000000000fca84000000000290f0138254000025573158ca800000000029d051420e90c0a0000000000000027fe392e0000000000000035434921c73bca435fe29584800000000001610720000000000109e95affda75aa87bdbd000000000006313000000000098e4e1d092b51ebd8000000000000d2205b89f8040000003581a5041cfac0000000000001d252c000000000001cd231b43ea0000005534889e1d000000000000b7dd600000000005f9361d694a000007778f24c0d00000000000a0cafd28033757000000000000000a064124800000000000000d7bac606c444dd399899465fb5320000000000000069aefa000000000000024b1bb21665cca00884dd6ce200000000000752b38000000000006d80a9113b173f50aa0000000000000042e06f297d075b00000000367e3b2133f83c800000000000000) else (0x7496c96c26ca63b6ca5be64a53bf494c26c94685093dc70a3556ca2d368a250f491d2f091596c90d26ca06954a00054a,0x166cf73caed3c0800000000000010f6593400000000000001128b6c35187388be85400000000000001ca6cdfaf034a600000004c235b252528c800000000000001cacb040000000000000063b56e6a12f2e00000024cd943bb44d0600000000000002a02e420000000000001e6992087ebbe000000493d7d2f670a000000000000075ee87697b02a7000000000000000a54edc4800000000000000e9cf7e345876a54d4120bb05697e00000000000000aea2b4000000000000018d561d268088431ef2203df0000000000522d20000000000649eb84dca5a8ec8700000000000000299a8185c7f2b300000002b8ae438619ace000000000000009bea0a8000000000000017928cb4165fc20000002b8abb4892071600000000000000a4bfcc0000000000000f16910af30bac000000177585f34a625000000000000018c2d61a2890a12000000000000001dd4ea3e00000000000000527602be428ed3d4f1f3485e9a51000000000000000f084e3400000000000000edf071e8f562105c6c396278d3580000000000000b75a618000000000000022d6cd8ce19002ff495e800000000000003b39cb509faaf0000000e4b41dc49c38c0000000000000099332000000000000993fc567c0000009daa9813b80000000000060798000000000065c939c8742000004156f2cbaa80000000000)))) else (if b<12 then (if b<10 then (if b<9 then (0x74b70a6c968a6427895bff49541f094baeca451d4a3edd0a36b7493085892a9d49218f4a18cf0a100f0a07e749000709,0x25c0bd0400000000000001674c6ad7291dcc000000250c65e00b4572000000000000000d2ee8b00000000000002baae49a1bff500000017d7cf9941ae20000000000000068d8253066a0a0000000000000000082804d300000000000000085a3b905fce6bc27f2176bc058dd4400000000000000019043e000000000000000905b8e43883f3733c29e422ca7db80000000000000568d1c000000000000000001643922b43a33f2fbe900000000000000014a0a977a33000000015a02c10ba878d00000000000001b22e4000000000007ebe1b371a0000010289be5a1400000000000b549000000000056ae23a95a8000010c3e1c187000000000072fbf5cc7d43938000000000000006353835c000000000000006331af541414a102515671495000000000001ea3aa0000000000023761a52fda5238b2f358c00000000000c32680000000001149242bddf03ebae00000000000000003266d2e2a7c372400000011e6d3a5875f413000000000000001576f4220000000000000112cd987875e25e0000000e2deb5074908d400000000000000f13d90a0000000000000103366a08654ee40000000745c1547ce17b800000000000000154a0081c42da6000000000000000233bb430000000000000028107beb07fe2aa1bd1f41806d0df00000000000000649b1a0000000000000002681ce259eb3fe) else (0x696ec96385495de50955c68a4df64a47654a3f3f4939554933b5092b968a24b58a1e750a164f490f464909158900074a,0xe4077f29cc9168000000000000095a2f3e000000000000007ff2425e62d383288c629ce00000000000f7c2800000000001071b548c7625528673c9000000000041ea10000000000955822e1b8ac8bd4c0000000000001e635ad9246450000000c544ae862e366000000000000018c6c9800000000000133345842c5ed8000001be6c20ada87c0000000000002cba8c0000000000012ddacc190000000277c5ab0f80000000000abc0ad18501027800000000000000a1bea82800000000000000d3e73bc73f5a2d00e7a754cf8000000000069b24800000000001fa757a6d9a29219e443c000000000044dd80000000002f13190ced9cda96f00000000000000f25784f0ffc400000028213522d1a79000000000000022e48c00000000000568f114b5d200000077508a9665800000000000bb2ac000000000383f4b46fec00000f82003cf5000000000029b32082072e4ca0000000000000028cd56ee00000000000000373e75e9c85048969b21ca5d63780000000000001e05ac0000000000003a086dc8496fe047891d8780000000000007a9690000000000007a17894a3e96583bae000000000000004440963996d485c00000003694e3d1166058000000000000000)) else (if b<11 then (0x7366c96af6ca62d68a5b560a532f494b96c9463cc93dceca35ae8a2dde4a25b7491dd7091686890e16ca06464a00050a,0x4448a571b17022000000000000036bd24500000000000000254fac08e18bc041f5060000000000000728f9f6d6f9aa4000000028190f8712ca200000000000000791fc900000000000004666ac972159d0000002129083a2ec13800000000000035acdb40000000000006f76f079678400000271ef48e8de78000000000001cd4ea365fc61e80000000000000028cdae0600000000000000425206155303f3d1b79f8e746e8b800000000000001ebd4c800000000000005a4ba2c85a00097e0e211d1000000000286f7000000000141bcf8c635c3fb5d000000000000004a4f50452e5250000000371de6273c1e3000000000000010ed32c0000000000000515c02b8a56a9800000153b9ca9139a7c000000000000091c81c0000000000003f0085ca310b200000079aee5ea9e6f40000000000002fd8ec3c4a85e84000000000000003929a94400000000000000b49e3d1d0fe618aed69c70e6658e800000000000002070439000000000000001deeb7d4f885ef1029c1be9187c40000000000002a1c5d800000000000003b6259ab6d88ea22247a000000000000021cf6db4b108dc0000002a64fe803b8d920000000000000052a2aa0000000000006ad10c1df97220000007264f92ede278000000000000a99cc00000000000861edb8ca000003a51ae3ee80000000000) else (0x74170a6c464a63d7895baf4953cf094bae8a451d4a3edd0a36b7493085892a9d49218f4a18cf0a100f0a07e749000709,0x27f49dd4000000000000016dc56358efcd0400000025e1270821376d000000000000000e67be20000000000001b75b09d0f3a2000000718950d59425000000000000019594334196808a0000000000000001fb3455c00000000000000220d062781da1679fdc40ef041b9350000000000000000a73180000000000000002419ac38e769c54cb35e5c84f874600000000000001502e5a400000000000000024e8d882a9e718903b080000000000000407e0c64da650000001fdfd981d3e7a00000000000000d3efe00000000000aeeb3543a4000000a3531f989400000000002c08200000000007721532a198000018779447fb00000000007369f4447d1c5380000000000000063c669d40000000000000066ed9c9431a58c1bf1c6973234000000000009dac700000000000b5257077cce1bcb330906800000000007cec10000000000080cb2a1866025633b0000000000000002e84d272db792ec00000011d40bf389f3f850000000000000016bc5ace0000000000000126b379793282420000000ff510246c74aac00000000000000fd651520000000000000111c81348c64d5800000007801d7885633dc0000000000000018c382018d545900000000000000018e7093000000000000002abb4857242fb7a267d60f8c417bb0000000000000065c41ac000000000000003025cca5c1baf2))) else (if b<14 then (if b<13 then (0x69f6c96336095d950955768a4df60a47654a3f3f49390d893325492b564a24758a1de54a15bf490efe0909154900074a,0x1de0af3d21cdc9000000000000014d240f40000000000000221f444d5256d0197c8b9bc980000000000003b54608000000000000084c17937d68fb0414cbd4000000000051b940000000002f1131a455a07bf830000000000000684850db177fe000000218163e0415af0000000000000070ef040000000000027be358d0358c0000021c9cd1abadc8000000000002a818c0000000000091836e25400000003a19d332480000000000acff93a855d902800000000000000a244735800000000000000d5cecec75a287b4a58b0f74d1800000000000c85680000000000196b2827d95c0c40d995b5000000000012675c00000000000380694eb9ebdd3188000000000000a69b6f7faed10000003a8d0c858c2320000000000000a982700000000000bf406a20a2b00000185e163717b8000000000026022c00000000001bc58a0feec00000237e15dc3600000000000a8407d88282af0800000000000000a33b1f8800000000000000dde858a73f98a647ed3c3c6e8f8000000000000b7eab0000000000005dd18d2162fd031d1f397c4000000000064126800000000001d4ff75d78162c0d6e00000000000000446d26119e36f6000000003763a7210a6475000000000000000) else (0x74de896c6eca649e4a5cce4a54a7494d0ec946dd893e6eca364e8a2ece0a26a7491ec7091776890f06ca07364a0005ca,0x19995529290fee00000000000014f51568000000000000065578030ee1c0c5844b00000000000003a3e76b6b0625e00000000b85f584bb63c00000000000001b73e4f000000000000057dea0786af100000044b903948b484000000000000027760400000000000040c5a2280e86c00000117e7dd90e2b00000000000000e3fc3f7301d33c0000000000000014436a6f00000000000000221c862ab0a9c9e82d4e7712577f400000000000000656d8400000000000002b2906c32d9b246c3f819f86200000000000d4211000000000002f52df252d145a7135000000000000004073b8270d59500000005a2d0b978de840000000000000082946000000000000002f492f31e3b0b8000000e3aaaf984593c0000000000000446dcc000000000001def6d8926e4800000190f65f4c8890000000000000beccabf112eb1e000000000000000e12a0fd000000000000002deabe9b4cf8912c29e57a3d51fd600000000000000854c5a2000000000000007a076d13cb56fc2768ec65e12790000000000000701bb2000000000000009d316e703843a335c7f00000000000000d4f3d418b786b8000000853b50a0f379e000000000000005c4efc8000000000001dcf41e850921800000316ffa8d2e1da0000000000002b0efb00000000000035cb1b3feb70000003ea47dd5c0d800000000000)) else (if b<15 then (0x745f0a6cde0a646f895c47495467094c468a45658a3f250a36ff493085c92a9d49218f4a18cf0a100f0a07e749000709,0x531e12a800000000000002e62108b44ad4d80000004d354e605e8c450000000000000024c8f48000000000002601fe4af5d68000004c2edff0f7d50000000000000c7300b20c80dba0000000000000000f93379e00000000000000112f18e3c19c2ca8fede32583415b380000000000000007a484200000000000000121a65ec75af87264d3d82402cf2300000000000000a500ca600000000000000016024e3ecccd6897ec64000000000000014d19e17f5f18000000a6a91f874a96400000000000005ee94000000000000237127b3d780000025308210670000000000002c2300000000000e451693c1100000246d4509040000000000e79a7fc8f98667000000000000000c869b2d800000000000000cfca1768715d8a30709656ea8e0000000000004fb4e0000000000028adfe25e6b60e715f605200000000000dd98e000000000000f376f3a5e012955a8000000000000002b924aa2fbd890c00000011ac01018b0d5cc0000000000000017d86096000000000000012c53b6b94b30d200000011526b30685f56800000000000001006a8e6000000000000011cbc8a09365a8000000007713ac88956e200000000000000018f850e186ac2400000000000000017dd337000000000000002ba94a972c74d042b33213920489d0000000000000066d168a00000000000000331c51e5ee8380) else (if b<16 then (0x6a76c963b6095cf60955264a4e458a47b54a3f8f49395d893375492ba64a24c58a1de58a15bf490f45c909158900074a,0x1e9b29d50d1396000000000000016328d1c00000000000002dffe8ce2899c80857b71944f800000000000310ed3800000000000024dc76f46880c394f8e23c2c0000000000001ea7340000000000020af1f928b5cae6e2fc000000000000537228239a91e000000a13eb78c3d03800000000000073d0780000000000034f4d8e8128000000d737a050fc000000000003ea0280000000001650ea3a915800002da588efebe00000000002b74605a16aaaf400000000000000289f0a7600000000000000358f2819d9ce9f4400bd2de2cc00000000000f7970000000000001e860931a344c86fad79e200000000000e6ccc0000000000c9d1d09f522835a680000000000002d7094946e86e00000097af8c84938680000000000006db900000000000006728292f798000003f089ab306600000000000277a440000000000210374556e5c000005619b8ba7dc00000000000a8c18f082c4dcd800000000000000a337d55800000000000000ddb7308746551f324aae2b7b9a000000000001c8ce00000000000022c22b2fc6882d5a86560b400000000000682848000000000009c5e16e6b4960ee1de0000000000000044905621a31e9bc000000037e2823102c82a800000000000000) else (0x7316896aa6ca62d64a5ba5ca537f494c2e894645493e268a36564a2ed60a26af491ecf0917c6490f56ca07864a00060a,0x8dbeeac5f910b000000000000075daa7c000000000000020df040fac82089760980000000000001d9f0b635ed41100000000d1a2bc2a86ad80000000000000c3a7bf80000000000000a8257268ab380000028978dc42931000000000000012b47f800000000000d135e232a41800000aa71f3ea87f00000000000071a16c1980eac8800000000000000a1bec5280000000000000112ee2815959bb07ca927bf8fe57800000000000001966e4000000000000151179629f9b085e27637bb580000000000cd9e2000000000015b10f1cff4c0f036c00000000000006186764e48e0c0000005a45b899aa9fa0000000000000315a2d0000000000000db6959c6a1798000002291be6b1d99a00000000000001718900000000000027af410b95fb0000001d8acedc194680000000000017d4843a20c99d2000000000000001bedb7de000000000000005c5f12e6a1655d18d879e47d5213c0000000000000110358a800000000000000f75f9f27a0d8b85a1ec9b01172800000000000106041e0000000000000b9f2a10329967b3f57c0000000000000459dae279e63660000001a7a8c788aa92e00000000000001c211860000000000005696469435326000000ccdc262e2be2000000000000067c726000000000000103fc474e60c0000001d5eaa8525d0000000000000)))))) else (if b<26 then (if b<21 then (if b<19 then (if b<18 then (0x70570a6a64ca61f78959cf4951ef094b0d8a44cd0a3edcca36b7493085892a9d49218f4a18cf0a100f0a07e749000709,0x2ae181040000000000000176fce4db38a7740000002718a7d83c8d92800000000000001056e8000000000912b21cbf800008e69b9f8b0000000000189d688c188531c0000000000000001ebeb4fc000000000000002290b2d584217ee9fcde2af08c7b6d00000000000000014b1428000000000000002457c758eed1330c9dda107cb796e00000000000001469538000000000000000029b4507a1c521099d20000000000009a461116b70000002e5fc4dff380000000000093d960000000001efd2504342000017f778eb9e00000000001cb034000000000a93c373f0000007b1ec10bbc0000000007408b6647c59c7400000000000000647d7d740000000000000068e6c5f43fe9be84a38a80ad20000000000024ced40000000000033779ad092e5c70137101c000000000011b02800000000012d5a0288cc0088b9800000000000000029b2f8230ecff6c0000001193cd3f8b8cf700000000000000018a44116000000000000012df288b94def4a00000012357a5866ec6c00000000000000100be7520000000000000123c81e898356d00000000752bc3c8b92b180000000000000018b981c182aa82000000000000000179bce5000000000000002c2b0ed331032682ebc63d95ed00b0000000000000067309cc0000000000000034ff47460edb98) else (0x64cec95ee54958fd49521d8a4bdd0a459d0a3d774937458931a5092ac58a23e58a1d554a152f490efd8909154900074a,0xf8d88b67bff5000000000000000bad8e3600000000000001d6ee7478dd7689ee721265c800000000007a1ba0000000000300c615b9762785eda705000000000008d5ab00000000000b799d5913b3e5f08000000000002ac8f3aa8b00000006fbe5156bc0000000000058810800000000051f6ad927a000005fb200730f00000000001f6a78000000000504d226e1c8000048d5d296b500000000005732d69c30097b8000000000000005131a724000000000000006b63fd93bb32e38462326fccf8000000000020557000000000000294f6a64718960c29b5150000000000054550000000000c99ae2e498dfd2500000000000187b48136df8000006a7735d56c40000000000000fdb000000000000b758b99b618000006ae239af7fa0000000000024e818000000000107a164709380000186be8798f000000000002a322b520bf80460000000000000028b32ac60000000000000037788371d3b424026d7f3f2c640000000000123897000000000001930896173b43100220426000000000000f8540000000000ab5ab11a5095fefbae0000000000000044a90661a6906380000000384dfae0fd6f9e800000000000000)) else (if b<20 then (0x68a5496036ca59f50a5404ca4bdf49448e893eed09380d8a317d4a2b3d0a2317491b37091595090d26ca06954a00054a,0x16efbf1d9a78000000000133c6d00000000000294082694e2b32e1a0000000000000787eed8d9d0f1c00000005017e20b9674a000000000000030227c0000000000557914408c0000168a619982000000000007411000000000080ee10315800009e40b0278800000000071a38f59821440800000000000000a1e6176800000000000001134910d596200673848dbd1e940800000000000000f5c2c000000000000138f2b5263da3455428677720000000000bcb9c00000000009e85705fcd14fc80000000000028ac449385a0000012427e83cadc000000000008ccec00000000002305a74292b000002dcd0c54cb0000000000044f658000000000435df2f780800002ddfaf2d6100000000002fd2a1c43eab2d40000000000000037a8076c00000000000000b91b08cd4b81ec32923928fd63bf8000000000000022bbfd2800000000000001f6aa03cf946440d61f744c4400000000026ea500000000000e132a63921bda0410000000000000141cf232294b4b800000058d351a2d297d000000000000008df3b0000000000017099859cf0000004f6e2f430400000000000b46d200000000002c4fc00c91200000829672abd980000000000) else (0x47828d45118d416a4d3ef98d3c898d3a198d362a4e33e98c2f3a8f2cc98d2a994e218f4a18cf0a100f0a07e749000709,0x3800000000070300c000b4002003dca52400000601800c0082046c0000000e08647001f400a032bfe600001002b80600a1248c00000af4002c02cd8660000022c180a0103e0830000000027f400000014e00ff8000050000008428060103a0f800000000401a00000000460040000000002000000500601803879210000208000303e0000232e40000000000000002842bcd31cbdcd400000011841a618bda76800000000000000195ab1f2000000000000012d6e57b945e74a00000012ebb02466f01d00000000000000100424b2000000000000012a2ff009cc9af0000000072dc0a08d6641400000000000000186bfa21803f39000000000000000179becf000000000000002c815b373402f2a310ce4598f6dc70000000000000067e9f8200000000000000366352662938a2))) else (if b<23 then (if b<22 then (0x1a534e16624e15718514a945136a8412a1451189470fda460e2a460cc2450b32850a6945088a8606814d02728d00018d,0x16fcf00000000007ffeae370a000475c000ba085e9f5003ff0000000b505208000c003f9b67844c80f02b677c10008a00001000040b0016f801ff6300000c700078fc000040001d2641ef21ff3a000002006b5c007e100194000005d31e3000036800f07d8e1c80000000098b80200038000801531ce0000003681007009183) else (0x47b24f4441564021963ba1983831563152962ef94f28ca5624a9961cda991889971182590d995906925901e19900018a,0x5100000a4006740000cd0000000ff00000270000b40000efc2be800747c0020d00000224000011f1c10c000e2a000056000058080001f7c0000000000000000000a840007d000034daff400050d000e903000000007fc1e00000001a22acea801a10000002c1d2b000000c00181f483e00012000351200000016e2f0000001ffe38356fff00001122fe380000ab40000405000004c0b3e5000324be000038000980000000020000480000000000b2000000002b0005a000640013c46820000000000000002800000c008020050e500012800000003c00020000000001a80000000bc9018007a803ff9c30080000000000000c000064003c1fd7d8003200000000e002dc000000001b00000000a41ed8003fe00741ec300700000100f0000008000003443c004010824001e8002d1000)) else (if b<24 then (0x2d318c2b8246298a4726b98f208a561a5a56137a960ec9990cc14d0a218e07e18c06324605194704294602324700014e,0x2000000318800b0000e00005c800ae40308016800ff8000030000a040c80f80000d000259b400000004e3f0000001ff91a584fff00001b43f9180001ffe20000000de9a80000003fa97ffdebf80000e21aa9600003fe3c80000000268ae00000000c87b400270c6000003d0b07a800002401a000000040000000500000004d004002b230000010c0d07e0c040000811000000006000800000301400340699120016c0080214401820004006000610000c801ff00001e30000080005200c0) else (if b<25 then (0x3c32463b118636628f322a4f2e099627da5621aa561b7a5616ca8f14d2471052500dd1500b018f08618e03629000024c,0x26001f400802b6000700304c1000003080031200000c300000001ff000009c8000139007ffda00ff8000000f68000101c000038880000a8cfb6b0001a90a00059150000000ff82800000039b7a59ffb9800001502b7a00007fc540000000c4d20000000711dffcc4710000054d21d80001381b0000000f769c0000007ff1938f77fc00001b69f1800000c400000000810000000000448007e8000000116000005dff0000004c700000003c3b80000007f003fe0000000ae00007f80000800000100000028000006c018000004000005c00000d02000015cb100000162000ac00000003a00005c00000001000000002bad1260025803ff9a) else (0x40f9973d8956396996328a9627fb5a24da8a22595020294e1ec2451cb94d183a5015c98d0ecb9009834d050250000290,0x100000000a000f8c00000000001200001406080001c90001f0e1df00089080102600001c48000048d01c48002648c000409ec00000001a2e580000000ff956411a500000001eae61580000000400002b40000000000000000018000011400836d000000000e38211580000000004570003ffe00000022e000010029a00330200000030a0007e00000100000033e000026883204249ff00003da0008000108a0683f060349c00000e7ffd800000004b003a00000000a00000208201a02e4c00da88de000000033c4000e3e800000000000010000cc0000000000000aafff800000000038dc7694de0007f3000052e3f81a0d000000e2b3fe00000004e0036800000000c17000000606a134000000010c008000000000))))) else (if b<30 then (if b<28 then (if b<27 then (0x2f29052e89442c594e28b24d23b29021a94d1aca9612fa9911da440f698d0d614d0af18d07f19005e94d03f24700024e,0x1201e1f3000df800041400401910812d200000030220ff803a8002e9c01e23c00000190a20000000000510000600000003e0000c4001404040cf98c0000000352930000000100162cfb53000000018c93162000003985ce30000005c9a96200000e31630000000000000005d03800000000383effc3c00000200000060801c0c0696100be0000003382910000000110038080f1c664000032000001200100000c000047181a0fb18160010001ff000008eff00000000024000006e80000da00) else (0x3b61563482962f829028c25827594925798a2279902112451d028d1882501203500fa94f0b724f08a18f02725600018d,0x14e0000118000fc541f800e1c4000d80f00000002000b0000000064c800d5ff65000000100ac7f000001a40039d51002000000039c00620a054400280b1048000000000000400018006a0000000702100000008a007fc0000f90008800a82200102603420000450000004000001a02600007fcd18c588005100000000130b41f000d50018526e000688c00001a401c6000000000006600000000768c48000000213ffff63c00000000002f2000437000000000008001498000201f000002108000000038740000001e801ff00000900028080f01f0000100005440000000014c020000000042e539500200003fc042d00002000001f55801100c3c8)) else (if b<29 then (0x2e014f2a91562462562041961e3b451c094e19099017598911ab8d0fc98a0dea8609c99607298e04898e02814d000150,0x800103df0780007c00f000006fe000245f6e40003e500310380000000d0508000000ff84f10d0ff80000385084c00001d000000d6c00007c920e80000f70a000800000000008a0007e600000700340a506086000340d80000000d0000018af00c01002d803f000000000000002bba4e81238000ce18000d74aae0a80040d80d00001000006700027122a3000001668000064099858002e73e0003b60000005880300400922a600000058c0240404a630000010c0f07e08300c207c003008310061) else (0x33628f2f028e2a825023a2961f81961b9959141a9812fa440e7a5009fa5007598e063986054946031a87012247000186,0xa3000002900080101001ff0000000102000007fc87000000000080000000c52200031800110005c2d007fc000017000f60e168001c70239ff00000001343b00000000280e62353327c00002003ace50000050c0000050c00008044c67c000b103000200200000f0002ff80000000300003c838000000000000008000080007200000004009e800000000e00028000004000400000710e000003fff760000000080010c000000017e000000033c180000001ff0020800000022c80000016100d010269c003a01a57c1e051a3100046801000000021400cc007fc000008070081d))) else (if b<32 then (if b<31 then (0x30529628d2982561562062901ed2851de1461cf1851bd1861a194b16724d13a18f11494f0cca5008924f04125000028d,0x2808400000007fd89000000004651c2780045000000898a520000001d23c000001e001ff0000024200000000000000000000670000000068000280000558000fd425f80085d4000909e000000080d800000000037c004ec000000080000000120020e001a03800204e040001066b00000407c0000b40000000482c550037401ff8031030000122c0000040800000500001f80007c1b0000130f0000025ffe78000000034006e0000000092480000161d7fc0000002900048000001bf2000013a600d0000000ff80334000000001800000000015d2808c0066c006b558) else (0x41494f3e49903c694c37b99933aa8d2f2a502a7a8f257a901efb501c23471801960d839806839005a10700f28f000146,0xf0000d080007c08000010e00008500000028000000022fc0000805000008ea8000e58a000a8a10000000100a00000af87c0000000050131560010c00400243d608010000000a9c1000000011001ff000000001800000150029600000000760019400000000021a8000000e9618e000000003600400000000001202c600000008452f665200000000007a00007ffc000000000074000041500040000000005a000000900000000654a00001f00500007180000000000000000000c000001300010e8c000000000380013d9000000000001c400004f600000000010614000000000203f680000000000000225c0003f940000000000500f30009c000000002003000000001d002000000000220f81c3)) else (if b<33 then (0x38318535618f3062902de1502a3a4d253a901f234f190b4f145a8f10b24d0de18f0b615006b28f04f207048087000198,0x2a02950040000ce0c00001c08000000d5fd00000118de25800000008000017c00000001900042be000080880003400000000a7fcb80009800464e10858390000000410c00000000019a001b200000000090436000000003c11e1d900000000007aa0007ffc00000005392ac0000000ac0e7bffe0000000001474000245000000007aa8000001b4003980000000ad8003580000011720000000bfff028010c000a8ea00002460800007c06800002100012be000020280000220000000000801680000000794002c40000030005803fc00012105c00000000c004080000069e00001d007000) else (if b<34 then (0x40989a3ef89a3a7a5038214f36724635594734b94432fa07311a863001472ee1862802961d839816c2580b639a00039a,0x40000000400004000000010000417fe0000743313c0000001b80001400000004c0041ff0000300400d8800a200ffe88a0603e113c1fd06801a007f80000480039000400ec840807c00540800695054000000000200088000000050504059ff5080000000085030000003a800000000000000000010c000005000509d4000000004380011df000000000000b8000052a00000000f000000000000020021023b40000011045e0000001ff002dc000000080008000000000000000000002cdc0003ff800902c800000000103a0d8cb000000000002f500001a100000000014000288c00000000000000000409c000800004f31e4000000004316f8baa0000000000044500000150000000) else (0x1a09a00009a,0x84000000000008000400000000)))))))
def singlePair (g:ℕ):ℕ×ℕ:=
 let i:=g/50
 let j:=g/2%25
 let x:=2 <<< (2*i)
 if i=j then (2,x) else (2,x+((if g%2=0 then 2 else 1) <<< (2*j)))
def vector (g:ℕ):ℕ×ℕ:=
 if 2700≤g then singlePair (g-2700) else
 let p:=directionBlock (g/16)
 let x:=p.1 >>> (24*(g%16))
 let n:=x%64
 let k:=x/64%32
 let o:=x/2048%8192
 let r:=(p.2 >>> o)%2^(n*k)
 (k,r)
def decodeWord:ℕ→ℕ→List ℕ
 | 0,_=>[]
 | n+1,w=>w%2^45::decodeWord n (w>>>45)
def readEntry (w:ℕ):Entry:=
 (w/2097152, (#[0,1,3,9,15,45].getD (w%8) 0)*2^(w/8%64),vector (w/512%4096))
def decodeTerms (ws:List ℕ):List Term:=ws.flatMap fun w=>
 let xs:=decodeWord (w/256%1024) (w>>>18)
 if w%256=255 then xs.map fun t=>if t%8>0 then .scalar (t/2097152) (t/8%64) (369+t/512%4096*7+t%8-1)
    else .scalar (t/2097152) (t/4096%512) (t/8%512)
 else [.gram (w%256) (xs.map readEntry)]
def sevenTerms:List Term:=decodeTerms [0xd778aab000055bc053000058dda2a400034eea54c0061735d2b70030b9ad75a80c7b4cd92fc0014c66c14800157b35caf001f2f9ae5e005e80cd5afc001e764813200a233236b400005d9195b000051c8bad80000e61216c00001b08e9f00000784755000016c22ad40000ee10d64000077084b600002b8415300000ec1ea6c0000e60f13c00001305e8b00003f82e5a800013c152980000d60a96400156b008ae00002b7fe57000001bff2ac000205fe55e00047aff0b40003ef7f45a000008bf8aa4000035fc146000002fde8700000b7ec58800000bf5abc000085fa96200000afceab0000577e65900001bbf0a9400024df755400085efae9e0008397d3550000f4be72d8000165f255e001b66f80a20000e97b45b800003bd62b8000005e816e000036f2eaf00001d76b4f000101bb0acc000795d7566000036e9cae00005d74b56000009ba0a58000b65cb54e00010eda4a60000056cf4d0000a6b652c8002b35b113e005812d88ad006abf6c059000029b5d9f00001fdaa54800003ac78a40007195175b800001a6cad8001d3534566000d7a994b40000074a5548004e3a502bc01d00d25d52000006920b500053d48859000008a43290000015215260000d2904b400004148143800006a37ad00000f51bd220002728d4910000014664d80064ca2dad401868d149580000be884ad0005153ab598008379c02a8001edcd896200035a6c2b600003d35d4e80040f9adad8007984d2544001e1a68cad00002f33749000c3b98bac40001b4c515c000ca2624b600052d3005980000997e2a40023ecbed5a0000165dcb10024b12e558800f409702c8015be4b6d3800016656eb50009e32b3550000069572d000319ca6d6e00000250ca700009526f56000002932aac000b4c8fd6200014a3ec910001491f5578000f88fa2a8000d747cd5a00214a3e2aa0009891dd4f0003528eea740002dc761440009e2394a100001b1ac52800a528d5ac4000c946a968000ac2350a10003231a65a0002438d2ab80008c4629380013c6300af0041ad177588002dc8af27c000bb45716c0003a6294a40000a11415700024d89c2640013c44dd4c00082a25a9f002c4311f5980002688f2cc012c6c471740003a2232bf0007591145a000e2d889afc00915443d7a000086216bd0002c31095f800066882a8c00145c4017a0178be1409f0003650885900089f841ab00018b4209680021ae102ab00038306f5b0006ae837ac40494cc10d5e000ee2084ab0005f303d4f81610981e2d801744c0e9440033fe068aa042785033598035ec804ab802555430610000002192b80000950a13c00006f8488c000081c2645000001a102180000a70a10400001f854640001b742a27000167a1513000e81710084031fc787034000057c2a18004001e1a0b8001a670f0580067398782a00041443614000dcfe150900207bd0c0440149dc8581c000013c2a0d0000a7a130600001a90a82c01867586010009deb43206000024a1502800008d0880403f7df854000c3ff,0x527b0058481dc728024840bb32400ed2009f6e004e10010150018880443d8003c40600,0x284090077480741b8033a40202,0x10a0402df20006ca0156101977b009988000948044c40403,0x4008064c40106,0x53e806cc40109,0x5ebb00f94800c608073c40210,0xd37011748002fb8084c4021a,0x2be5013788019c58094c4021b,0x5a5405dc2009fbe02d31000dc70159880081f80a4c4041c,0x15d6d64aa40121,0x1155d64ac40123,0x30780c4240125,0x22080cc440127,0x3f680d3c4012d,0x1dacd63ac40139,0x483d4aa84013a,0xeb180dbc4013d,0x26ca80e3a4013f,0x3d980ec440140,0xe3c4dae2840152,0x12dfb5c5480002fd632a40253,0x830fb2a4880c13e80f4a40255,0x166fd952a40156,0x115d632c40157,0x8bfb58cb100666daf75886c452d942c40358,0xe7af75080028880fca40259,0x2b1b5c4c80075dd7bae4025e,0xcdeb6b8a1001459b2b588070c6d602a40361,0x4ddb284c8006e0d62aa40262,0x7bdad954802c6bd52ac4005b5ea75620026cf58ea9000719a954c8045bbd472c40667,0x10996b2962000b3b52ca90013ebac050803bc0d462a4046b,0xc43790b900351db9360800930d96ae4036d,0xec77aa45c8102e6d822c40273,0x10f68103c40193,0x643a810d6401ac,0xc8ff0239480000c81134402ad,0x4e7a81238401b0,0x139ea8123c401b1]
def Zbu:List Term:=decodeTerms [0x58f786ae000359bc25b0001d1dd8a900052eeead6e00002f6f4ad0022ebb6052800004d73aa4000006b59220000074a896003ebda5052000106d22a9c0004de91564000457482aa000f79a3e4a8000d8d1f2a40011168cd6200026f0549900000f83b57800000c1cacc0000060e56200000304c9f00001182656800004c092d80004ddf813e00000efe4a50000017d34e800052be02d000002dec16a001022f4cb60001d378a4a000002bb3ab0000b6552962000a9e984ae0044cb4a0578005ffa65ad400140d32d460005f695ea900054f47956801132a2ba9800046520d480006aa904b3000cbf48155800467a382a40045451bd62000d068d4af002255465578003199d82d400075cec14800012a738af0000013ac5b001b219d32d8001944e9948001fd66668a000019363570000079b12c8000054d856e0000026c2aa000001360530002819aea9800335cd71620016766b6b7000bd134b520003109a5a68003644d2d52006c2e692b600001f3464e8002f59a2ac40005b4d055600367e680b500024934049802d7d99728c000b64ba95200000a632a10000273185b00003e98a23400081cc51580031fa5faac0003ed2f85100045297ba7400018cbdd46018ec65c0aa00016d2a053800001968acc000024b415400000659eb40000092cf548000089672d0003a8cacd6a00707a55eb1000b5f2a553000094940a8c00010c7c96e0000523e4ae002a7f1f0590009b78ee2d800018475142004196392b70001d31c95280000d8d4ad4002e0c6a1320000de34c8d000daf1935480007b8c521c016aac6016c00026a300ac00e30b17759800ae08af2bc00598c5756c006232296a400086f1195d800bfd88baf4000b5c415240012fe2009e0000011155e0000008892f8014aa443d7a00cb7e1e4a6000aa90c150800000847acc0031fc2295c0003ae0f2a60006330795a8001e583a2bc00000c2216201bb1e106ac0000690655b800818814ad800051c0d14806ba8e173980000250aad4000dfa85568000009428b3000ac6e165880000150a2c00031ab85d5e001a8242a68001de061556800245f0a2b000000f84d48000001c2ca3000000e125100016c10a284000a6085940000018c2c9f000001e154c00000110aa5c0005b386d14007c7e42c89001867a1644002e0b90da180012db85508006cb643083000557616070000f930b2080040478590209bff,0x2d5a62ece1000ae7175708599168a2ba40300,0x2b048a33a40101,0x1651e8a3c640102,0x1ec71499480506c8a43640203,0xdff8a53a40105,0x527714c748004e48a5b840206,0x42d38a6cc40109,0x2ae7914f98801e1f8a73a4020f,0x2618a2eee900bc05151948007318a83840310,0x408f8a93840119,0x11a988a9cc40124,0xb9358aa3c4012b,0x6389ac75881cd148aad040239,0x16518ab4a40140,0x7cb6ca1220090575eca100a1b3ac85480d29c8abc840452,0x141fd7baa4005536b216200b48358eb10002e11596c8017428ac4840553,0x106d6ca14200188358ca100906d15b9080806b8ad3640458,0x21fd7baa40037febd96200868f58eb100216bac6548028b4dae2a40559,0xae08ae3c40161,0x17358aa1000057af4448004228aeba40363,0x13bfa9b58801d2dd4aac40614feb0d62054d2f522b10020a315fb48030418af4c40667,0x5717dc9b241e3206cb5720715137f6c1011c6bb635c80a6c28b0404056d,0xa14fc4b5880002ff20ac40009bf0696200665b7d2b100000bdd05880003edd5ac400039ef6162001e962f0f100204d166948034358b2b6400702c592620391b62c6f1001209162988000908b0b840e72,0x147db8f0c1004ed3c0050800906db32c4002146cc96203430b654b9004175e7164803a5de842e401d9073f1520150122f34101f9e1168a48017928b3c040b73,0x2e0c8b4c040174,0x5ff1e54200142f608a900bca9b66608018dedfdac400d426cc962001717ce2b900647bd0858803a8ee802e400e5b73f972007d2b7a0a900692916b8080175d8b54c40c7d,0x441b6eab9005511c6d5c80003de192440014bf0c5720029e37fca1000931b055c800245e17aa400b36efe97202b2bb6c8c100fc0db0158810c95e993040f63873fd8200ec2a2dd09001fc716d7c802e348b64440f7f,0xfa075f8b900493dc94548000008b7c640381,0x5398b83a40182,0x6b09a8b8ca4018f,0xb118b93640192,0x7b838b9b6401a9,0x4ef17e908008f78ba46402ad,0xe182c4001d7ec116200000385ea9001687c2c54804283db2ac40326beccd7201f2f3600b1000b2dd096080002ae7fae4025ff73f142002c63532a900000517b988000028bd5040d7e,0x1b83c94508034708be3e40288,0x2bea8bec8401a8,0x215ad7bac4012c,0x278ed47aa4012d,0x1e3d7bac4012e,0x2ab63650a9000445af74c805791dae2840355,0x263af754800068d63ac40256,0xc675eeb1000d4dac75080077fd63284035a,0x737af658800073d63264025b,0x17d942c4015c,0xcd63a840160,0x13717efe982009bdf7f0b1000adfb5c44813ce3d602a4046b,0x12373215200203b60ea900379db005c801a6ad7a2640475,0xa7602a10009ffad254803a7dd47a840376,0xa6399ec100271fbca5c801dc2d803040380,0xaeede5aa40183,0x92fe6428400000ef2d5200001b792b9002b8fac754809ba5d942e40584,0x895b9a58800193d9b2a40285,0x552de5a64004c56f2162004f27788b1001a6bac948800922d47a440586,0x13afebf5420065437f0b9003465a9a5c801942d47a840487,0x45cd61ae401b6,0xd96b0401b7,0x3ac260800000d602c402b8]
def Zbw:List Term:=decodeTerms [0x37d7bc3570007dbde1acc005296ef95a00030374ea90002ebb8554800000d8a2d8000006b2d6a002e0f552b50000efa944f000024d39290000356981160097234a0a40032e3a3e5280062bd1f26400c91e8e56601175f42eb4000001a0933000006ca728c000b9e4c9680001ab2409b0007bf92058800067c8da9000001644d5600002b216b400001190b5500001ec852dc00016641d520000b320cae0000599065600000bc802dc00005e3f14600000b1ee9e00004b8ee5a800034c5ea8800008e1e5640000070f0b7000195874570001fdc3a2d000042e1a96400000f0769f00000b83b56800001c1caac0000c60e562000017070b60000078374a8003bbc1baa400004e099580000030429e00000182141800013bf92b4000e75fc544000032fe0a900002f7ef57000026bf7ab0000105f4d68000016f80ac0000cd79e58800000bce2d0000795e65380000ceea8af00079375055800005baf29c00b93dcb964000052e08ae0000ad6e95a800000b6bacc00008db496c00002ad88af00025f6c456800001b612b0000005b0934000006d82a70000056c049000013b5e28400002daa55a000d72d40b500000555e5a00000faaa2c80000c553d2a000346a80af00005d51558800008a89ac80013554196e000176a0c9d0027d74fc56000000a6badc00006532cfa00110a996b300014b4ca55800049a412880029bd20566001b468a4ac0001034335b0000179d9abc00001cecd460006ea760b600003d3a25780005e9d0ac4003b9ce71660004ee72eb60000013a7548001149d32d800208ce996600629671eb10004b938a518000009b6aa8000004da96c00002e6d0a5004efd333510000009b02ac000174d816400001a6bab6000d5d35c5900006c9a4a50000194d250400057e68ab70009bf345588001009a024c0010accdd6800161e66eab0000f333653800000990ad4000004c854200019e638b4004d8b2ea5480000798c2b4000024c616400008e62cb70000fd3154f00006798a2d400027cc5166000332626a50000033025100005c97ea7000001cbdd5a0039925dcb10019432e05900000296d2c4000014b615800001e5aeb70000912c0538026329502bc00001cb310a0000ce596b30003152b455805efa94dad40077b4a5d52000002520b700000b2795700002193bad800012ca216400003a504b400001128153000000923ab80001148c15a00082e438b500005d1ff5a8000008fd2a4000b047e1680000023d8a100000d1e7560001b08f3ac8000094799640005ea3c4a50000cd1e1568004548f0ac400000c7d15600002e3e6ad0000011f25780001e8f92d8005a7c7b96e0000823dc9b00075f1dd570009798eead4000164775660004d23b8ae00018f1d35600003e8e92b8000a6c7252e008c66380ad0019d71c05a0000188db2b00000046c15e0000be35e9b0000051a25b80003e8cf26400011c67562000d4e332ac00006f198520005628cbadc0000cc6a56c00007a352b40000011a9518000ff8d2a7800023463d620008e6314ab001589181550007808c02d4006dac5dd2800ce2e2eeb300003316d558000018b3ad800004c59d640000062b2ae0000011585980008f8aa29c00013c54d5600012e2a09300107314e5b000ac58a02d80005744dd6800011a23eab00000111e5e00018788e2e80000044657e000ca6216be00006510b4e80019b882adc000bc44153400c546200b6005cdb0e55100000c88a2c8000f244413e00417a21eb5052eb50e05d000008848a7c00002c2415e0000fa118b300006f08c588008e18452d80002141f16e0008ae0f2b4000ecb0775b800495839a8c00058c1856200008a110b2000ea1083520005c5821adc06ec440f16c00c35a052a600b11f02555800352804a7800028428e300005c216580000c3b0ab880039fd85d5e002ab642e68001201e165680044490b2b000393385dc2001c2fc2cdf001dda2175080001210a91c000326850880013cbc2acc000fc9a15658013dbd0da28001701858300001f5c3cc8000c93a154400db6390ea180004b984d8c0011af42cc40000002153f0000ddb0a83000026884c120003e6c28c1000388617600004afb0baf800001985574000690c2a030032fd6173d00000090500400947a8556e112ff,0x1a2f7a28ae905d75f1809880057a8bfb440300,0x5275190948000698c0c640201,0x3053192b8804a9d8c13e40203,0x7c8c1b640104,0x81185888000f08c23a40209,0xb4b6ca1220013035eea900769dac858800a548c34640452,0x37f7650b1002675af75480197f8ad3440358,0x5cb658b1001a0baa558800443de22840400c6a454200023e332e9000079198708011038c3ca40767,0xde5c795c800a43dfdac4016736d95720090af600a901511dafe5881988fe7e2c40030ec675f20002e233919008333168a480007e8c44c40a73,0x5163608b90140b3b6760802d0fdfdac4000df74e54200017f7a499011cb9cfc58805da48d4d040029bc6a2520065ca33ef90021a718aa48003d08c4d040b7e,0x5f8f2b1000de5c3b5c80005de1928401460ece572007ed785cc900066db35548019f6d993040286df4e5820040d7a66c100bb7fcfe60800129dd02c40010aef41620059935acb9005205acb5c8007a98c5c240f7f,0x26a2de5304004856c016200791f5f8b100acf1c9454800b328c65040581,0x7543afd60800db78c6cc40282,0x19dd18f8c8007ad8c736402ac,0xc56346f10244c31a2748005cb8c8ca40302,0x14f8c9d84010c,0x1666d8ca3c4010f,0x8cacc40119,0x5ab8cb384011a,0x78cbc440157,0x5c5ad96ae40669a6fed9203ac6b59cc1009a3db635c806e4d8cd4c4056d,0x9dec7942001d73624b10010abf6c5480090ee712c4000006b9d62000003562b10009d3adf508000148cdda40872,0x7e6db32c400b02ec0162009c735fcb100168fd085c8008558cf404057d,0x277f33d8200c80f5f8b9004861b9a5c801cc58d04e40480,0x79fd18d0ca4018c,0xbd758d23a40110,0x1768d2ba40111,0x2b78d33a4011f,0x8b5ee910005d5ac75880001e8d3c240356,0x5ce3b284c8055ebd7b2c4022a,0x3568d4aae40139,0x4b87720a900418bac858800d4cd63aa40353,0x333d642a40154,0x2758eca15200053f5ee99004821af658801a12dae2a40455,0x235eea10009d9ac74c80166bd632a40359,0x4cd7bac4015a,0x2075b2854800bb5d632a4025b,0x180dae284015c,0xd8bb28588002dfd632a4025d,0x527d63a84015e,0x4eed942c4015f,0x39d63aa40160,0xa45d7caa40161,0x8d942a40162,0x13d7b2c40163,0x158adae264016b,0x2772d67ac40171,0xcc3ccf60800074d7e2e40274,0x35b9afc50801ba6dcd2a40275,0x232ede4aa40358e6ffd7200059366e91001f5bac750805b76d942e40576,0x668b99cc9002951cc8588000a4d80aa40383,0x8f7b0750800a25de42a4003d3ebf13200ab137feb9002a09ac754805ab2d942e40684,0x9266e69620000cb5a689003819aa05c809714d462c40485,0xb9b79ca1001299bc94c8021e5d80aa40021c6bf52202625766eb9005133a9754806d28d942e40786,0x2f47bcb5480013bd80a84008af6bf5220022977fea9010a37a9a5c800723d63a840687,0xd632e401b8]
def Zbv:List Term:=decodeTerms [0x102af6000000814fb00000040a3d800000204fec000001026f6000000812fb0066a,0x1030fd000000817fe80000040bbf400000205bfa00000102cfd000000815fe8066c,0x1036f600000081afb00000040d3d8000002067ec000001032f6000000818fb00677,0x103cf600000081dfb00000040ebd8000002073ec000001038f600000081bfb00678,0x1042f2800000820f94000004103ca00000207fe500000103ef280000081ef940679,0x1048fd000000823fe800000411bf400000208bfa000001044fd000000821fe8067a,0x104efd000000826fe8000004133f4000002097fa00000104afd000000824fe8067b,0x1054f9800000829fcc00000414be60000020a3f3000001050f9800000827fcc067c]
def Zby:List Term:=decodeTerms [0x43ef0d3400344f77cad0007b9bb0560000e4dc2ac4000006c516c000003596b500034baa95a80083ad302cc000b369516c0215b74a0b40006cda5059000059d21a9802040e8f95a001f4347cb10167e1a39598002dcd062d00000867f1420000a33b0ad0007819205580041fc902a40005ce46d68000413200b700004b8f7530003ccc74ac80007661b96c00003b05cad00001d82a55000011c1faa400007e0e13c00024706e9500005f8265a000029c11264000c260856e0000a7038950000397e55a80001cbf02dc000005f1558000006fe6b400052f7f155000483bf7ad0000ea5fbd5200004afb8b50000157ca4980007bbcbab8000265e996800021ef28ac00016d777518000f7ba72d800009dd8d4a00120ad88b50001996c259000155b60adc000505af54800014ed7a9a0000fb6b7570000f4b1bad800021553d5a00007ea9eab00001b4fc51800009a6027c00095d2f16800039a9a2b300020d4cb5580006da64abc00012d1dd5e0002568e6aa00000145757000008a40aac0027251955c0057228a4a40000113b65600006a9da2dc00020cec16c000092760b400003b3ae5a8000319d12d800003ce8568000ebe72eb60022053855600318b9d32d8000164e9956000ece714b400903f377518000029b62cc000074db1620000166d6b70000173675b8000029a9ad80000dccf1680000ba6c6b400002b3625880002f9b0adc0000bcd855600004a6c0b6000025360558001059aeac8001ea4d716c001f0e6b6b700006134a578000899a4ab4002aa4d254400016268c9b000b81341570000c39a0a8c004294cdd54000016642a90000cd31c5a000004987aac0000ecc395c00014a616ae00001f30a53000089979ac8000244c615a0002aa628a90022d13135a8001429812c40000ccbf5280000d65dca70002772e5448008aa97028800001cb5542000026582b50000bb2cc4e800024965ad00001dca6d4e0009e65368d0013d729758800001948aa400001ca416c00002651c9600001128c558000ae945abc00002c9f91400006a4f8ac00002b2785200015893bad800060c9cd5600010e510b200001322a5b00050d91caa400000c7fd4a00000e3fc9c0000051fd548000158fcad800006c7e5680000063d89b0000071ec548000008f52d40000147a95400002a3ce9c0000271e1568000038f0a44000c447d56e0000ce3e4b30007eb1f0590003fe8f7adc0011e47b95e0012623dcab00013f1dd4b00011e8eea7400136c7716a0004b23b8b10018b51d35880085f8e4ab8001334725360071ba380ad0000131b6560000038daab00000d46d55400002e36a990000011b35b8000028d8a84000be46c16c00003a360b300003f1af598000588d129c00004468558001abe33caa00000b19c4f8001818ce2b00000d4661380003d632eae0001db1aa5600013e8d4adc0008a46993800295e34ab60003571a5590005ba8c9ad000103c6396e0013c2314ab002217180568000158b6acc0000445b1660000ca2d8b100005f16b578000028b52d800000459d2e0005222ceb500008d166590000838acab80003e455554003cae2aab10000131534d8000068a727400278c4cd5400007a282aa0000451404f00014889c2840079cc4dd6800039623eb300004b11e5900005288eaf8000dc447174000d4e232bd0004871185900021688baf400183442d6c000d26216b500000110a5e000000884af800719441d6200001a20aba00027f1005f00de5f872ac80016c44557a0000c6228990000dd11357006d8c8882dc01088443d6a0001d221ebb00985b10e5f0007ee87eac80029843e16a045b221c0aa0000330c75a000001848a840001ac2415c00004e120ac00000908e530004ff8452b80001741f9560004260f2ad0000a30775b000142839abc00e6c415d5c000cbe0deb6006f3b0655980016f821a7c0272e40f14c0013be0569d022c190295b001640812a6c04665c0255c000562127180057ed0b4000002f985160000017c24e2000048e113400050590b2b4000a898595800219942ee100102e6156f800612b0b28400022e841f600003bc2c9f0000ef2146b80002030ab5400010085532000000c2246000191e15690001dcd09be8002ed68548800008042a3c00000221e1100000450c324004a998643000853f430880032352187801daa130f21801aa438698c0009c0c2a0c00000ca1076800423f0bafc001ade85406001ed1c2c7a0005c5615738000b150a004000a3484c00120ff,0x21cb68c04c40100,0x2863211900082b1ab94802dac8d53a40301,0x6b3d1b398801e6c8d64e40203,0x13c68a93a40119,0xdd11c26c80001c8d6b44021b,0x11a8d73640135,0x27b1ac7588000888ac4a40253,0x17d075eeb1006cb9af658804b808ad3440358,0xccf650a9000009af748800cec8d7b44035d,0x21cce54800020e7fa240346e6a456200023a372e90000b71997080016d8d83640667,0x543ea2ac4002baf1f162001cff63eb100021bd3858800117e38ac40023cec4962000437a6aa900022fc6c54800cb8d87a840027afdb1420003ef9c4a104fdfb1bc90803bc98b2ba40d72,0x5b5c7954800caedfdac4002d56d9562029693600b9003fcdafe5080abb0e7e2a4004a64711e20081ae33af900098f19c988005d08c45240a73,0xde8d802e400c036bf96200031b764b1000291d0050801f658cf4040043e46fa62007e8a2d709003a2d16aa08009ac8d8cc4097d,0x11576c116200820f6ceb90057e1bfb588004abd7f2840167574e57200410ba00b90003ffbd554800544de9ac4013bef3f15200c41a37ef9001d8517a98801c998c55240c7e,0x11bfe1eae4002d0f0ed52004a0b864b10006d5c305c800004d82ac401bd4efed7200f947664c1002e03b015c801601e9cac401249f4cd72014a039fcc1000095acb44800d908c5c040d7f,0x2f56e6734402fd06bf17200cdef928a9005323b9a5c8013d28b7ca40581,0x144bb864c9000f4d1c0788002e88d93c40382,0x10b518f8880008c8c736402ac,0x4578da3a40107,0x4228dad840108,0x16e8db484010c,0x228178dbcc4010f,0x4fb78cb3a4011a,0x8dc4640163,0x2325bfb6481d03c8dd404026d,0x130dacf5080b5488ddbe40271,0x3c5de42a4012ceebf14200843b734a9004f7db365c8009de8dece40575,0x8f2a88d0ca4018c,0xd49a8e0ba40110,0x227d8e1bc4011c,0x2b48e2c8401ad,0x16b53b2854800b27d7b284022a,0x375d942a40134,0x12dad7bac4013b,0x12a07b2854800ed9d642640252,0x141d942440154,0x446db284c8004a3d7b2a40255,0x2c7b285080048fd63ac40256,0x1d5d602840157,0x14fdb5c508001e1d632a40259,0x29af750800167d63a84025a,0x37b5c408002c3d632a4025b,0x764dae2c4015c,0x5c3d942a4015e,0x57d942640160,0x125f5f2a9004305ac7588001f1d622a40361,0x34d942640162,0x5adebdd72000f8f7f4b900387fb645c805ac3dae284046b,0xa57ccf5c80002cd7e2240274,0x16c0552000b1b5fa9900d4c1bff5c800bfbd63a840476,0x3a2f99eb90042e9b9a5c8003ced953040380,0xd4c3bca608013ced63aa40283,0x8d4de5a8400025ec052200234b78899000c07bff548011c7d942e40584,0x457ec05620000f75f8a9001865c94588002d7dcd2c40485,0x8369b0658800374d80a8400801ebf532026e2f66eb90030a5a97548014a6d942a40686,0x1447796a90052a1afd4c806499dff3240050d6a8162023c637f0c1003ce1a9754800432d63a440787,0x477d6132401b6]
def Zbx:List Term:=decodeTerms [0x105af600000082cfb0000004163d80000020afec000001056f600000082afb0066a,0x1060fd00000082ffe800000417bf40000020bbfa00000105cfd00000082dfe8066c,0x1066f6000000832fb0000004193d80000020c7ec000001062f6000000830fb00677,0x106cf6000000835fb00000041abd80000020d3ec000001068f6000000833fb00678,0x1072f2800000838f940000041c3ca0000020dfe500000106ef2800000836f940679,0x1078fd00000083bfe80000041dbf40000020ebfa000001074fd000000839fe8067a,0x107efd00000083efe80000041f3f40000020f7fa00000107afd00000083cfe8067b,0x1084f9800000841fcc00000420be6000002103f3000001080f980000083ffcc067c]
def Zc0:List Term:=decodeTerms [0x27896a600004dc39598000e7de1a58002a36f0d5600285377ca50000f5bb05a000035dc22bc000306aa5680001e7542b3000005a9c46800003d4e2a8000036a39360000e350a8a000013a77510000d3d3026c00026e9595200464b4a8b6007e69a505a000f25d21aac0028669094c000f7747c9d003cc7a3e58803d41d1cacc0007ce7894c002d233aab10000099525b800003ca929400173648146003ab7240b100007d90559000052c802bc00024e3a56c000367178aa00196986e5b000016c172940000b60a94400022b07eb100027183b5a80006bc1c2d800073e0e16400108306ead0000398224880001fc10abc0002a608556000113038ad0007e58095a80002cbf2ab40002cdf816e000002f8aac0005c77f255800024bf8a68000395fbd5e00036afdeb40000037ee49800062bec2bc000275f4d62000006f2e6e00000177c55800061bd629800033de514a0005d6eee8b00000175355000300ba72d8000d1dd756e0003fae96b200003974652800002ba0a8800004dc6d6c000002daeab0000c36c44f8002efb622b400050daf152000256d40b50000476a05580002fb40a44001f4d3dd6e0003ae980b700039d4bc56000128a68aac00094532958000002970af0002e74b8588000a3a57aa40000dd2954c0003aa8eeb700073947359000000a2bab8001ad52096400009a8e0a9003a7f4655b000361a32aac0b25bd1496800003e76cb40000033b54a0000019da2bc0000a4ec15e0000167609b0000413a14c8003249cbad800e1fce1568000aa6758b60000413a75880092d9d32d8007a9ce956e000ad671ead00d5b13775d8000009b6a9000000cd814a00199a6b8b20015af3495a0001159a4ac80015e4d15620003ba680b60007d134056000fe199bad000271ccdd62000026640a700017d2f35100003698d2d00021b4c555c00001e628b6000001314488005e7989ad40000ecc09440031425eeab0025732e05900000196c290000114b553200002e582b500002d2c04b80016a95e2d0000004ad15600073a52ea900003d2884d00004a9412c800066ca055600015a4deb60045b92525b000027922ad400771c8255a0000123feb50000011fe558000028ff2c80004647e56e00000a3f2ac0004a71f85a0000028f3a700002a479d6600014e3cca90002cb1e15a8001658f02dc00056c7395c0003b238a9400000d1f3588000e38f72dc00164c7b966000eea3baae0009d51dd5a8000d78ea2640015b474d4a00076a380ad0010031c05a0000088db2940000246d96800000236aaa0000051b55880008c8d82d80000146c15600094e35eb300001519e558000548cf2c800029c6715e000596330b40000b3197530004df8c2ad40010645f13600010e354a40000d51a95b8000388d4ab400008c6953c0000e231eb5001c2d18a578000458c5250007a146055400232a300a500000916d598000008b62a40000145ad6e0002322ceb5000005167550002538b32c8000054555540001522aab10000a7153570001658a7acc0002cc5394a0003be2669a0008d711f5d80000088f2f00007344797400044223abe00004311c5500000088cafc0010244656a00003a2307a00028f1175a800497885af800218442d7a000002212be0000c1107590000b9883a840026944157400931a200be009ec30e55500091488aad402aa4c4416e003f0e21ebd0014d110f59001ffd8872b8001af43a5760000ba120b500000908f598000018462a800005c22d3e00054e114a60000b507e5180000e83e2bc000db41e54a0006020f0b40003cf077570002ca839acc00c76c15d5c009f56100b600010507054800034837adc00491c19536000c4a086a7000bdf0405b0169c381e2d80002840c13600102a060b201173b0295700b3a2812acc002dc40253c0012761471800000508c8c00016985244000393c2b000000d3e169000024c10b2c0000288851c400037ac28680003b5e1656800144d0aab00013b185a3e00100742edf000028a157e00010110a284004e67855f600004942a9f000092a126b80000990a354003c0a85532000d01c2847000001a1423000003508b480000568408800000042a90000079a151580011330b0600012d68721000108942b07000018e17440001a170b41400896986a0801638bc34ee007409e194200619bf0c40c00237485d8000000841cbe00007e61301800c3050b9e800015284c0211bff,0x3008c2c840109,0x18be31b79480b8908a7cc4020f,0xbb8ac4a40153,0x14c3650b10013edac0508000098d7a44035d,0x8a5d962c4000e8ed8d520090bf6c2b10058b7a915480000b8d83240567,0x42706e4d9200099f6c6b902daab1ba84801ea38e33c4046d,0x577ea2ac4002d5f1f16200105f896b1000039b1f4c800011e9c2440002471c542000353624a900045fd3558800244e362c401cae6c3d62001f6fed8a10052f31bc808092a28b2ba40d72,0x727bfb5480131cd7f2c401809c736820031122d6f900471516aa08005378d8cc4067d,0x9447608b100298fb675880137bdfdac4009ef74e56200527fa00b9000267bd354803fb1e7e2c4004d945ee5200ee762f5490007b31ce888006688c55040b7e,0x112870f5820014b7876b900154bb415c8004e4e32ae40025f70c182001c9b66cb9001af3b045c8006dcdb2aa401fc56cc9820003a3602b900127fb305c8076d0d7b30401c07f4e58200055fa00a10035ada8f588006158b6bc4107f,0xbbdbbca608017c5d803040041febf16201bab3928b1002ee316f948002858c65040681,0x47ebb0160800a018d93c40282,0x2b311d4788021718c7c8402ac,0x12d38e3d840100,0x24d8c84640101,0x1201a8d9cc40103,0x3818e43a40108,0x43f8e4ba4010c,0x4b968bbb640110,0x3bd8cb364011a,0x7598e53c4011c,0xee28d73840131,0x906d942a4026b9ebdd620000775ec710001c3ac64c80b76a8e5d640558,0x25758ddba40171,0x1e7bb045c80467bd9aae4002d2efed520037b3600990068e9afe54802111e9d30401252742582029f339f8b1002caf19d848013ac8e64040a73,0x329bcb4c802459d7ea84001f26fe142017843534b900135fac7548018748e7be40687,0x8bc4e8d0ca4018c,0x21968e83c40192,0x8678e8ca4019c,0x3018e9464019d,0x1028e9b2401a8,0xa888eabc4011b,0xad7d942a4012a,0x211d7b2c4012d,0x1be9db285480037ed642440252,0x9f4d942a40154,0x20dcb650a9001f3faf658800680d632a40355,0xdd7b2a40156,0x307d942a40157,0x156fac758800aa6d632c40259,0x91cd7baa4015b,0x253b2858800b1bd63a84025e,0x43e35f2a900355dac758800d0ed622e40361,0x373af75880036ad62ac40262,0xb0ddb645c801d37dae264026b,0x881bc9548039c8d802e40274,0x55d732162006e07790a9002487afc508037ffdcd2a40475,0xc1eebf5420120677feb90009e3b3150801f00d4d2e40476,0x2f4b99ec1007cf7bca608001c3dcd2a40380,0x119ac848800087d471c40283,0x1c36f2d420034b35f8a10002d3bff50801487d63aa40484,0x1939d9b3040185,0x24fef394200178b60cb1003df7b01548005f7d7ea8401560ecdd62006f8b662b1001f77a9754807da3d942e40886,0x1763d47aa40188]
def Zbz:List Term:=decodeTerms [0x108af6000000844fb0000004223d800000210fec000001086f6000000842fb0066a,0x1090fd000000847fe800000423bf400000211bfa00000108cfd000000845fe8066c,0x1096f600000084afb0000004253d8000002127ec000001092f6000000848fb00677,0x109cf600000084dfb000000426bd8000002133ec000001098f600000084bfb00678,0x10a2f2800000850f94000004283ca00000213fe500000109ef280000084ef940679,0x10a8fd000000853fe800000429bf400000214bfa0000010a4fd000000851fe8067a,0x10aefd000000856fe80000042b3f4000002157fa0000010aafd000000854fe8067b,0x10b4f9800000859fcc0000042cbe6000002163f30000010b0f9800000857fcc067c]
def Zc2:List Term:=decodeTerms [0x3872ab002d85bc3598004d7ddf2b400062eec1680003b7708b7000001b145b000020d54a90000006a656a001017528af000691a605580097fd2a2d80035f69414800065f486ae00150ba4359800703d212d80069468f95a001dbf412b6000c93920558009c7c902a400007e4295800005b20ab60002998fc5580000bc7bab800004e3b96c00000f1d2ae0000af8d354800016c5e2a80003e6295580000830e6ac0007e186a59000826c32ad00000061056a0001bb05cb500000d82a57000022c1528800006e05d6c0013b701c9d0005dd83b57800472c1dad4002fc60dd6600051f03aaa00008f7e759800011bf32c80003b5f956a000082fc0a70000197ce5b00141ebe2ab000293dfc9560006cefe2aa0000017ef5b000014bf7a30000c85e5d5c000002ef8ab00064d78f56800000ba9ac8000645d394c0000baeb8ae0005057465a000074b84a90000005b6154000002d88670003376c452800003b60a9c00007db055400001ed6eb600000d6b34d0002d5b502d400314da056200103ec38b4000c535ee5a800111ac729400043d4dd6c0000b6a14b700000750a5a0002a3a80ac40000353f1180021169eeaf0007974e953000000a6c2d000002d35d6e00043a9aab100001d4d35b80000da63ad00000053196200000a98ab50015854c25b00001ca5eaa40032ad2f1680000da9969b000a794ca5a0001cda5c2dc0011bd2d1560000029229700000948c59800159a45adc0000351f9540038a68f2b50000514785600009ca3bab8000a5d1cd4400086a8aea60002b34824d000048a402d80014151ad620002d68ca9601697f4525a0000269db2b0000004ed54a0001ce76aab00000f3b0570000579d12bc00011ce894c0006f273cb200002939d508007aa9ce2cc00163cdf1360077ae74cb60130333775d8000029b6ac800006cdad6e0000666d4a9000001367570000099b3aac00009cd99620000166caa40000453575b0000039a9a7c00e84cd4d6600020e6c0b200032935c59000bc79adadc00069cd2966000f5a692aa0009a93405b00072e99bad000817ccdd64001b2665cab0000333215880000198f2d40002ecc714800005a61eb300003130e5a80001d985298007314c29620000325e69a0001433175680008298baac000024c592e000e4a626ad0008ef2fd5d80025997baa40035a4b955200072a5c8b600072b2e05100001896dac400075cb55620000265a6b20000012c65480001e962ad40000ccb296e0001ea55eb10009032a55980009b9472d80000b49f16e00077a4ee9e0000d12574f0000009442a800006ca054c00017e4d6a90000812665180000b9242d80002449095c00001e466b60001152335980028f91fac400478c8e5620000063fcb50000131fe558000168ff2a40001047f5620000523f2af00000d1f94a00003f8fc2b00005347dd6e00000a3d8910000391eb5b8000eb8f3aac00e8647956800078e3c2b500023b1e1548000738e2ab000001c7d93200001a3e4960003971f1510004f78f82c8000bc47bd5e00006a3dc8f0000c31dd5a80006a8ee2d8000a0c7616c0019363a8a90004b31d35a000aeb8e52ac006fc47016800373e376b50000031b55a0000128daac800015c6d15e00004e366af00007b1b05b00002b8d826c000abc6bd660000a2344b70000071a24f0002148cf2c80000446713800007e3329c0000011982e0000308d4ad80007746a5560002be34cb50008bb1a65a0000008ca1ac000c3c63d5c00016a314a30005571814d0000008b628c0000245b14200001a2d69600006916a5b0000058b3ab800012459d680002222ccb200005b159570000408acad4001394555620001da2a6b700005314f518004b08a72d800139c5714c00122a296ac0013b511f5d80000288f2ec000f24479740001ba23aae00095311c5d00001588caf800c6bc461740002a622ebd0011c310b5f000106885ab40001844297800002a212b700162f10754800383882afc01f4544157400559a200b60014810ee5e0016d488aaf400ab5c4416e00252e21ebf00027910f590035658872f800442c3e13a00000a120af0000ab090568000968482d000015c23166002052114b600003507c5380001f83e290002e241dd6e000dce0e6b30000010865a80002e840a3c00328c20566005fc2100b600004f070548001d2832ab80036dc10d6e001942080b602715903c570002de8182a8007eac0a52c0295b204ab3006a010bb9000004a852480004ce42ae300004aa15918002f070b2c0000456855c40011d042eaf00137c2173400002630b2b000045384dbe00029a42afc000c8421750800350f0b3ec0001878593e000e9e428cf0000aba144680000010fbcc00045587214000095430c900b2d7e1d960022c410c8600002758611000b0d64330501392d21c77002a27f0c2100000568418400004b4232a007c54a1881800194d0ab000002108517c00026f42b0200042761501800f4790b9e80011348540213fff,0x2323190908002f38eb4c40201,0x3c0946ce62001b5a3c53100b063192b88170468a43e40403,0x2ec8a63a40106,0x2c86d1b7988102498a7cc4020f,0x21a4795d200708a2eed10004751d7988024d38a8ca40410,0x1ba18a93a40119,0x24b35eca9000a63ac6508096e28ec4640355,0x1053650a9004113ac054800a728d7b64035d,0x26c6cb16200032f6c2a1000d7b1ec948009f38d83c40467,0xcf3db936481c9a48e3424026d,0x55dd4554800545d8fac40005474e1520004538e2a90002d5b125880004ae9aa64000cf71b16200007b61e69000099ce35080061edf2284005ad6b7d420b86b23792100e68d1d99880061e8b2b040e72,0x6165b045c800e68d9aae40091aed9562005b27600a10015ffafe5880068de9d2c40067974e552007a5a3db0100065319d7c8008428ed4040a73,0xdf70c162004fff60ab9000153b6540801b60d9930401246ecc1720010db654b100b2cfd3960800c9ce802e4000a347be72003ab63dd39000f1b1dc9c8009f18edc040c7f,0x467dbca60801ae5d802e4008c2725152000b6a2df11003dbf18ca0802fde8eece40681,0x2105b928b90000b31df888002948ef4c40382,0x6051d46c801a7e8c7c8402ac,0x8fe18f04c40100,0x288f0ca40102,0x6778da3a40107,0x888f1c840109,0x1db8f23c4010a,0x260f8f3484011a,0x68f3b24011c,0x49b58f43c40124,0x61b8d73a40131,0xc231ac75880c6528f4be40239,0x1317ac75480069c8f53840253,0x143735eea9005fbdaf6548149ff8f5ca40358,0x29188ddba40171,0x189bde52e4004a0ef2152007d6b5f899002e31b9a54800fb28dece40575,0x135c0b588004ffdb52c4002d4efed6200488f5fca900065bd095c8023238e6ce4067d,0xe2d872c40001f70cd62005b67608b100001dc2f60801038db3ac4001d1ec01720005577d0a9000b21d005c800001dd0284014bcf3f15200038e37ed1000a5b17aa48000b48e74440d7e,0x81debf54200679f7f0b1001e37ac754802e8a8e7be40487,0xf48d8d0c44018c,0x10c8e83640192,0xb388e9bc401a8,0x1bf8f836401ad,0x821d94284012a,0xa68d472a4012d,0xcb7fd942a40152,0x4fad63ac40156,0x88d63ac40157,0x123d632840159,0xa3fd942a4015b,0x1a0d942a4015c,0x144b650a9004787ac754802d81d602a4035e,0x1fdd942c4015f,0x28135f29900286dac758802087d622c40361,0x56ad942a40162,0x85d942a40163,0x61cfbfa5c80af10dae2a4026b,0x13eedb0060801eefdcd2e40274,0x999d80aa401993ebf54200126b7fea9007181a9a5c80060bd4ba840576,0x5fe67ae4000dbef2942000ac3600a90023adafc5c800ab4dcd2e40580,0x260760eb1000e9db9a54801f4ad642840383,0x2063b0758800c23de2284001e96bf1220046bb7feb9003829ac754803067d942e40684,0x1359bce5480007cde5a8400f5e6c0552013ac366eb90004bda9744800820d942640686,0xb27d7eaa40188,0x59ad6130401b6]
def Zc1:List Term:=decodeTerms [0x10baf600000085cfb00000042e3d800000216fec0000010b6f600000085afb0066a,0x10c0fd00000085ffe80000042fbf400000217bfa0000010bcfd00000085dfe8066c,0x10c6f6000000862fb0000004313d8000002187ec0000010c2f6000000860fb00677,0x10ccf6000000865fb000000432bd8000002193ec0000010c8f6000000863fb00678,0x10d2f2800000868f94000004343ca00000219fe50000010cef2800000866f940679,0x10d8fd00000086bfe800000435bf40000021abfa0000010d4fd000000869fe8067a,0x10defd00000086efe8000004373f40000021b7fa0000010dafd00000086cfe8067b,0x10e4f9800000871fcc00000438be60000021c3f30000010e0f980000086ffcc067c]
def Zc4:List Term:=decodeTerms [0x1c3959800000e012d0001786f0d560030bf77cad000015bb05a000875dd3ac4000826e116e000f6b6c0ad000001b145b000000d65ad40003c6aa56800001355293000819a945b000353d302ac0000b695d5a00106349c9b0009cfa5654800227d2a2dc004376941480005df4a0b2000305a45578000bdd22aa800016690544005e1b486b3000d87a425700021bd1f254007e668e5560008f7466b100006fa0e560005a3ce82bc0003ae48116005773240b100048391b5b800063c852b000047e4156c0009f71f8b30000018ee4f00015fc74ad80000ee295380002e70f0b100009787356000178c3526800083e1952800000708e9400002f84759800001c2328800004610d62000003080af0000878355900001ac1aac40005b60c1580006eb05cb600005182a5b0002b9c1da9c00129e0ed5a0008b7070b60001bf8094e800000bffad0000035ff96800005eff8ac0000097f95a800000bfc2d0000005fdd3e00005afd8ab0000357ec58800002bf52b4000085fa96400003efccb200003d7e5560000a5bf0aa4000185f396a0003f6f8aac0001657f256800e27bf92cc00116dfbd6800018ef80a200005f7a25b8002f2bcf2c8005675df156000006f288d0000037594680000fbac2cc0000edd4d14000002e9eab0024f574e5b000009baea8c00016dd2d52000006e8c9b00001f74157000053ba02b8002605ca55600005ee26aa00000b6d34e0000cbb65adc003395b116a000002d82a200008b6bd550000a7b5dad800066dab96c000272d4ab50009656a05a800784b1bad8000bc58bd62000122c54b700074961c5a000017aaf2ac0000bd5715600001aaa89200007154f568000faa8aac400039d4295800001aa0a960014f14fc59801b11a7badc0000053b94c0000a69b4b70000054da54800002a6c2b000001534d6e00000a98eb400008d4c148800002a5ea040010152f148000b4e996b30006594975480003da472d800051d22d5e0000068fca200000f47c5b800967a3cab40004ed1e168003bd28eeb600006b4744f8000dfa40acc0048351956c00026a8ca9b004aaf452520000cc9daacc000454ed15e0009a6766b300006d3b1588000c99d7acc0009b4e896e0000e6744a60000c939d548014e99ce2cc0033ace5d6e00049670a9400367937c55800b109d32b800170ce99580000467148c0000013674e80000c9aaaa8000004d4d6600010e678b40000db3605900081e9adadc0049ccd6d6a000092694b40014f33495900192c9a22d801996ccdd6800002a66e72003fcf33758800003990ad0000004c816e00000661eab00006130b5b800044979aa8000284c5d3a0001da62eab00001b31657800bb7989ad40005fcc493a0007f6624b4000535302558003379812c8000ff4bf53800b7ee5eeb300072b2e5588003749702c80000c4b555200000258cb10000152c057800000965a340000ecb255e0005c255eac00059d2a555800001947aac0000149f16e00003a504a20001b9281518009b3937adc00042c9ad44000002490ad0000012475700004c922ab400000c9092c0000c646aa90000f322a5b00022d91faa40000748e4f20009a643aaa00004521c428000038fcad800006c7e5680000423f0b400001f1f7578000288f3ac800002c799540000123c4950000b11e15a8000a38f0ac400003c7d95200005e3e4a600119d1f15500004f8f72dc0029ac7755c0001323b8b500060d1d3528001eb8e522c00c07c70168000656376ad00000d1b3598000068d82b40000346c14600000a35e9b0000051a3550000048cf28c0000346755200000a338b40000a51995600001a8cc2900000c465d3e000a922f8ab00063d1a9598000388d32300007dc651340000fa31e9d00024118f50801a528c52bc003e4c5dd620000022d8b400000116c490000058b5ad80004645a9620000122ceae0000351675600003b8b32c80000f45655c0000ae2b0b40001151535b8001bd8a72b800067c581680001222baab0000a314b520005b088facc00000447978000cee23cba0003ab11d5b0003d588e2c800000c4657e002a46230aa00120910b5f000c13885af40000044297600000a212be00156d1075900000f883a0404086c415740345b6200be008b010ee5e0015ab88aaf402a4644397c001b7a1fab20011150e05500002f848ad800005c2416e00043a120ad0000c90905200005e847acc000004231160000161169f0000c707c5780012a83e2d000252c1e55a001b6a0eeb70005c30814d8014618402d800014c1c1420000060de87000101065530002f08202d8070ea40f15c00085e060b2009c1b02957001200812a8c00090c2ab4000084a127180000010ac8c000295856a800096742cb000000261671000073f0aabc002ee285cd00004fe42cac0000052106f80002730abf0001ad585d420000f7c2d4f00006d2164f80036970ab5c00056d86de200bb5dc3b2c002b93e190c000d2b10c41c0005bd85510024af3c35050024fee197700b1f430d2100000c084d8400000f426ed002031e179e80007d90980c001a3485402146ff,0x5cfb1e0908008d68c04c40200,0x7d0b19094800a3d8eb4a40201,0xb64b636731009fd3192b881e6b78a43e40303,0x2043a36f210027fb1f1948111538a7cc4030f,0x1541c7e26200a55a2eed10018df1d7988025f58a8cc40410,0x9c8a93840119,0xc1c9b28508008be8f93440252,0x4ff8d7b44015d,0x4bd962c4009706d8552011993522b10025551fb988001078f9d840567,0x11d9b93588075b08e33e4026d,0x264f5156200000395cb100011db1e50800093e9c2a4000dc71c562000043a6a8900014fc6c54801dc0d87aa400080f37d220149823790900cb3f1f4b8801b4b8b2b440c72,0xc1dd6a5c800054dedaa4000066a9d520075b239b3900234b16aa0800c0f8fac04067d,0x172de1eb04000166d056200a35f802b100106dc306080247ed82ae400ff16d957200388b5fcb1000efdb2a58804f37e9cb040064af40182000d1b9f8a10058e1a99548008908f7d0401061c7f222000cfa3b9310006b91db808009da8c5c24117f,0x91a1bca608009aed802e40037af25132000447734b900028516f88800bd38c65040681,0x1a7f6c0582002fdb928b10005991c06c8012cf8ef4c40482,0x4bab8fb56401a9,0x465b1d4788010568c7c8402ac,0x6388fbda40107,0xbb68e43c40108,0x1f71fd68800c188cb384021a,0x4218fcca4011b,0xba98fd4c4011c,0x66a68f43c40124,0xb5af8f4be40139,0xc1d3650a1003041af75481185a8f5ca40358,0x53bf8ddbc40171,0x93d7608b1001409bfb54800469d7f244005c4f4e57200ad1a3daf9003e0719d848003718e63c40773,0x99c3054800030d9b26401af56c117200b40f6cec1000c87bfb54800ef1d7f2c4005b26fa192002ba3a72b1000039ba35080028ed6d2a401ef673f15200653e37ef900086117a9c8000578e73e40e7e,0xc98d7ea84004047011a200e0bb7fcc9006615a9a5c8010948e7bc40587,0x73d9d8d0ca4018c,0x3fb58e83c40192,0x36f717d908019178e9bc402a8,0x1ec8bf40401ad,0x41bb5f58802cabd63ac40253,0x1ba2d63ac40154,0xff5f650a1000a85af6548003aad632840355,0xa3d632840156,0x44d7bac40157,0x3617650a9001683ac7548012c2d632c40359,0x2275eeb1000c6faf654800ce3d63ac4035a,0x7dad942c4015c,0x2edac74480258ed60284025e,0x15ad7b2a4015f,0x51d942440160,0x601f5f2a1002f9fac7588015ffd622a40361,0xe27654b1000f85b285480037ed62ac40362,0x33b7f4c1003063bf854803754dae284036b,0x33f33d42005a2f60cc90029bdb0054800498dcd2c40474,0x11fcde52c4000466f213200336f5f899002a27c9e64800071dcd1e40575,0x87d80a6400899ebf532000d8b7fe9900399da9a5c8005cbd63a840576,0x1e4fcc85c801da6dcd2e40280,0x276760ea9000c47b9a54801985d472840383,0xbbbd83ac400cbd6f11620014cf5f899002e75bff5c8009f1d63a840584,0xe1bd832c40038b6c054200128366ea1001f9db2a50804a1ad942e40586]
def Zc3:List Term:=decodeTerms [0x10eaf6000000874fb00000043a3d80000021cfec0000010e6f6000000872fb0066a,0x10f0fd000000877fe80000043bbf40000021dbfa0000010ecfd000000875fe8066c,0x10f6f600000087afb00000043d3d80000021e7ec0000010f2f6000000878fb00677,0x10fcf600000087dfb00000043ebd80000021f3ec0000010f8f600000087bfb00678,0x1102f2800000880f94000004403ca0000021ffe50000010fef280000087ef940679,0x1108fd000000883fe800000441bf400000220bfa000001104fd000000881fe8067a,0x110efd000000886fe8000004433f4000002217fa00000110afd000000884fe8067b,0x1114f9800000889fcc00000444be6000002223f3000001110f9800000887fcc067c]
def Zc6:List Term:=decodeTerms [0x37d2b2000177bc35700085cde1aac0017b6ef95a00005f71cb2000037b8453800000d8a2d8000006b2d6a0000c3552ac000065aa95180006dd3024c000006959520078f34a0b4000109a454780009fd22acc0000869015c000f1f47c9d00095ba2957000182d062d0000b667956400011f37ca900000195858800027ca828400041e53d6c0001e329eb4000aa5920518017e1c902c40016de46d4e00018f214b40001459055b00061fc7e2cc00002e22966000003106b100000388158800213c3c2a80005d61d1640003170e6ac00182186a590000d3c32ab000013e171380003eb05ca50003eb82a590001efc1dabc00081e0ed2a000597070b70002d78385a800001c112840007d5f9d48000002fceb30001f57e05780007dbe2a70000015fd1520001aefe48d0006a17f25580016bbf7adc0002cdfbd4a000002f42a900000179e55000846bce2d0000915e5d5c000016ef8ab0000017595a800845ba9ac800122dd396c0001d2ebab5000bc174b5980062eba32b4000005b3162000002d94b10009a76c45a800002b60a8c000465a954a003966b4aad00000151555000001a89aa800001d4393e000046a14940000ef5064e800003a82a180000953695200006e9aeb70000394c75a000000a629d4004a4d3056200017297ab10013334bc5a000131a5027c00063d32d4600007e994b400001d49157000038a47acc00006d2316600007e918aa00031948a5b00000ba3f24800012d1f15e003f9e8f2b5001ff54775b0001f7a39a88000c351ad6200000e7f4b500000b3b55a0002af9daacc000784ed15e000072746a200009b3a3588000ca9d0ad40000ece812e005e02738b30004fd3985a0013759be28c008024e995c00007a71e8d0001cf38f588000029b5a9c0001a4da9520000026aab1000097350558001cb99e2b00001d4d815600023a6c0b200256b35b5b8001499adad80072dcd25640099ba680b400145333752000f8b99bac4006d74cb9560002626529c0000c331e5980021898e2b00000ecc2d5c00004e614960001b53074d0001c69832c4000114bcd66000b7262eb500184b3135a80000098122c00065cc0962000126600ae0002732fd4e00006297c2c800046cbdd6a0074c25eeb300525d2e55880000796aac4000594af166000052594b400029b28e5b0002d19442c4004444a09640000ca502ae00021f26b5100003193328c0001d48c14800022245cad0000691ff5a0000498feac40000047e56c0009723f2b40002df1f85a0000558fbad800024c7852a0017563c2b10002e31c5520000818fb2a4001c947c55400047a3e0b2000fa11ef5b8001778f7ab00014cc7b96e0012ba3baaa0002431dc5700003e8ec2640056ec7515200070e3a6ad0011811ca5180171e8e02a80000fc6d956000142368b70000b11b35b8005b48d82cc0026346bd660001d233caa00022319c5980024a8cc290003ca465d5e0018422f8ab0000871a95300039c8d4acc0032b46996800697631cb70005dd18a5580369c8c02d40000545b53400012a2d6ae00003b16a530000038b3a48000f1c5994400071629cb60029d11334d0022d28972c80002a4479760012d623cba00010111d5f00036988e2a80115e4461540004da216a600007310b4a80005a8852b00018bc4257e00041620eb1008301105590088ed8802f8007d544557a000002228720000b110f530026d4887af40108444395c003cee1faba0077f10f85a80069287c2cc0005ec2456c0000021206d00001708f558002e28472d80016d42295c0000560fcaa00067d07c5a00025383cab80029441e54a0059ce0e6b30000010865a80009c840ab800114c1c1520022ce0deb60018db06b510071bc81e298001e2c0a54c00eaca173980000970aad0000fc6855c6000044c2d2000018ea1757800190d0a9a000007d84d5800003742f390003032163200009e50bb7c0000008515000000042aa700016f6175080001890b53c00048c85140000048c2a9f0000926154d801ca570c8600064e08660a000344426ee00d47021a4200172190c55c018df6861880004f8c2c8100000ae153d801667d0c40c00183f8540210bff,0x21f6321110037db1ff788001288ff3840301,0x502b5209b8806c129045c4001b9481e7200212640d2900bbbd192b880d8e28a43c40603,0x120a888003ce8a63a40206,0x5398a6c840109,0x290ec8404e5246de4200627a417290011b31f18c807ead8a7ca4050f,0x2792f650a9001115ac8588003c28f93440352,0xacfaf650802b898ec4440255,0x2df1ad32001e9367cb100000fb345080036cd962a4002abed955200487f6c2b100165db5c54802fc4d48aa4010d946e5e2000002332e90052c11fb988001438d83840c67,0x488552000002440b100000121f5880000090f2a40000275dd5200000795eb1002a8bb1e5880000beb5ac400005728d6200100f626b100000dd66588000ace9aaa4000047279620065bf61ea9000377f6c54800100e712c4000da737d520000035ceb1000001ae358801bc8d6faa4067f3c6f2320326be42771001ffd21294800aec908dc40044ec842e2001f4a3e951000db3200788024648b2b641c72,0x2acab600c1001cd1b9a5c800f438b4c040374,0xe05204002a971956200354b6ccc1000197bb258800a84e992e400043ef4962000067740a10006d31cd9480064f8b54c4097d,0x1e192c40001ff0c56200cb27608b900154dc2f5c801e78db3b04000566fed32002ff77d0c90007c7d39548006f2d6d2c403f5073f1620068ca2f73900002d17a988007a88c4d240d7e,0x176df0f5820012478dab10027bbb41608062efe00ac4004dc70c5720015b77fca9000fd5b3360800ab7d80ac40035febf942001aebad4c1002d91d3958800948de8ae4009ac6b2d72027477532b9002f331fc84800d9d8b6be4107f,0x239dd80b0401ad06bf5820003aa380e9000bab18da08007f08b83440582,0xc37900ac40199,0x9f6317d908006e79013e402a8,0x23088fb50401a9,0x32438c1001b6b203948060908f04a40300,0x2c920578800aa89023a40202,0x10888e43c40108,0x9c18f23c4010a,0xfc8db424010c,0x2009c7e26200036a41b2900002520c60816f9b8bbba40410,0x19073640119,0x3a908cb3a4011a,0x18fd4c4011c,0x56ea8f43c40124,0xa4998f4be40139,0x47aa6ca15200915f5eea900062baf64c81490c8e5d640458,0xd5758aa1002d1bac050800864907ba40362,0x2ecf6e4d8200809b5f6b900d723b635c80ac238dd404046d,0x1fdd8ddbc40171,0x1179f608b90013a1bfb58801087d7f2c4001c4f4c9720277ba3db010007ad214a08018718e64040773,0x55fde4aa4003446bf53201801b534b9000135ac75480212b8e7be40587,0x617108d0ca4018c,0x5c7990abc4018d,0x3293390b3a4018f,0x7d690bc640192,0x315590c4440193,0x458390cba40194,0x1fc90d38401aa,0x26f21b8c802efb8ea3c402ac,0x8f28bf44401ad,0xd4aac40134,0xde36bea9000169b5c448037eed63ac40353,0xce3d63a840154,0x271fb28548005a7d632c40256,0x27fd7baa40159,0x205daf65880088ad63aa4025a,0x10f7d942c4015c,0x5cdaf65c800000d631e4025d,0x2bc7650b100433fac754802133d60284035e,0x132dae2c40160,0xe7735f2a900241bac658805f75d622e40361,0x1b75eea90000fbac554800153d7a2640363,0x3ae3730b900212bbf850802419dae2a4036b,0x1bbdcd2440175,0x1791bff58800db8d4d2c40276,0xb99f794c1000373b006080000fdcd1c40380,0x3fe5de5304001dbef2562002013600b90039a5afc5c8043a1e4a2c40581,0x5566c1d6200b43f794c100026fb015080159cd472840483,0x49b60e99007eb9bca60800151de2264001e6ebf1420094ab812d10007bbbff5c8007cad63a840784,0x2a7dcd2640185,0x16fb796a90000e9bc94c8002c2d80a640048cebf5420016ff52ea100315bb2a548052edd942e40786,0x1ac260800000d4c2e402b7]
def Zc5:List Term:=decodeTerms [0x111af600000088cfb0000004463d800000222fec000001116f600000088afb0066a,0x1120fd00000088ffe800000447bf400000223bfa00000111cfd00000088dfe8066c,0x1126f6000000892fb0000004493d8000002247ec000001122f6000000890fb00677,0x112cf6000000895fb00000044abd8000002253ec000001128f6000000893fb00678,0x1132f2800000898f940000044c3ca00000225fe500000112ef2800000896f940679,0x1138fd00000089bfe80000044dbf400000226bfa000001134fd000000899fe8067a,0x113efd00000089efe80000044f3f4000002277fa00000113afd00000089cfe8067b,0x1144f98000008a1fcc00000450be6000002283f3000001140f980000089ffcc067c]
end FE
namespace FD
open FV FP FQ FX
def fixed (N:ℚ) (p:Zhr):Zhr:=
 p.map fun a=>(a.1.filter (· != 29),a.2*N^(a.1.count 29))
abbrev fixedEval (v:ℕ → ℝ) (N:ℚ) (p:Zhr):
   eval v (fixed N p)=eval (Function.update v 29 (N:ℝ)) p:=by
 have hp : ∀ m:List ℕ,
     (N:ℝ)^m.count 29 * ((m.filter (· != 29)).map v).prod =
       (m.map (Function.update v 29 (N:ℝ))).prod := by
   intro m
   induction m with
   | nil=>simp
   | cons i m ih=>
     by_cases h:i=29
     · subst i; simp [pow_succ,mul_assoc,mul_comm,ih]
     · simp [h,Function.update_of_ne,← ih]; ring
 induction p with
 | nil=>rfl
 | cons a p ih=>
   simp only [fixed,List.map_cons,eval_cons] at ih ⊢
   rw [ih,Rat.cast_mul,Rat.cast_pow,mul_assoc,hp]

def difference (p q:Zhr):Zhr:=trim (Zj [p,scale (-1) q])
abbrev Z34 (v:ℕ → ℝ) (p q:Zhr) :
   eval v (difference p q)=eval v p-eval v q:=by
 rw [difference,eval_trim,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_scale,
   Rat.cast_neg,Rat.cast_one,neg_one_mul,add_zero]
 ring
def amount (p:ℤ×Raw):Zhr:=scale ((p.1:ℚ)/60) (fromRaw p.2)
def residual (t:Zhr) (ps:List (ℤ×Raw)):Raw:=
 (keyRows (rawScale 60 (joinR (terms t den))::ps.map fun x=>rawScale (-x.1) x.2)).filter fun x=>x.2!=0
def resCode (p:Raw):Zhr:=scale (1/60) (fromRaw p)
abbrev Z9s (v:ℕ→ℝ) (t:Zhr) (ps:List (ℤ×Raw)) (h:fits t den=true):
 eval v t=(ps.map fun p=>eval v (amount p)).sum+eval v (resCode (residual t ps)):=by
 unfold residual resCode
 rw [eval_scale,fromVal,trimRVal,keyRowsVal,List.flatten_cons,show ∀p q,valR v (p++q)=valR v p+valR v q from fun p q=>by simp [valR],
   rawScaleVal,joinVal,termVal v _ _ h]
 rw [←List.flatMap_def]
 have hz:valR v (ps.flatMap fun x=>rawScale (-x.1) x.2)=
   -60*(den:ℝ)*(ps.map fun p=>eval v (amount p)).sum:=by
   induction ps with
   | nil=>simp [valR]
   | cons x ps ih=>
     simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
     rw [show ∀p q,valR v (p++q)=valR v p+valR v q from fun p q=>by simp [valR],ih,rawScaleVal,Int.cast_neg,amount,eval_scale,fromVal,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat]
     have hd:(den:ℝ)≠0:=by norm_num [den]
     field_simp
     ring
 rw [hz]
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Int.cast_ofNat]
 have hd:(den:ℝ)≠0:=by norm_num [den]
 field_simp
 ring
def mass (p:Raw):ℕ:=(p.map fun x=>x.2.natAbs).sum
abbrev massVal (p:Raw):(mass p:ℚ)=(60*den:ℚ)*Z1h (resCode p):=by
 induction p with
 | nil=>simp [mass,Z1h,resCode,fromRaw,scale]
 | cons a p ih=>
   by_cases h:a.2=0
   · simp [mass,Z1h,resCode,fromRaw,scale,h] at ih ⊢
     exact ih
   · simp only [mass,Z1h,resCode,fromRaw,scale,List.map_cons,List.sum_cons,Nat.cast_add,
       List.filterMap_cons,h,if_false] at ih ⊢
     rw [ih,show (a.2.natAbs:ℚ)=|(a.2:ℚ)| from by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]]
     rw [abs_mul,abs_div,abs_div]
     norm_num only [abs_one,abs_of_nonneg (by norm_num:(0:ℚ)≤60),abs_of_nonneg (by positivity:(0:ℚ)≤den)]
     have hd:(den:ℚ)≠0:=by norm_num [den]
     field_simp
abbrev ResidualOK (p:Raw):Prop:=
 (∀ a∈p,a.1.length≤3 ∧ a.1≠[] ∧ a.1≠[2] ∧ ∀ i∈a.1,i<29) ∧ p.length≤1200 ∧ 3000*mass p ≤ 60*den
abbrev Z9q {n:ℕ} (c:Data n) (p:Raw) (hp:ResidualOK p) :
   |eval c.raw (resCode p)| ≤ c.K/1250:=by
 obtain ⟨hs,hl,hc⟩:=hp
 have hY : |c.raw 2| ≤ 1:=by rw [c.raw_Y];exact c.abs_Y
 have hY2:(c.raw 2)^2 ≤ c.K:=by rw [c.raw_Y];exact c.Y_square_le
 have he:=Z9r c.raw c.Z2 c.minor hY hY2 (resCode p) (by
   intro a ha
   obtain ⟨v,hv,ha⟩:=List.mem_map.mp ha
   obtain ⟨w,hw,hv⟩:=List.mem_filterMap.mp hv
   by_cases hh:w.2=0
   · simp [hh] at hv
   simp only [hh,if_false,Option.some.injEq] at hv
   subst v
   subst a
   obtain ⟨hdegree,hnil,hY,hvars⟩:=hs w hw
   refine ⟨hdegree,hnil,hY,?_⟩
   intro i hi hne
   exact c.raw_bound i (hvars i hi) hne)
 have hbound:Z1h (resCode p) ≤ (1/3000:ℚ):=by
   have hd:(0:ℚ)<60*den:=by norm_num [den]
   have ht:(3000:ℚ)*mass p≤60*den:=by exact_mod_cast hc
   rw [massVal p] at ht
   apply (mul_le_mul_iff_right₀ hd).mp
   linarith only [ht]
 have hmass':(Z1h (resCode p):ℝ) ≤ ((1/3000:ℚ):ℝ):=Rat.cast_le.mpr hbound
 have hmass:(Z1h (resCode p):ℝ) ≤ 1/3000:=by
   simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hmass'
 have hmul:=mul_le_mul_of_nonneg_right hmass
   (mul_nonneg (by norm_num:(0:ℝ) ≤ 9/4) c.Z2)
 nlinarith [c.Z2]
def fixedR (N:ℕ) (p:Raw):Raw:=p.map fun x=>(x.1.filter (·!=29),x.2*(N:ℤ)^(x.1.count 29))
abbrev fixedRVal (v:ℕ→ℝ) (N:ℕ) (p:Raw) (hN:0<N:=by decide):
 eval v (fromRaw (fixedR N p))=eval v (fixed N (fromRaw p)):=by
 induction p with
 | nil=>rfl
 | cons a p ih=>
   by_cases h:a.2=0
   · simp [fixedR,fromRaw,fixed,h] at ih ⊢
     exact ih
   · have h1:a.2*(N:ℤ)^(a.1.count 29)≠0:=mul_ne_zero h (pow_ne_zero _ (by exact_mod_cast hN.ne'))
     simp [fixedR,fromRaw,fixed,h,h1] at ih ⊢
     rw [ih]
     ring
def Z1g (p:Raw):Raw:=joinR (fixedR 9 p)
def classLeft (p:Raw):Raw:=joinR (p.filterMap fun x=>
 if x.1.count 29=0 then none else
 some (x.1.filter (·!=29),9*x.2*((10:ℤ)^x.1.count 29-9^x.1.count 29)))

abbrev AffineOK (p:Zhr):Prop:= ∀ a ∈ p, a.1.count 29 ≤ 1
abbrev affineEval (v:ℕ → ℝ) (p:Zhr) (ha:AffineOK p):
   eval v p = eval v (fixed 9 p) + (v 29 - 9) * (eval v (fixed 10 p) - eval v (fixed 9 p)) := by
 induction p with
 | nil=>simp [fixed]
 | cons a p ih=>
   have h := ha a (by simp)
   have hp : AffineOK p := fun b hb=>ha b (List.mem_cons_of_mem _ hb)
   have hc : ∀ m:List ℕ, (m.map v).prod =
       v 29 ^ m.count 29 * ((m.filter (· != 29)).map v).prod := by
     intro m
     induction m with
     | nil=>simp
     | cons i m ih=>
       by_cases he:i=29
       · subst i; simp [pow_succ,mul_assoc,mul_comm,ih]
       · simp [he,ih]; ring
   simp only [fixed,List.map_cons,eval_cons,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
   unfold fixed at ih
   rw [hc,ih hp]
   rcases Nat.eq_zero_or_pos (a.1.count 29) with h0|h0
   · rw [h0]; ring
   · rw [show a.1.count 29 = 1 by omega]; ring
abbrev Z9 {n:ℕ} (c:Data n) (p:Raw) (hp:0 ≤ eval c.raw (fromRaw p))
   (ha:AffineOK (fromRaw p)) (z:ℝ) (hz:0 ≤ z) (hNz:c.raw 29*z=9) :
   0 ≤ z*eval c.raw (fromRaw (Z1g p))+(1-z)*eval c.raw (fromRaw (classLeft p)):=by
 have he:=affineEval c.raw _ ha
 have f9:eval c.raw (fromRaw (fixedR 9 p))=eval c.raw (fixed 9 (fromRaw p)):=by
   simpa using fixedRVal c.raw 9 p
 have f10:eval c.raw (fromRaw (fixedR 10 p))=eval c.raw (fixed 10 (fromRaw p)):=by
   simpa using fixedRVal c.raw 10 p
 have slope:eval c.raw (fromRaw (classLeft p))=
   9*(eval c.raw (fixed 10 (fromRaw p))-eval c.raw (fixed 9 (fromRaw p))):=by
   rw [←f10,←f9,fromVal,fromVal,fromVal]
   have h:valR c.raw (classLeft p)=9*(valR c.raw (fixedR 10 p)-valR c.raw (fixedR 9 p)):=by
     rw [classLeft,joinVal]
     clear hp ha he f9 f10
     induction p with
     | nil=>simp [valR,classLeft,fixedR]
     | cons a p ih=>
       by_cases ha:a.1.count 29=0
       · simp [classLeft,fixedR,valR,ha] at ih ⊢
         linarith only [ih]
       · simp [classLeft,fixedR,valR,ha] at ih ⊢
         rw [ih]
         ring
   rw [h]
   ring
 rw [Z1g,fromVal,joinVal,←fromVal,f9,slope]
 have h:=mul_nonneg hz hp
 rw [he] at h
 norm_num only [Rat.cast_ofNat] at h ⊢
 nlinarith only [h,congrArg (fun a:ℝ=>a*(eval c.raw (fixed 10 (fromRaw p))-eval c.raw (fixed 9 (fromRaw p)))) hNz]
abbrev joinFrom (v:ℕ→ℝ) (p:Raw):eval v (fromRaw (joinR p))=eval v (fromRaw p):=by
 rw [fromVal,joinVal,←fromVal]
def sevenParts (p:Raw):List (ℤ×Raw):=[(60,joinR (fixedR 7 p)),(60,terms (scale (1/1000) (varCode 0)) den)]
abbrev Zak (c:Data 7) (target:Zhr) (positive:Raw) (htarget:fits target den=true)
   (hp:0 ≤ eval c.raw (fromRaw positive))
   (hr:ResidualOK (residual target (sevenParts positive))) :
   0 ≤ eval c.raw target:=by
 have hfix:eval c.raw (fixed 7 (fromRaw positive))=eval c.raw (fromRaw positive):=by
   rw [fixedEval]
   have h:c.raw 29=(7:ℝ):=by simp [Data.raw]
   norm_num only [Rat.cast_ofNat]
   rw [←h,Function.update_eq_self]
 have hpos:eval c.raw (fromRaw (joinR (fixedR 7 positive)))=eval c.raw (fromRaw positive):=by
   rw [joinFrom]
   rw [←hfix]
   simpa using fixedRVal c.raw 7 positive
 have hb:=Z9q c _ hr
 have he:=Z9s c.raw target (sevenParts positive) htarget
 have ht:=termVal c.raw (scale (1/1000) (varCode 0)) den (by decide +kernel)
 simp only [sevenParts,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,amount,eval_scale,add_zero,
   hpos] at he
 rw [fromVal c.raw (terms (scale (1/1000) (varCode 0)) den),ht,eval_scale,eval_var,c.raw_K] at he
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,Rat.cast_intCast,Int.cast_ofNat] at he
 have hd:(den:ℝ)≠0:=by norm_num [den]
 rw [mul_div_cancel_left₀ _ hd] at he
 rw [he]
 unfold sevenParts at hb
 nlinarith [c.Z2,(abs_le.mp hb).1]
end FD
namespace F4
def B6 (i:Fin 7) (u:ℝ):ℝ:=
 (Nat.choose 6 i.val:ℝ)*u^i.val*(1-u)^(6-i.val)
def B5 (i:Fin 6) (u:ℝ):ℝ:=
 (Nat.choose 5 i.val:ℝ)*u^i.val*(1-u)^(5-i.val)
abbrev Z1 (i:Fin 7) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) :
   0 ≤ B6 i u:=by
 unfold B6
 exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))
   (pow_nonneg (sub_nonneg.mpr hu1) _)
abbrev Z0 (i:Fin 6) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1) :
   0 ≤ B5 i u:=by
 unfold B5
 exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))
   (pow_nonneg (sub_nonneg.mpr hu1) _)
abbrev sum_B6 (u:ℝ) : ∑ i:Fin 7,B6 i u=1:=by
 norm_num [Fin.sum_univ_succ,B6,Nat.choose] <;> ring
def carried (f:Fin 7 → ℝ) (g h:Fin 6 → ℝ) (i:Fin 7):ℝ:=
 f i+Fin.cases 0 g i+
   if hi:i.val<6 then ((6-i.val:ℕ):ℝ)/(i.val+1)*h ⟨i.val,hi⟩ else 0
set_option maxHeartbeats 1000000 in
abbrev Zeb (j:Fin 6) (u:ℝ) :
   B6 j.succ u=((6:ℝ)/(j.val+1))*B5 j u*u:=by
 fin_cases j <;> norm_num [B6,B5,Nat.choose] <;> ring
set_option maxHeartbeats 1000000 in
abbrev Zec (j:Fin 6) (u:ℝ) :
   B6 j.castSucc u*(((6-j.val:ℕ):ℝ)/(j.val+1))=
     ((6:ℝ)/(j.val+1))*B5 j u*(1-u):=by
 fin_cases j <;> norm_num [B6,B5,Nat.choose] <;> ring
set_option maxHeartbeats 1000000 in
abbrev Zz (f:Fin 7 → ℝ) (g h:Fin 6 → ℝ) (u:ℝ) :
   (∑ i:Fin 7,B6 i u*carried f g h i)=
     (∑ i:Fin 7,B6 i u*f i)+
     ∑ j:Fin 6,((6:ℝ)/(j.val+1))*B5 j u*(u*g j+(1-u)*h j):=by
 have hg:(∑ i:Fin 7,B6 i u*Fin.cases 0 g i)=
     ∑ j:Fin 6,((6:ℝ)/(j.val+1))*B5 j u*(u*g j):=by
   rw [Fin.sum_univ_succ]
   simp only [Fin.cases_zero,Fin.cases_succ,mul_zero,zero_add]
   apply Finset.sum_congr rfl
   intro j hj
   rw [Zeb j u]
   exact mul_assoc _ _ _
 have hh:(∑ i:Fin 7,B6 i u*
     (if hi:i.val<6 then ((6-i.val:ℕ):ℝ)/(i.val+1)*h ⟨i.val,hi⟩ else 0))=
     ∑ j:Fin 6,((6:ℝ)/(j.val+1))*B5 j u*((1-u)*h j):=by
   rw [Fin.sum_univ_castSucc]
   simp only [Fin.val_last,show ¬(6:ℕ)<6 by decide,dif_neg,dite_false,mul_zero,add_zero]
   apply Finset.sum_congr rfl
   intro j hj
   simp only [Fin.val_castSucc,dif_pos j.isLt]
   rw [←mul_assoc,Zec j u]
   exact mul_assoc _ _ _
 simp only [carried,mul_add,Finset.sum_add_distrib]
 rw [hg,hh]
 exact add_assoc _ _ _
abbrev Zy (f:Fin 7 → ℝ) (g h:Fin 6 → ℝ) {u:ℝ}
   (hu:0 ≤ u) (hu1:u ≤ 1) (hf : ∀ i,0 ≤ f i)
   (hgh : ∀ j,0 ≤ u*g j+(1-u)*h j) :
   0 ≤ ∑ i:Fin 7,B6 i u*carried f g h i:=by
 rw [Zz]
 apply add_nonneg
 · exact Finset.sum_nonneg (fun i _=>mul_nonneg (Z1 i hu hu1) (hf i))
 · apply Finset.sum_nonneg
   intro j hj
   exact mul_nonneg (mul_nonneg (by positivity) (Z0 j hu hu1)) (hgh j)
abbrev Z9t (R:Fin 7 → ℝ) (C:ℝ) {u:ℝ}
   (hu:0 ≤ u) (hu1:u ≤ 1) (hR : ∀ i,-C ≤ R i) :
   -C ≤ ∑ i:Fin 7,B6 i u*R i:=by
 calc
   -C=(∑ i:Fin 7,B6 i u)*(-C):=by rw [sum_B6,one_mul]
   _ = ∑ i:Fin 7,B6 i u*(-C):=by rw [Finset.sum_mul]
   _ ≤ ∑ i:Fin 7,B6 i u*R i:=
     Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hR i) (Z1 i hu hu1))
abbrev glue_lower (P f:Fin 7 → ℝ) (g h:Fin 6 → ℝ) (R:Fin 7 → ℝ)
   (C:ℝ) {u:ℝ} (hu:0 ≤ u) (hu1:u ≤ 1)
   (hf : ∀ i,0 ≤ f i) (hgh : ∀ j,0 ≤ u*g j+(1-u)*h j)
   (hR : ∀ i,-C ≤ R i) (hP : ∀ i,P i=carried f g h i+R i) :
   -C ≤ ∑ i:Fin 7,B6 i u*P i:=by
 have hc:=Zy f g h hu hu1 hf hgh
 have hr:=Z9t R C hu hu1 hR
 have heq:(∑ i:Fin 7,B6 i u*P i)=
     (∑ i:Fin 7,B6 i u*carried f g h i)+(∑ i:Fin 7,B6 i u*R i):=by
   simp_rw [hP,mul_add]
   exact Finset.sum_add_distrib
 linarith
end F4
namespace F5
def C2 (d:ℝ):=d*(d+1)/2
def C3 (d:ℝ):=d*(d+1)*(d+2)/6
def C4 (d:ℝ):=d*(d+1)*(d+2)*(d+3)/24
def C5 (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)/120
def tail (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)/120
def series (d z:ℝ):ℝ:=
 1+d*z+C2 d*z^2+C3 d*z^3+C4 d*z^4+C5 d*z^5
def seriesDeriv (d z:ℝ):ℝ:=
 d+2*C2 d*z+3*C3 d*z^2+4*C4 d*z^3+5*C5 d*z^4
def lowerKernel (d t:ℝ):ℝ:=t*series d (1-t)
abbrev Zaf (d z:ℝ) :
   d*series d z-(1-z)*seriesDeriv d z=tail d*z^5:=by
 unfold series seriesDeriv C2 C3 C4 C5 tail
 ring
abbrev Z53 (d t:ℝ) :
   HasDerivAt (fun u:ℝ=>series d (1-u)) (-seriesDeriv d (1-t)) t:=by
 have h:=(hasDerivAt_id t).const_sub 1
 have hsum:=(((((h.const_mul d).const_add 1).add
   ((h.pow 2).const_mul (C2 d))).add ((h.pow 3).const_mul (C3 d))).add
   ((h.pow 4).const_mul (C4 d))).add ((h.pow 5).const_mul (C5 d))
 convert hsum using 1 <;> first | rfl | (dsimp [series,seriesDeriv]; first | rfl | ring)
abbrev Z52 {d t:ℝ} (ht:0 < t) :
   HasDerivAt (fun u:ℝ=>u^d*series d (1-u))
     (t^(d-1)*tail d*(1-t)^5) t:=by
 have h:=(Real.hasDerivAt_rpow_const (x:=t) (p:=d) (Or.inl ht.ne')).mul (Z53 d t)
 have hsplit:t^d=t^(d-1)*t:=by
   calc
     t^d=t^((d-1)+1):=by congr 1; ring
     _=t^(d-1)*t^((1:ℝ)):=Real.rpow_add ht _ _
     _=t^(d-1)*t:=by rw [Real.rpow_one]
 convert h using 1 <;> first
 | rfl
 | rw [hsplit]
   have hid:=Zaf d (1-t)
   simp only [sub_sub_cancel] at hid
   nlinarith [congrArg (fun a:ℝ=>t^(d-1)*a) hid]
abbrev lower_bound {d t:ℝ} (hd:0 ≤ d) (ht:0 ≤ t) (ht1:t ≤ 1) :
   lowerKernel d t ≤ t^(1-d):=by
 rcases ht.eq_or_lt with hz | ht
 · subst t
   unfold lowerKernel
   rw [zero_mul]
   exact Real.rpow_nonneg le_rfl _
 · let f:ℝ → ℝ:=fun u=>u^d*series d (1-u)
   have hcont:ContinuousOn f (Set.Icc t 1):=by
     intro u hu
     exact (Z52 (d:=d) (lt_of_lt_of_le ht hu.1)).continuousAt.continuousWithinAt
   have hmono:MonotoneOn f (Set.Icc t 1):=by
     apply monotoneOn_of_deriv_nonneg (convex_Icc t 1) hcont
     · intro u hu
       have hui:u ∈ Set.Icc t 1:=interior_subset hu
       exact (Z52 (d:=d) (lt_of_lt_of_le ht hui.1)).differentiableAt.differentiableWithinAt
     · intro u hu
       have hui:u ∈ Set.Icc t 1:=interior_subset hu
       have hup:0 < u:=lt_of_lt_of_le ht hui.1
       change 0 ≤ deriv (fun u:ℝ=>u^d*series d (1-u)) u
       rw [(Z52 (d:=d) hup).deriv]
       have hu1:0 ≤ 1-u:=sub_nonneg.mpr hui.2
       unfold tail
       positivity
   have hle:=hmono (show t ∈ Set.Icc t 1 from ⟨le_rfl,ht1⟩)
     (show 1 ∈ Set.Icc t 1 from ⟨ht1,le_rfl⟩) ht1
   have hright:f 1=1:=by simp [f,series]
   rw [hright] at hle
   have hm:=mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.le (1-d))
   have hpow:t^(1-d)*t^d=t:=by
     rw [←Real.rpow_add ht]
     convert Real.rpow_one t using 1 <;> ring
   calc
     lowerKernel d t=t^(1-d)*(t^d*series d (1-t)):=by
       unfold lowerKernel
       rw [←mul_assoc,hpow]
     _ ≤ t^(1-d)*1:=hm
     _ = t^(1-d):=mul_one _
abbrev frame_bound {N:ℕ} (hN:1 ≤ N) {p t:ℝ}
   (hp:0 < p) (hpu:p ≤ 2-4/(3*(N:ℝ)))
   (ht:0 ≤ t) (ht1:t ≤ 1) :
   lowerKernel (2/(3*(N:ℝ))) t ≤ t^(p/2):=by
 have hn:(1:ℝ) ≤ N:=by exact_mod_cast hN
 have hd:0 ≤ (2/(3*(N:ℝ)):ℝ):=by positivity
 have hpositive:0 < 1-2/(3*(N:ℝ)):=by
   have hh:(2/(3*(N:ℝ)):ℝ) < 1:=(div_lt_one (by positivity)).mpr (by linarith)
   linarith
 have h:=lower_bound hd ht ht1
 have hcoef:(4/(3*(N:ℝ)):ℝ) = 2*(2/(3*(N:ℝ))):=by ring
 rw [hcoef] at hpu
 have hexp:p/2 ≤ 1-2/(3*(N:ℝ)):=by linarith
 have hpow:t^(1-2/(3*(N:ℝ))) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow hpositive.ne',Real.zero_rpow (by linarith)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
 exact h.trans hpow
end F5
namespace F2
abbrev Z2i {K S H J E:ℝ} (hK0:0 ≤ K) (hK:K ≤ 7/8)
   (hOdd:1 ≤ S+K)
   (hH:(1057/1536:ℝ)*K*(5-K)-(2043/5120:ℝ)*K ≤ H)
   (hJ:K*(5-K)/4-9*K/32 ≤ J)
   (hE:(S-1)/2+H/5+J/50 ≤ E) :
   (299/102400:ℝ)*K ≤ E:=by
 have hproduct:0 ≤ K*(7/8-K):=mul_nonneg hK0 (by linarith)
 nlinarith
end F2
namespace F6
def C2 (d:ℝ):=d*(d+1)/2
def C3 (d:ℝ):=d*(d+1)*(d+2)/6
def C4 (d:ℝ):=d*(d+1)*(d+2)*(d+3)/24
def C5 (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)/120
def C6 (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)/720
def C7 (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)*(d+6)/5040
def tail (d:ℝ):=d*(d+1)*(d+2)*(d+3)*(d+4)*(d+5)*(d+6)*(d+7)/5040
def series (d z:ℝ):ℝ:=
 1+d*z+C2 d*z^2+C3 d*z^3+C4 d*z^4+C5 d*z^5+C6 d*z^6+C7 d*z^7
def seriesDeriv (d z:ℝ):ℝ:=
 d+2*C2 d*z+3*C3 d*z^2+4*C4 d*z^3+5*C5 d*z^4+6*C6 d*z^5+7*C7 d*z^6
def lowerKernel (d t:ℝ):ℝ:=t*series d (1-t)
abbrev Zaf (d z:ℝ) :
   d*series d z-(1-z)*seriesDeriv d z=tail d*z^7:=by
 unfold series seriesDeriv C2 C3 C4 C5 C6 C7 tail
 ring
abbrev Z53 (d t:ℝ) :
   HasDerivAt (fun u:ℝ=>series d (1-u)) (-seriesDeriv d (1-t)) t:=by
 have h:=(hasDerivAt_id t).const_sub 1
 have hsum:=((((((((h.const_mul d).const_add 1).add ((h.pow 2).const_mul (C2 d))).add ((h.pow 3).const_mul (C3 d))).add ((h.pow 4).const_mul (C4 d))).add ((h.pow 5).const_mul (C5 d))).add ((h.pow 6).const_mul (C6 d))).add ((h.pow 7).const_mul (C7 d)))
 convert hsum using 1 <;> first | rfl | (dsimp [series,seriesDeriv]; first | rfl | ring)
abbrev Z52 {d t:ℝ} (ht:0 < t) :
   HasDerivAt (fun u:ℝ=>u^d*series d (1-u))
     (t^(d-1)*tail d*(1-t)^7) t:=by
 have h:=(Real.hasDerivAt_rpow_const (x:=t) (p:=d) (Or.inl ht.ne')).mul (Z53 d t)
 have hsplit:t^d=t^(d-1)*t:=by
   calc
     t^d=t^((d-1)+1):=by congr 1; ring
     _=t^(d-1)*t^((1:ℝ)):=Real.rpow_add ht _ _
     _=t^(d-1)*t:=by rw [Real.rpow_one]
 convert h using 1 <;> first
 | rfl
 | rw [hsplit]
   have hid:=Zaf d (1-t)
   simp only [sub_sub_cancel] at hid
   nlinarith [congrArg (fun a:ℝ=>t^(d-1)*a) hid]
abbrev lower_bound {d t:ℝ} (hd:0 ≤ d) (ht:0 ≤ t) (ht1:t ≤ 1) :
   lowerKernel d t ≤ t^(1-d):=by
 rcases ht.eq_or_lt with hz | ht
 · subst t
   unfold lowerKernel
   rw [zero_mul]
   exact Real.rpow_nonneg le_rfl _
 · let f:ℝ → ℝ:=fun u=>u^d*series d (1-u)
   have hcont:ContinuousOn f (Set.Icc t 1):=by
     intro u hu
     exact (Z52 (d:=d) (lt_of_lt_of_le ht hu.1)).continuousAt.continuousWithinAt
   have hmono:MonotoneOn f (Set.Icc t 1):=by
     apply monotoneOn_of_deriv_nonneg (convex_Icc t 1) hcont
     · intro u hu
       have hui:u ∈ Set.Icc t 1:=interior_subset hu
       exact (Z52 (d:=d) (lt_of_lt_of_le ht hui.1)).differentiableAt.differentiableWithinAt
     · intro u hu
       have hui:u ∈ Set.Icc t 1:=interior_subset hu
       have hup:0 < u:=lt_of_lt_of_le ht hui.1
       change 0 ≤ deriv (fun u:ℝ=>u^d*series d (1-u)) u
       rw [(Z52 (d:=d) hup).deriv]
       have hu1:0 ≤ 1-u:=sub_nonneg.mpr hui.2
       unfold tail
       positivity
   have hle:=hmono (show t ∈ Set.Icc t 1 from ⟨le_rfl,ht1⟩)
     (show 1 ∈ Set.Icc t 1 from ⟨ht1,le_rfl⟩) ht1
   have hright:f 1=1:=by simp [f,series]
   rw [hright] at hle
   have hm:=mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg ht.le (1-d))
   have hpow:t^(1-d)*t^d=t:=by
     rw [←Real.rpow_add ht]
     convert Real.rpow_one t using 1 <;> ring
   calc
     lowerKernel d t=t^(1-d)*(t^d*series d (1-t)):=by
       unfold lowerKernel
       rw [←mul_assoc,hpow]
     _ ≤ t^(1-d)*1:=hm
     _ = t^(1-d):=mul_one _
abbrev frame_bound {N:ℕ} (hN:1 ≤ N) {p t:ℝ}
   (hp:0 < p) (hpu:p ≤ 2-4/(3*(N:ℝ)))
   (ht:0 ≤ t) (ht1:t ≤ 1) :
   lowerKernel (2/(3*(N:ℝ))) t ≤ t^(p/2):=by
 have hn:(1:ℝ) ≤ N:=by exact_mod_cast hN
 have hd:0 ≤ (2/(3*(N:ℝ)):ℝ):=by positivity
 have hpositive:0 < 1-2/(3*(N:ℝ)):=by
   have hh:(2/(3*(N:ℝ)):ℝ) < 1:=(div_lt_one (by positivity)).mpr (by linarith)
   linarith
 have h:=lower_bound hd ht ht1
 have hcoef:(4/(3*(N:ℝ)):ℝ) = 2*(2/(3*(N:ℝ))):=by ring
 rw [hcoef] at hpu
 have hexp:p/2 ≤ 1-2/(3*(N:ℝ)):=by linarith
 have hpow:t^(1-2/(3*(N:ℝ))) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow hpositive.ne',Real.zero_rpow (by linarith)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
 exact h.trans hpow
end F6
namespace F6
abbrev Z4e {p t:ℝ} (hp:0 < p) (hpu:p ≤ 89/50)
   (ht:0 ≤ t) (ht1:t ≤ 1):lowerKernel (11/100) t ≤ t^(p/2):=by
 have h:=lower_bound (d:=11/100) (by norm_num) ht ht1
 have hpow:t^(1-(11/100:ℝ)) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow (by norm_num),Real.zero_rpow (by linarith)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 (by linarith)
 exact h.trans hpow
end F6
namespace FW
def logFive (t:ℝ):ℝ:=
 t*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5)
abbrev Z48 {t:ℝ} (ht:0 < t) (ht1:t ≤ 1) :
   (1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5 ≤ -Real.log t:=by
 have hu : |1-t| < 1:=by rw [abs_of_nonneg (by linarith)]; linarith
 have hs:=Real.hasSum_pow_div_log_of_abs_lt_one hu
 have hsum:=sum_le_hasSum (Finset.range 5)
   (fun i _=>div_nonneg (pow_nonneg (show 0 ≤ 1-t by linarith) _) (by positivity)) hs
 norm_num [Finset.sum_range_succ] at hsum
 simpa only [sub_sub_cancel] using hsum
abbrev Z85 {t d:ℝ} (ht:0 ≤ t) (ht1:t ≤ 1)
   (hd:0 ≤ d) (hd2:d < 2) :
   t+(d/2)*logFive t ≤ t^(1-d/2):=by
 rcases ht.eq_or_lt with h0 | hp
 · subst t
   have hexp:(1-d/2:ℝ) ≠ 0:=by linarith
   simp [logFive,Real.zero_rpow hexp]
 · have hl:=Z48 hp ht1
   have he:=Real.add_one_le_exp (-(d/2)*Real.log t)
   have hmul:=mul_le_mul_of_nonneg_left he ht
   have hform:Real.exp (Real.log t*(1-d/2)) =
       t*Real.exp (-(d/2)*Real.log t):=by
     rw [show Real.log t*(1-d/2) = Real.log t+(-(d/2)*Real.log t) by ring,
       Real.exp_add,Real.exp_log hp]
   rw [Real.rpow_def_of_pos hp,hform]
   unfold logFive
   have hmono:=mul_le_mul_of_nonneg_left hl (show 0 ≤ (d/2)*t by positivity)
   nlinarith
abbrev frame_bound {N:ℕ} (hN:1 ≤ N) {p t:ℝ}
   (hp:0 < p) (hpu:p ≤ 2-4/(3*(N:ℝ)))
   (ht:0 ≤ t) (ht1:t ≤ 1) :
   t+(2/(3*(N:ℝ)))*logFive t ≤ t^(p/2):=by
 have hn:(1:ℝ) ≤ N:=by exact_mod_cast hN
 have hd:0 ≤ 4/(3*(N:ℝ)):=by positivity
 have hd2:(4/(3*(N:ℝ)):ℝ) < 2:=by
   apply (div_lt_iff₀ (by positivity)).mpr
   linarith
 have h:=Z85 ht ht1 hd hd2
 have hexp:p/2 ≤ 1-(4/(3*(N:ℝ)))/2:=by linarith
 have hpow:t^(1-(4/(3*(N:ℝ)))/2) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow (by linarith),Real.zero_rpow (by linarith)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 hexp
 have hcoef:(4/(3*(N:ℝ)):ℝ)/2 = 2/(3*(N:ℝ)):=by ring
 rw [hcoef] at h hpow
 exact h.trans hpow
end FW
namespace FW
abbrev Z8l {t d:ℝ} (ht:0 ≤ t) (ht1:t ≤ 1)
   (hd:0 ≤ d) (hd1:d < 1) :
   t+d*logFive t+(d^2/2)*t*(1-t)^2 ≤ t^(1-d):=by
 rcases ht.eq_or_lt with hzero | htpos
 · subst t
   simp [logFive,Real.zero_rpow (by linarith:(1-d:ℝ) ≠ 0)]
 · let L:ℝ:= -Real.log t
   have hL0:0 ≤ L:=by dsimp [L];linarith [Real.log_nonpos ht ht1]
   have hL:1-t ≤ L:=by
     dsimp [L]
     linarith [Real.log_le_sub_one_of_pos htpos]
   have hsum:=Z48 htpos ht1
   have hlin:=mul_le_mul_of_nonneg_left hsum hd
   have hquad:d^2*(1-t)^2 ≤ (d*L)^2:=by
     have hsq:(1-t)^2 ≤ L^2:=by nlinarith
     have h:=mul_le_mul_of_nonneg_left hsq (sq_nonneg d)
     nlinarith
   have he:=Real.quadratic_le_exp_of_nonneg (mul_nonneg hd hL0)
   have hlower:1+d*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5)+
       (d^2/2)*(1-t)^2 ≤ Real.exp (d*L):=by
     change d*((1-t)+(1-t)^2/2+(1-t)^3/3+(1-t)^4/4+(1-t)^5/5) ≤ d*L at hlin
     nlinarith
   have hm:=mul_le_mul_of_nonneg_left hlower ht
   have hid:t^(1-d)=t*Real.exp (d*L):=by
     rw [Real.rpow_def_of_pos htpos,
       show Real.log t*(1-d)=Real.log t+d*L by dsimp [L];ring,
       Real.exp_add,Real.exp_log htpos]
   rw [hid]
   unfold logFive
   nlinarith
abbrev Z4c {p t:ℝ} (hp:0 < p) (hpu:p ≤ 8/5)
   (ht:0 ≤ t) (ht1:t ≤ 1) :
   t+logFive t/5+t*(1-t)^2/50 ≤ t^(p/2):=by
 have h:=Z8l ht ht1 (d:=1/5) (by norm_num) (by norm_num)
 have hpow:t^(1-(1/5:ℝ)) ≤ t^(p/2):=by
   rcases ht.eq_or_lt with hz | hz
   · subst t
     rw [Real.zero_rpow (by norm_num),Real.zero_rpow (by linarith:p/2 ≠ 0)]
   · exact Real.rpow_le_rpow_of_exponent_ge hz ht1 (by linarith)
 have h':t+logFive t/5+t*(1-t)^2/50 ≤ t^(1-(1/5:ℝ)):=by
   convert h using 1 <;> ring
 exact h'.trans hpow
end FW
namespace F2
abbrev Z2q {K E:ℝ} (hKmax:K ≤ 5/2) (hE:E ≤ 0)
   (hLower : -1/2+(5477/38400:ℝ)*K*(5-K)-(9/1600:ℝ)*K ≤ E):K ≤ 7/8:=by
 by_contra h
 have hK:(7/8:ℝ) < K:=lt_of_not_ge h
 have hp:0 ≤ (K-7/8)*(33/8-K):=mul_nonneg (by linarith) (by linarith)
 nlinarith
end F2
namespace FK
open FV FP
abbrev Z2y (v:ℕ → ℝ) (d t:Zhr) :
   eval v (Zn d t 5)=F5.lowerKernel (eval v d) (eval v t):=by
 simp only [Zn,eval_mul,Z2x,List.map_map,Function.comp_def,
   Z3k,Z3e,Z3n,eval_const]
 norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,eval_mul,Z3k,Z3e,
   Z3n,eval_const,risingValue,F5.lowerKernel,F5.series,
   F5.C2,F5.C3,F5.C4,F5.C5]
 all_goals ring
abbrev Z2z (v:ℕ → ℝ) (d t:Zhr) :
   eval v (Zn d t 7)=F6.lowerKernel (eval v d) (eval v t):=by
 simp only [Zn,eval_mul,Z2x,List.map_map,Function.comp_def,
   Z3k,Z3e,Z3n,eval_const]
 norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,eval_mul,Z3k,Z3e,
   Z3n,eval_const,risingValue,F6.lowerKernel,F6.series,
   F6.C2,F6.C3,F6.C4,F6.C5,
   F6.C6,F6.C7]
 all_goals ring
abbrev Z3a (v:ℕ → ℝ) (t:Zhr) :
   eval v (logFiveCode t)=FW.logFive (eval v t):=by
 simp only [logFiveCode,eval_mul,Z2x,List.map_map,Function.comp_def,
   eval_scale,Z3e,Z3n,eval_const]
 norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,eval_scale,Z3e,Z3n,
   eval_const,FW.logFive]
 all_goals ring
abbrev Z31 {n r:ℕ} (c:FQ.Data n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i j:Fin r) :
   eval (Fg.environment c v x) (Z14 i j)=
     (1+c.x (x i)*c.x (x j)+c.y (x i)*c.y (x j))/2:=by
 simp only [Z14,eval_scale,Z2x,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,add_zero,eval_mul,eval_const,eval_var,
   Fg.Z2u,Fg.Z2v]
 norm_num
 ring
end FK
namespace FC
open FV FP
structure Circle (n:ℕ) where
 x:Fin n → ℝ
 y:Fin n → ℝ
 unit : ∀ i,(x i)^2+(y i)^2=1
 centered : ∑ i,x i*y i=0
namespace Circle
def moment {n:ℕ} (c:Circle n) (a b:ℕ):ℝ:=
 ∑ i,(c.x i)^a*(c.y i)^b
def raw {n:ℕ} (c:Circle n):ℕ → ℝ
 | 0=>c.moment 0 2
 | 1=>1-c.moment 1 0
 | 2=>c.moment 0 1
 | 3=>c.moment 1 2
 | 4=>c.moment 0 3
 | 5=>c.moment 2 2
 | 6=>c.moment 2 4
 | 7=>c.moment 2 6
 | 8=>c.moment 1 3
 | 9=>c.moment 1 5
 | 10=>c.moment 1 7
 | 11=>c.moment 1 4
 | 12=>c.moment 1 6
 | 13=>c.moment 0 5
 | 14=>c.moment 0 7
 | 29=>n
 | _=>0
abbrev x_step {n:ℕ} (c:Circle n) (a b:ℕ) :
   c.moment (a+2) b=c.moment a b-c.moment a (b+2):=by
 unfold moment
 rw [←Finset.sum_sub_distrib]
 apply Finset.sum_congr rfl
 intro i hi
 calc
   _ = ((c.x i)^2+(c.y i)^2)*(c.x i)^a*(c.y i)^b-(c.x i)^a*(c.y i)^(b+2):=by
     simp only [pow_add,pow_two]
     ring
   _ = _:=by rw [c.unit i];ring
abbrev y_step {n:ℕ} (c:Circle n) (b:ℕ) :
   c.moment 0 (b+2)=c.moment 0 b-c.moment 2 b:=by
 have h:=c.x_step 0 b
 norm_num only [zero_add] at h
 linarith
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev eval_base {n:ℕ} (c:Circle n) (a b:ℕ) (ha:a ≤ 1) (ht:a+b ≤ 8) :
   eval c.raw (baseCode a b 0)=c.moment a b:=by
 have hzero:c.moment 0 0=(n:ℝ):=by simp [moment]
 have hcenter:c.moment 1 1=0:=by simpa only [moment,pow_one] using c.centered
 have h4:c.moment 0 4=c.moment 0 2-c.moment 2 2:=c.y_step 2
 have h6:c.moment 0 6=c.moment 0 2-c.moment 2 2-c.moment 2 4:=by
   have h:=c.y_step 4;rw [h4] at h;exact h
 have h8:c.moment 0 8=c.moment 0 2-c.moment 2 2-c.moment 2 4-c.moment 2 6:=by
   have h:=c.y_step 6;rw [h6] at h;exact h
 have hb:b ≤ 8:=by omega
 interval_cases a <;> interval_cases b <;>
   first | omega | (simp [baseCode,eval_add,eval_scale,raw,h4,h6,h8,hzero,hcenter] <;> ring)
set_option maxHeartbeats 1000000 in
abbrev Zf5 {n:ℕ} (c:Circle n) (fuel a b:ℕ)
   (hw:a<fuel) (ht:a+b ≤ 8) :
   eval c.raw (Zf4 fuel a b 0)=c.moment a b:=by
 induction fuel generalizing a b with
 | zero=>omega
 | succ fuel ih=>
   simp only [Zf4,show ¬ (2:ℕ) ≤ 0 by omega,if_false]
   by_cases ha:2 ≤ a
   · simp only [if_pos ha]
     rw [eval_add,eval_scale,ih (a-2) b (by omega) (by omega),
       ih (a-2) (b+2) (by omega) (by omega)]
     have h:=c.x_step (a-2) b
     have h0:a-2+2=a:=by omega
     rw [h0] at h
     norm_num
     linarith
   · simp only [if_neg ha]
     exact eval_base c a b (by omega) ht
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev eval_reduce {n:ℕ} (c:Circle n) (a b:ℕ) (ht:a+b ≤ 8) :
   eval c.raw (reduceCode a b 0)=c.moment a b:=by
 exact Zf5 c (a+1) a b (by omega) ht
abbrev Z3h {n:ℕ} (c:Circle n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (a b:ℕ) (ht:a+b ≤ 8) :
   eval v (reduceCode a b 0)=c.moment a b:=by
 rw [Z33 v c.raw 30 _ hv (Zu a b 0 (by omega))]
 exact eval_reduce c a b ht
end Circle
export Circle (moment raw x_step y_step eval_base eval_reduce Z3h)
end FC
namespace FC.Circle
variable {n:ℕ} (c:FC.Circle n)
def K:ℝ:=c.moment 0 2
def X:ℝ:=c.moment 1 0
def Y:ℝ:=c.moment 0 1
def S:ℝ:=c.X^2+c.Y^2
abbrev Z2:0 ≤ c.K:=by
 change 0 ≤ ∑ i,(c.x i)^0*(c.y i)^2
 exact Finset.sum_nonneg (fun i _=>by positivity)
abbrev x_bounds (i:Fin n) : -1 ≤ c.x i ∧ c.x i ≤ 1:=by
 constructor <;> nlinarith [c.unit i,sq_nonneg (c.y i),sq_nonneg (c.x i-1),sq_nonneg (c.x i+1)]
abbrev y_bounds (i:Fin n) : -1 ≤ c.y i ∧ c.y i ≤ 1:=by
 constructor <;> nlinarith [c.unit i,sq_nonneg (c.x i),sq_nonneg (c.y i-1),sq_nonneg (c.y i+1)]
abbrev abs_x (i:Fin n) : |c.x i| ≤ 1:=abs_le.mpr (c.x_bounds i)
abbrev abs_y (i:Fin n) : |c.y i| ≤ 1:=abs_le.mpr (c.y_bounds i)
abbrev abs_X (hS:c.S ≤ 1) : |c.X| ≤ 1:=by
 dsimp [S] at hS
 nlinarith [sq_abs c.X,sq_nonneg c.Y,sq_nonneg (|c.X|-1)]
abbrev abs_Y (hS:c.S ≤ 1) : |c.Y| ≤ 1:=by
 dsimp [S] at hS
 nlinarith [sq_abs c.Y,sq_nonneg c.X,sq_nonneg (|c.Y|-1)]
abbrev Z6r (hn:Odd n):1 ≤ c.X^2+c.K:=by
 have h:=FR.Z6q hn c.x c.x_bounds
 have hs:(∑ i,(1-(c.x i)^2))=c.K:=by
   apply Finset.sum_congr rfl
   intro i hi
   simp only [K,moment,pow_zero,one_mul]
   linarith [c.unit i]
 rw [hs] at h
 simpa only [X,moment,pow_one,pow_zero,mul_one] using h
abbrev Z6 (hn:Odd n) (hS:c.S ≤ 1):c.Y^2 ≤ c.K:=by
 have h:=c.Z6r hn
 dsimp [S] at hS
 linarith
abbrev Z65 (a b:ℕ) (hb:2 ≤ b) : |c.moment a b| ≤ c.K:=by
 apply (Finset.abs_sum_le_sum_abs _ _).trans
 apply Finset.sum_le_sum
 intro i hi
 obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hb
 have ha : |c.x i|^a ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_x i)
 have hd : |c.y i|^d ≤ 1:=pow_le_one₀ (abs_nonneg _) (c.abs_y i)
 change |(c.x i)^a*(c.y i)^(2+d)| ≤ (c.x i)^0*(c.y i)^2
 rw [pow_zero,one_mul,abs_mul,abs_pow,abs_pow,pow_add,sq_abs]
 have h:=mul_le_mul (mul_le_mul_of_nonneg_right ha (sq_nonneg (c.y i))) hd
   (pow_nonneg (abs_nonneg _) _) (by positivity)
 nlinarith
abbrev third_lower (hn:Odd n) (hS:c.S ≤ 1) :
   c.S-9*c.K ≤ (c.X-4*c.raw 3)^2+(3*c.Y-4*c.raw 4)^2:=by
 have hU : |c.raw 3| ≤ c.K:=by simpa only [raw] using c.Z65 1 2 (by norm_num)
 exact FH.Zbe (c.abs_X hS) hU (c.Z6 hn hS)
abbrev fifth_lower (hn:Odd n) (hS:c.S ≤ 1) :
   c.S-57*c.K ≤ (c.X-12*c.raw 3+16*c.raw 11)^2+
     (5*c.Y-20*c.raw 4+16*c.raw 13)^2:=by
 have hU : |c.raw 3| ≤ c.K:=by simpa only [raw] using c.Z65 1 2 (by norm_num)
 have hU2 : |c.raw 11| ≤ c.K:=by simpa only [raw] using c.Z65 1 4 (by norm_num)
 exact FH.Z47 (c.abs_X hS) hU hU2 (c.Z6 hn hS)
end FC.Circle
namespace FJ
abbrev Z7b {n:ℕ} (a b:Fin n → ℝ)
   (hunit : ∀ i,(a i)^2+(b i)^2=1) :
   (∑ i,a i)^2+(∑ i,b i)^2 ≤ (n:ℝ)^2:=by
 have ha:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _:Fin n=>(1:ℝ)) a
 have hb:=Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _:Fin n=>(1:ℝ)) b
 simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
   nsmul_eq_mul,mul_one] at ha hb
 have hs:(∑ i,(a i)^2)+(∑ i,(b i)^2)=(n:ℝ):=by
   rw [←Finset.sum_add_distrib]
   simp only [hunit,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hm:(n:ℝ)*(∑ i,(a i)^2)+(n:ℝ)*(∑ i,(b i)^2)=(n:ℝ)^2:=by
   rw [←mul_add,hs,pow_two]
 calc
   (∑ i,a i)^2+(∑ i,b i)^2 ≤
       (n:ℝ)*(∑ i,(a i)^2)+(n:ℝ)*(∑ i,(b i)^2):=add_le_add ha hb
   _ = (n:ℝ)^2:=hm
end FJ
namespace FC.Circle
variable {n:ℕ} (c:FC.Circle n)
def Z4w:ℝ:=
 ((n:ℝ)-8*c.raw 5)^2+(-8*c.raw 8)^2
def harmonicSix:ℝ:=
 ((n:ℝ)-2*c.K-16*c.raw 5+32*c.raw 6)^2+(-32*c.raw 8+32*c.raw 9)^2
def Z4z:ℝ:=(c.X-4*c.raw 3)^2+(3*c.Y-4*c.raw 4)^2
def Z4t:ℝ:=
 (c.X-12*c.raw 3+16*c.raw 11)^2+(5*c.Y-20*c.raw 4+16*c.raw 13)^2
abbrev four_point {x y:ℝ} (hc:x^2+y^2=1) :
   (1-8*x^2*y^2)^2+(4*x*y-8*x*y^3)^2=1:=by
 linear_combination (64*x^2*y^4)*hc
abbrev six_point {x y:ℝ} (hc:x^2+y^2=1) :
   (1-2*y^2-16*x^2*y^2+32*x^2*y^4)^2+(6*x*y-32*x*y^3+32*x*y^5)^2=1:=by
 linear_combination (1024*x^2*y^8-1024*x^2*y^6+256*x^2*y^4+4*y^2)*hc
abbrev Z4x:c.Z4w ≤ (n:ℝ)^2:=by
 have h:=FJ.Z7b
   (fun i=>1-8*(c.x i)^2*(c.y i)^2)
   (fun i=>4*c.x i*c.y i-8*c.x i*(c.y i)^3)
   (fun i=>four_point (c.unit i))
 have hr:(∑ i,(1-8*(c.x i)^2*(c.y i)^2))=(n:ℝ)-8*c.raw 5:=by
   simp only [raw,moment,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,
     Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hi:(∑ i,(4*c.x i*c.y i-8*c.x i*(c.y i)^3))=-8*c.raw 8:=by
   simp_rw [mul_assoc]
   rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,c.centered]
   simp only [raw,moment,pow_one,mul_zero,zero_mul,zero_sub,neg_mul]
 rw [hr,hi] at h
 exact h
abbrev Z4y:c.harmonicSix ≤ (n:ℝ)^2:=by
 have h:=FJ.Z7b
   (fun i=>1-2*(c.y i)^2-16*(c.x i)^2*(c.y i)^2+32*(c.x i)^2*(c.y i)^4)
   (fun i=>6*c.x i*c.y i-32*c.x i*(c.y i)^3+32*c.x i*(c.y i)^5)
   (fun i=>six_point (c.unit i))
 have hr:(∑ i,(1-2*(c.y i)^2-16*(c.x i)^2*(c.y i)^2+32*(c.x i)^2*(c.y i)^4))=
     (n:ℝ)-2*c.K-16*c.raw 5+32*c.raw 6:=by
   simp_rw [mul_assoc]
   simp only [raw,moment,K,pow_zero,one_mul,Finset.sum_add_distrib,
     Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,nsmul_eq_mul,mul_one]
 have hi:(∑ i,(6*c.x i*c.y i-32*c.x i*(c.y i)^3+32*c.x i*(c.y i)^5))=
     -32*c.raw 8+32*c.raw 9:=by
   simp_rw [mul_assoc]
   rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
     ←Finset.mul_sum,←Finset.mul_sum,c.centered]
   simp only [raw,moment,pow_one,mul_zero,zero_mul,zero_sub,neg_mul]
 rw [hr,hi] at h
 exact h
abbrev Z51:0 ≤ c.Z4z:=by
 unfold Z4z
 positivity
abbrev Z4v:0 ≤ c.Z4t:=by
 unfold Z4t
 positivity
abbrev Z50 (hn:Odd n) (hS:c.S ≤ 1):c.S-9*c.K ≤ c.Z4z:=
 c.third_lower hn hS
abbrev Z4u (hn:Odd n) (hS:c.S ≤ 1):c.S-57*c.K ≤ c.Z4t:=
 c.fifth_lower hn hS
end FC.Circle
namespace FH
abbrev Z9w {N K S B C D F H:ℝ}
   (hB:0 ≤ B) (hD:0 ≤ D) (hC:C ≤ N^2) (hF:F ≤ N^2)
   (hH:H=(173/960:ℝ)*N^2-(577/15360:ℝ)*S-
     (1057/6144:ℝ)*(N-2*K)^2+(223/6144:ℝ)*B-
     (31/3840:ℝ)*C+(13/10240:ℝ)*D-(1/10240:ℝ)*F) :
   (1057/1536:ℝ)*K*(N-K)-(577/15360:ℝ)*S ≤ H:=by
 rw [hH]
 nlinarith
end FH
namespace Ff
open FV FP Fa Fc
def sCode:Zhr:=sumCode [square xCode,square (varCode 2)]
def threeCode:Zhr:=sumCode [square (subCode xCode (scale 4 (varCode 3))),
 square (subCode (scale 3 (varCode 2)) (scale 4 (varCode 4)))]
def fourCode:Zhr:=sumCode [square (subCode (varCode 29) (scale 8 (varCode 5))),
 square (scale (-8) (varCode 8))]
def fiveCode:Zhr:=sumCode [square (sumCode [xCode,scale (-12) (varCode 3),scale 16 (varCode 11)]),
 square (sumCode [scale 5 (varCode 2),scale (-20) (varCode 4),scale 16 (varCode 13)])]
def sixCode:Zhr:=sumCode [square (sumCode [varCode 29,scale (-2) (varCode 0),
 scale (-16) (varCode 5),scale 32 (varCode 6)]),
 square (sumCode [scale (-32) (varCode 8),scale 32 (varCode 9)])]
def entropyCode:Zhr:=sumCode [scale (173/960) (square (varCode 29)),
 scale (-577/15360) sCode,scale (-1057/6144) (square (subCode (varCode 29) (scale 2 (varCode 0)))),
 scale (223/6144) threeCode,scale (-31/3840) fourCode,
 scale (13/10240) fiveCode,scale (-1/10240) sixCode]
def j2Code:Zhr:=sumCode [scale (1/4) (mul (varCode 0) (subCode (varCode 29) (varCode 0))),
 scale (1/32) (subCode threeCode sCode)]
abbrev Z2n:Zj [entropyCode]=FX.entropy:=by
 decide +kernel
abbrev Z5e:Zj [j2Code]=FX.j2:=by
 decide +kernel
open FC
abbrev Z3r {n:ℕ} (c:Circle n):eval c.raw xCode=c.X:=by
 simp only [xCode,Z34,eval_const,eval_var,Circle.raw,Circle.X]
 norm_num
abbrev eval_s {n:ℕ} (c:Circle n):eval c.raw sCode=c.S:=by
 simp only [sCode,Z3o,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
   eval_square,Z3r,eval_var,Circle.raw,Circle.Y,add_zero,Circle.S]
abbrev eval_three {n:ℕ} (c:Circle n):eval c.raw threeCode=c.Z4z:=by
 norm_num [threeCode,Z3o,eval_square,Z3n,Z3r,
   eval_scale,eval_var,Circle.Z4z,Circle.Y,Circle.raw]
abbrev eval_four {n:ℕ} (c:Circle n):eval c.raw fourCode=c.Z4w:=by
 norm_num [fourCode,Z3o,eval_square,Z3n,eval_scale,eval_var,
   Circle.Z4w,Circle.raw]
abbrev eval_five {n:ℕ} (c:Circle n):eval c.raw fiveCode=c.Z4t:=by
 norm_num [fiveCode,Z3o,eval_square,Z3n,Z3r,
   eval_scale,eval_var,Circle.Z4t,Circle.Y,Circle.raw] <;> ring
abbrev eval_six {n:ℕ} (c:Circle n):eval c.raw sixCode=c.harmonicSix:=by
 norm_num [sixCode,Z3o,eval_square,Z3n,eval_scale,eval_var,
   Circle.harmonicSix,Circle.K,Circle.raw] <;> ring
abbrev Z2o {n:ℕ} (c:Circle n) :
   eval c.raw FX.entropy=(173/960:ℝ)*(n:ℝ)^2-(577/15360:ℝ)*c.S-
     (1057/6144:ℝ)*((n:ℝ)-2*c.K)^2+(223/6144:ℝ)*c.Z4z-
     (31/3840:ℝ)*c.Z4w+(13/10240:ℝ)*c.Z4t-(1/10240:ℝ)*c.harmonicSix:=by
 rw [←Z2n,Z2x]
 norm_num [entropyCode,Z3o,eval_scale,eval_square,Z3n,eval_var,
   eval_s,eval_three,eval_four,eval_five,eval_six,Circle.raw,Circle.K]
 ring
abbrev rough_lower {n:ℕ} (c:Circle n) :
   (1057/1536:ℝ)*c.K*((n:ℝ)-c.K)-(577/15360:ℝ)*c.S ≤
     eval c.raw FX.entropy:=
 FH.Z9w c.Z51 c.Z4v
   c.Z4x c.Z4y (Z2o c)
abbrev Z90 {n:ℕ} (c:Circle n) (hn:Odd n) (hS:c.S ≤ 1) :
   (1057/1536:ℝ)*c.K*((n:ℝ)-c.K)-(2043/5120:ℝ)*c.K ≤
     eval c.raw FX.entropy:=
 FH.Z45 c.Z4x c.Z4y
   (c.Z50 hn hS) (c.Z4u hn hS) (Z2o c)
abbrev j2_identity {n:ℕ} (c:Circle n) :
   eval c.raw FX.j2=c.K*((n:ℝ)-c.K)/4+(c.Z4z-c.S)/32:=by
 rw [←Z5e,Z2x]
 norm_num [j2Code,Z3o,eval_scale,eval_mul,Z3n,eval_var,
   eval_three,eval_s,Circle.raw,Circle.K]
 ring
abbrev Z5f {n:ℕ} (c:Circle n) (hn:Odd n) (hS:c.S ≤ 1) :
   c.K*((n:ℝ)-c.K)/4-9*c.K/32 ≤ eval c.raw FX.j2:=
 FH.Zac (c.Z50 hn hS) (j2_identity c)
end Ff
namespace FI
open FV FP FU Fg
abbrev PointMap (n:ℕ):=Fin n → Fin 3 → ℝ
def pointPower {n:ℕ} (f:PointMap n) (i:Fin n) (e:Zht):ℝ:=
 (f i 0)^e.a*(f i 1)^e.b*(f i 2)^e.d
def monomial {n r:ℕ} (f:PointMap n) (x:Fin r → Fin n)
   (e:Z5 r):ℝ:= ∏ j,pointPower f (x j) (e j)
def value {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n)
   (x:Fin r → Fin n) (p:Zhs r):ℝ:=
 (p.map fun a=>eval v a.1*monomial f x a.2).sum
abbrev eval_monomial {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n)
   (e:Z5 r)
   (he : ∀ j,eval v (reduceCode (e j).a (e j).b (e j).d)=∑ i,pointPower f i (e j)) :
   eval v (Z6c e)=∑ x:Fin r → Fin n,monomial f x e:=by
 simp only [Z6c,Z3f,List.map_ofFn,List.prod_ofFn,
   Function.comp_apply,he]
 exact Fintype.prod_sum (fun j i=>pointPower f i (e j))
abbrev eval_integral {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n) (p:Zhs r)
   (hp : ∀ a ∈ p,∀ j,
     eval v (reduceCode (a.2 j).a (a.2 j).b (a.2 j).d)=∑ i,pointPower f i (a.2 j)) :
   eval v (Fg.integral p)=∑ x:Fin r → Fin n,value v f x p:=by
 rw [Fg.integral,Z2x]
 revert hp
 induction p with
 | nil=>intro hp;simp [value]
 | cons a p ih=>
   intro hp
   have ht:=ih (fun b hb=>hp b (by simp [hb]))
   simp only [List.map_cons,List.sum_cons,eval_mul]
   rw [eval_monomial v f a.2 (hp a (by simp)),ht]
   simp only [value,List.map_cons,List.sum_cons,Finset.sum_add_distrib,←Finset.mul_sum]
def environment {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i:ℕ):ℝ:=
 if i<31 then v i else
   if hj:(i-31)/3<r then
     f (x ⟨(i-31)/3,hj⟩) ⟨(i-31)%3,Nat.mod_lt _ (by norm_num)⟩
   else 0
abbrev Z2t {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (i:ℕ) (hi:i<31):environment f v x i=v i:=by
 simp only [environment,if_pos hi]
abbrev Z2s {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r) (k:Fin 3) :
   environment f v x (31+3*j.val+k.val)=f (x j) k:=by
 have hn : ¬31+3*j.val+k.val<31:=by omega
 have hd:(31+3*j.val+k.val-31)/3=j.val:=by omega
 have hm:(31+3*j.val+k.val-31)%3=k.val:=by omega
 simp only [environment,if_neg hn,hd,hm,dif_pos j.isLt]
abbrev Z2u {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment f v x (31+3*j.val)=f (x j) 0:=by
 simpa only [Fin.val_zero,Nat.add_zero] using Z2s f v x j (0:Fin 3)
abbrev Z2v {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment f v x (32+3*j.val)=f (x j) 1:=by
 have h:=Z2s f v x j (1:Fin 3)
 rw [show 31+3*j.val+(1:Fin 3).val=32+3*j.val by omega] at h
 exact h
abbrev environment_u {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r):environment f v x (33+3*j.val)=f (x j) 2:=by
 have h:=Z2s f v x j (2:Fin 3)
 rw [show 31+3*j.val+(2:Fin 3).val=33+3*j.val by omega] at h
 exact h
abbrev Z28 {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (j:Fin r) (e:Zht) :
   ((Z26 j.val e).map (environment f v x)).prod=pointPower f (x j) e:=by
 simp only [Z26,List.map_append,List.prod_append,List.map_replicate,
   List.prod_replicate,Z2u,Z2v,environment_u,pointPower]
abbrev Z2a {n r:ℕ} (f:PointMap n) (v:ℕ → ℝ)
   (x:Fin r → Fin n) (e:Z5 r) :
   ((Z27 e).map (environment f v x)).prod=monomial f x e:=by
 simp only [Z27,List.map_flatten,List.prod_flatten,List.map_map,
   List.map_ofFn,List.prod_ofFn,Function.comp_apply,Z28,monomial]
abbrev eval_encode {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n) (x:Fin r → Fin n)
   (p:Zhs r) (hp : ∀ a ∈ p,Bounded 31 a.1) :
   eval (environment f v x) (Fg.encode p)=value v f x p:=by
 rw [Fg.encode,Z2x]
 simp only [List.map_map,Function.comp_apply]
 unfold value
 congr 1
 apply List.map_congr_left
 intro a ha
 change eval (environment f v x) (mul a.1 [(Z27 a.2,1)])=
   eval v a.1*monomial f x a.2
 have hc:eval (environment f v x) a.1=eval v a.1:=
   Z33 _ _ 31 _ (fun i hi=>Z2t f v x i hi) (hp a ha)
 rw [eval_mul,hc]
 simp only [eval_cons,eval_nil,Rat.cast_one,one_mul,add_zero,Z2a]
abbrev Z5c {n r:ℕ} (v:ℕ → ℝ) (f:PointMap n)
   (p:Zhs r) (q:Zhr)
   (hreduce : ∀ a ∈ p,∀ j,
     eval v (reduceCode (a.2 j).a (a.2 j).b (a.2 j).d)=∑ i,pointPower f i (a.2 j))
   (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck:Fg.encode p=q) :
   eval v (Fg.integral p)=
     ∑ x:Fin r → Fin n,eval (environment f v x) q:=by
 rw [eval_integral v f p hreduce]
 apply Finset.sum_congr rfl
 intro x hx
 rw [←hcheck,eval_encode v f x p hcoefficients]
end FI
namespace FC
open FV FU Fg
def Circle.pointMap {n:ℕ} (c:Circle n):FI.PointMap n:=
 fun i=> ![c.x i,c.y i,0]
abbrev Z5c {n r:ℕ} (c:Circle n) (v:ℕ → ℝ)
   (hv : ∀ i,i<30 → v i=c.raw i) (p:Zhs r) (q:Zhr)
   (hdegree : ∀ a ∈ p,∀ j,(a.2 j).degree ≤ 8)
   (hxy : ∀ a ∈ p,∀ j,(a.2 j).d=0)
   (hcoefficients : ∀ a ∈ p,Bounded 31 a.1) (hcheck:Fg.encode p=q) :
   eval v (Fg.integral p)=
     ∑ x:Fin r → Fin n,eval (FI.environment c.pointMap v x) q:=by
 apply FI.Z5c v c.pointMap p q ?_ hcoefficients hcheck
 intro a ha j
 have hd:=hxy a ha j
 have hdeg:=hdegree a ha j
 have hm:=Z3h c v hv (a.2 j).a (a.2 j).b (by
   unfold Zht.degree at hdeg
   omega)
 rw [hd]
 simpa [FI.pointPower,Circle.pointMap,hd,moment] using hm
end FC
namespace Fj
def pairEquiv (α:Type*):(Fin 2 → α) ≃ α × α where
 toFun f:=(f 0,f 1)
 invFun a:= ![a.1,a.2]
 left_inv f:=by funext i;fin_cases i <;> rfl
 right_inv a:=by cases a;rfl
def tripleEquiv (α:Type*):(Fin 3 → α) ≃ α × α × α where
 toFun f:=(f 0,f 1,f 2)
 invFun a:= ![a.1,a.2.1,a.2.2]
 left_inv f:=by funext i;fin_cases i <;> rfl
 right_inv a:=by cases a with | mk a bc=>cases bc;rfl
abbrev sum_pair {α:Type*} [Fintype α] (f:(Fin 2 → α) → ℝ) :
   (∑ x,f x)=∑ a:α,∑ b:α,f ![a,b]:=by
 have h:=((pairEquiv α).symm.sum_comp f).symm
 change (∑ x,f x)=∑ ab:α × α,f ![ab.1,ab.2] at h
 simpa only [Fintype.sum_prod_type] using h
abbrev sum_triple {α:Type*} [Fintype α] (f:(Fin 3 → α) → ℝ) :
   (∑ x,f x)=∑ a:α,∑ b:α,∑ c:α,f ![a,b,c]:=by
 have h:=((tripleEquiv α).symm.sum_comp f).symm
 change (∑ x,f x)=∑ abc:α × α × α,f ![abc.1,abc.2.1,abc.2.2] at h
 simpa only [Fintype.sum_prod_type] using h
end Fj
namespace FB
open FC FV FU FP FK
def affinity {n:ℕ} (c:Circle n) (i j:Fin n):ℝ:=
 (1+c.x i*c.x j+c.y i*c.y j)/2
def powerSum {n:ℕ} (c:Circle n) (p:ℝ):ℝ:=
 ∑ i,∑ j,(affinity c i j)^(p/2)
def excess {n:ℕ} (c:Circle n) (p:ℝ):ℝ:=
 powerSum c p-((n:ℝ)^2+1)/2
abbrev Za {n:ℕ} (c:Circle n) (i j:Fin n) :
   0 ≤ affinity c i j ∧ affinity c i j ≤ 1:=by
 have h:=abs_le.mp (FT.Z1z (c.unit i) (c.unit j))
 unfold affinity
 constructor <;> linarith
abbrev Zc {n:ℕ} (c:Circle n) (i:Fin n):affinity c i i=1:=by
 unfold affinity
 nlinarith [c.unit i]
abbrev Zb {n:ℕ} (c:Circle n) (i j:Fin n):affinity c i j=affinity c j i:=by
 unfold affinity
 ring
abbrev Zb7 {n:ℕ} (c:Circle n) :
   (∑ i,∑ j,affinity c i j)=((n:ℝ)^2+c.S)/2:=by
 have hx:(∑ i,∑ j,c.x i*c.x j)=c.X^2:=by
   rw [←Finset.sum_mul_sum]
   simp only [Circle.X,Circle.moment,pow_one,pow_zero,mul_one,pow_two]
 have hy:(∑ i,∑ j,c.y i*c.y j)=c.Y^2:=by
   rw [←Finset.sum_mul_sum]
   simp only [Circle.Y,Circle.moment,pow_one,pow_zero,one_mul,pow_two]
 simp only [affinity,←Finset.sum_div,Finset.sum_add_distrib]
 rw [hx,hy]
 simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Circle.S]
 ring
abbrev Z84 {p t:ℝ} (hp:0 < p) (hp2:p ≤ 2)
   (ht:0 ≤ t) (ht1:t ≤ 1):t ≤ t^(p/2):=by
 rcases ht.eq_or_lt with hz | ht
 · subst t
   rw [Real.zero_rpow (by linarith:p/2 ≠ 0)]
 · calc
     t=t^(1:ℝ):=(Real.rpow_one t).symm
     _ ≤ t^(p/2):=Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
abbrev first_bound {n:ℕ} (c:Circle n) {p:ℝ} (hp:0 < p) (hp2:p ≤ 2)
   (hE:excess c p ≤ 0):c.S ≤ 1:=by
 have hs:(∑ i,∑ j,affinity c i j) ≤ powerSum c p:=by
   exact Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>
     Z84 hp hp2 (Za c i j).1 (Za c i j).2))
 rw [Zb7] at hs
 unfold excess at hE
 linarith
abbrev Z2w {n r:ℕ} (c:Circle n) (v:ℕ → ℝ) (x:Fin r → Fin n)
   (i j:Fin r) :
   eval (FI.environment c.pointMap v x) (Z14 i j)=affinity c (x i) (x j):=by
 simp only [Z14,eval_scale,Z2x,List.map_cons,List.map_nil,
   List.sum_cons,List.sum_nil,add_zero,eval_mul,eval_const,eval_var,
   FI.Z2u,FI.Z2v]
 norm_num [Circle.pointMap,affinity]
 ring
abbrev entropy_sum {n:ℕ} (c:Circle n) :
   eval c.raw FX.entropy=∑ i,∑ j,FW.logFive (affinity c i j):=by
 have h:=FC.Z5c c c.raw (fun i hi=>rfl)
   Fh.logFive _ Fh.Z5u Fh.Z5x
   Fh.Z5t Fh.Z5v
 rw [FX.Z5w,FX.Z2n,Fj.sum_pair] at h
 simpa only [Z3a,Z2w,Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev j2_sum {n:ℕ} (c:Circle n) :
   eval c.raw FX.j2=∑ i,∑ j,affinity c i j*(1-affinity c i j)^2:=by
 have h:=FC.Z5c c c.raw (fun i hi=>rfl)
   Fh.jTwo _ Fh.jTwo_degree Fh.Z5j
   Fh.Z5g Fh.Z5h
 rw [FX.Z5i,FX.Z5e,Fj.sum_pair] at h
 simpa only [eval_mul,Z3e,Z3n,eval_const,Z2w,
   Rat.cast_one,Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev qSeven_sum {n:ℕ} (c:Circle n) :
   eval c.raw FX.qSevenRaw=∑ i,∑ j,
     F6.lowerKernel (11/100) (affinity c i j):=by
 have h:=FC.Z5c c c.raw (fun i hi=>rfl)
   Fh.qSeven _ Fh.Z8h Fh.Z8k
   Fh.Z8g Fh.Z8i
 rw [FX.Z8j,Fj.sum_pair] at h
 simpa only [Z2z,eval_const,Z2w,Rat.cast_div,Rat.cast_ofNat,
   Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev Z2r {n:ℕ} (c:Circle n) {p d:ℝ}
   (hp:0 < p) (hd:0 ≤ d) (hd1:d < 1) (hpd:p/2 ≤ 1-d) :
   (c.S-1)/2+d*eval c.raw FX.entropy ≤ excess c p:=by
 have hpw (i j:Fin n) :
     affinity c i j+d*FW.logFive (affinity c i j) ≤ (affinity c i j)^(p/2):=by
   have h:=FW.Z85
     (Za c i j).1 (Za c i j).2
     (d:=2*d) (by linarith) (by linarith)
   have hpow:(affinity c i j)^(1-d) ≤ (affinity c i j)^(p/2):=by
     rcases (Za c i j).1.eq_or_lt with hz | ht
     · rw [←hz,Real.zero_rpow (by linarith:1-d ≠ 0),Real.zero_rpow (by linarith:p/2 ≠ 0)]
     · exact Real.rpow_le_rpow_of_exponent_ge ht (Za c i j).2 hpd
   have h':affinity c i j+d*FW.logFive (affinity c i j) ≤
       (affinity c i j)^(1-d):=by convert h using 1 <;> ring
   exact h'.trans hpow
 have hs:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>
   Finset.sum_le_sum (fun j (_:j ∈ Finset.univ)=>hpw i j))
 simp only [Finset.sum_add_distrib,←Finset.mul_sum] at hs
 rw [Zb7,←entropy_sum] at hs
 unfold excess powerSum
 linarith
abbrev Z4b (c:Circle 5) {p:ℝ} (hp:0 < p) (hpu:p ≤ 8/5) :
   (c.S-1)/2+eval c.raw FX.entropy/5+eval c.raw FX.j2/50 ≤ excess c p:=by
 have hs:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>
   Finset.sum_le_sum (fun j (_:j ∈ Finset.univ)=>
     FW.Z4c hp hpu
       (Za c i j).1 (Za c i j).2))
 simp only [Finset.sum_add_distrib,←Finset.sum_div] at hs
 rw [Zb7,←entropy_sum,←j2_sum] at hs
 unfold excess powerSum
 norm_num at hs ⊢
 linarith
end FB
namespace FO
abbrev Z63 {N K s D:ℝ} (hN:7 ≤ N)
   (hK0:0 ≤ K) (hKhalf:K ≤ N/2) (hs:0 ≤ s)
   (hD:(1057/6144:ℝ)*(N^2-(N-2*K)^2)-(577/15360:ℝ)*s ≤ D)
   (henergy:s+4/(3*N)*D ≤ 1):K ≤ 3/2:=by
 have hn:0 < N:=by linarith
 have hmul:=mul_le_mul_of_nonneg_left henergy (show 0 ≤ 3*N by positivity)
 have hform:3*N*(s+4/(3*N)*D)=3*N*s+4*D:=by field_simp [hn.ne'] <;> ring
 rw [hform] at hmul
 have hcoef:0 ≤ (11520*N-577)*s:=mul_nonneg (by linarith) hs
 have hquad:1057*K*(N-K) ≤ 1152*N:=by nlinarith
 by_contra h
 have hk:3/2 < K:=lt_of_not_ge h
 have hp:0 < (K-3/2)*(N-K-3/2):=mul_pos (by linarith) (by linarith)
 nlinarith
end FO
namespace FA
open FC FB FV
abbrev Z4 {n:ℕ} (c:Circle n):0 ≤ c.S:=by unfold Circle.S;positivity
abbrev five (c:Circle 5) (hKhalf:c.K ≤ 5/2) {p:ℝ}
   (hp:0 < p) (hpu:p ≤ 8/5):0 ≤ excess c p:=by
 by_contra hbad
 have hE:excess c p ≤ 0:=le_of_lt (lt_of_not_ge hbad)
 have hS:=first_bound c hp (by linarith) hE
 have hH:=Ff.rough_lower c
 have hJ:=Ff.Z5f c (by decide) hS
 have hP:=Z4b c hp hpu
 have hS0:=Z4 c
 have hK0:=c.Z2
 have hminorLower : -1/2+(5477/38400:ℝ)*c.K*(5-c.K)-(9/1600:ℝ)*c.K ≤ excess c p:=by
   norm_num at hH hJ
   nlinarith
 have hminor:=F2.Z2q hKhalf hE hminorLower
 have hHref:=Ff.Z90 c (by decide) hS
 have hOdd:1 ≤ c.S+c.K:=by
   have h:=c.Z6r (by decide)
   unfold Circle.S
   nlinarith [sq_nonneg c.Y]
 have hmargin:=F2.Z2i hK0 hminor hOdd hHref hJ hP
 nlinarith
abbrev seven_minor (c:Circle 7) (hKhalf:c.K ≤ 7/2) {p:ℝ}
   (hp:0 < p) (hpu:p ≤ 89/50) (hE:excess c p ≤ 0):c.K ≤ 9/8:=by
 have hP:=Z2r c hp (d:=11/100) (by norm_num) (by norm_num) (by linarith)
 have hH:=Ff.rough_lower c
 have hS0:=Z4 c
 have hLower : -1/2+(11627/153600:ℝ)*c.K*(7-c.K) ≤ excess c p:=by
   norm_num at hH
   nlinarith
 exact F3.Z61 hKhalf hE hLower
abbrev Zc8 {n:ℕ} (c:Circle n) (hn:7 ≤ n)
   (hKhalf:c.K ≤ (n:ℝ)/2) {p:ℝ}
   (hp:0 < p) (hpu:p ≤ 2-4/(3*(n:ℝ))) (hE:excess c p ≤ 0):c.K ≤ 3/2:=by
 have hnr:(7:ℝ) ≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 have hd:0 ≤ (2/(3*(n:ℝ)):ℝ):=by positivity
 have hd1:(2/(3*(n:ℝ)):ℝ) < 1:=by
   apply (div_lt_one (by positivity)).mpr
   linarith
 have hr:(4/(3*(n:ℝ)):ℝ)=2*(2/(3*(n:ℝ))):=by ring
 have hP:=Z2r c hp hd hd1 (by rw [hr] at hpu;linarith:p/2 ≤ 1-2/(3*(n:ℝ)))
 have hH:=Ff.rough_lower c
 have hD:(1057/6144:ℝ)*((n:ℝ)^2-((n:ℝ)-2*c.K)^2)-(577/15360:ℝ)*c.S ≤
     eval c.raw FX.entropy:=by nlinarith
 have henergy:c.S+4/(3*(n:ℝ))*eval c.raw FX.entropy ≤ 1:=by
   rw [hr]
   nlinarith only [hP,hE]
 exact FO.Z63 hnr c.Z2 hKhalf (Z4 c) hD henergy
abbrev Z3x {n:ℕ} (c:Circle n) (hn:Odd n) (hn7:7 ≤ n)
   (hKhalf:c.K ≤ (n:ℝ)/2) {p:ℝ} (hp:0 < p) (hp2:p < 2)
   (hsize:1 ≤ (1-p/2)*((n:ℝ)-2)):0 ≤ excess c p:=by
 by_contra hbad
 have hE:excess c p ≤ 0:=le_of_lt (lt_of_not_ge hbad)
 let d:ℝ:=1-p/2
 have hd:0 < d:=by dsimp [d];linarith
 have hd1:d < 1:=by dsimp [d];linarith
 have hnr:(7:ℝ) ≤ n:=by exact_mod_cast hn7
 have hn0:(0:ℝ) < n:=by linarith
 have hdN:(2/(3*(n:ℝ)):ℝ) ≤ d:=by
   apply (div_le_iff₀ (by positivity)).mpr
   change 1 ≤ d*((n:ℝ)-2) at hsize
   nlinarith
 have hpu:p ≤ 2-4/(3*(n:ℝ)):=by
   rw [show (4/(3*(n:ℝ)):ℝ)=2*(2/(3*(n:ℝ))) by ring]
   dsimp [d] at hdN
   linarith
 have hS:=first_bound c hp (by linarith) hE
 have hminor:=Zc8 c hn7 hKhalf hp hpu hE
 have hP:=Z2r c hp hd.le hd1 (by dsimp [d];linarith)
 have hH:=Ff.Z90 c hn hS
 have hOdd:1 ≤ c.S+c.K:=by
   have h:=c.Z6r hn
   unfold Circle.S
   nlinarith [sq_nonneg c.Y]
 have hLow:=FH.Z3v hd.le c.Z2 hminor hOdd hH hP
 have hcoef:0 ≤ -1/2+d*((1057/1536:ℝ)*((n:ℝ)-3/2)-(2043/5120:ℝ)):=by
   change 1 ≤ d*((n:ℝ)-2) at hsize
   nlinarith
 have hnon:=mul_nonneg c.Z2 hcoef
 nlinarith
end FA
namespace F0
abbrev Configuration (n:ℕ):=Fin n → Fin 2 → ℝ
def unit {n:ℕ} (X:Configuration n):Prop:=
 ∀ i,∑ c:Fin 2,X i c^2=1
def dot {n:ℕ} (X:Configuration n) (i j:Fin n):ℝ:=
 ∑ c:Fin 2,X i c*X j c
def potential {n:ℕ} (p:ℝ) (X:Configuration n):ℝ:=
 ∑ i,∑ j ∈ Finset.univ.erase i,|dot X i j|^p
abbrev unit_two {n:ℕ} {X:Configuration n} (hX:unit X) (i:Fin n) :
   X i 0^2+X i 1^2=1:=by
 simpa only [Fin.sum_univ_two] using hX i
abbrev dot_two {n:ℕ} (X:Configuration n) (i j:Fin n) :
   dot X i j=X i 0*X j 0+X i 1*X j 1:=by
 simp only [dot,Fin.sum_univ_two]
abbrev dot_self {n:ℕ} {X:Configuration n} (hX:unit X) (i:Fin n) :
   dot X i i=1:=by
 simpa only [dot,←pow_two] using hX i
abbrev dot_bound {n:ℕ} {X:Configuration n} (hX:unit X) (i j:Fin n) :
   |dot X i j| ≤ 1:=by
 rw [dot_two]
 exact FT.Z1z (unit_two hX i) (unit_two hX j)
abbrev offdiag_sum {n:ℕ} (f:Fin n → Fin n → ℝ) :
   (∑ i,∑ j ∈ Finset.univ.erase i,f i j)=
     (∑ i,∑ j,f i j)-∑ i,f i i:=by
 have he (i:Fin n):(∑ j ∈ Finset.univ.erase i,f i j)=
     (∑ j,f i j)-f i i:=by
   have h:=Finset.sum_erase_add Finset.univ (f i) (Finset.mem_univ i)
   linarith
 simp_rw [he]
 rw [Finset.sum_sub_distrib]
abbrev Z83 {n:ℕ} {X:Configuration n} (hX:unit X) (p:ℝ) :
   potential p X=(∑ i,∑ j,(dot X i j^2)^(p/2))-(n:ℝ):=by
 simp_rw [potential,←FT.Za3]
 rw [offdiag_sum]
 simp only [dot_self hX,one_pow,Real.one_rpow,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul,mul_one]
abbrev Z81 {n:ℕ} {X:Configuration n} (hX:unit X)
   {p q:ℝ} (hp:0 < p) (hpq:p ≤ q):potential q X ≤ potential p X:=by
 apply Finset.sum_le_sum
 intro i hi
 apply Finset.sum_le_sum
 intro j hj
 have hd:=dot_bound hX i j
 by_cases hz:dot X i j=0
 · simp only [hz,abs_zero,Real.zero_rpow (by linarith:q ≠ 0),Real.zero_rpow hp.ne',le_refl]
 · exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hz) hd hpq
abbrev Z12 {n:ℕ} {X:Configuration n} (hX:unit X) :
   ∃ x y:Fin n → ℝ,
     (∀ i,(x i)^2+(y i)^2=1) ∧
     (∑ i,x i*y i)=0 ∧ (∑ i,(y i)^2) ≤ (n:ℝ)/2 ∧
     ∀ i j,(dot X i j)^2=(1+x i*x j+y i*y j)/2:=by
 let z:Fin n → ℂ:=fun i=>
   ((X i 0^2-X i 1^2:ℝ):ℂ)+Complex.I*((2*X i 0*X i 1:ℝ):ℂ)
 have hz (i:Fin n) : ‖z i‖=1:=by
   have hc:=FT.Z22 (unit_two hX i)
   have hs:=Complex.sq_norm (z i)
   have hnorm:Complex.normSq (z i)=1:=by
     simpa only [z,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.I_mul_re,
       Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add,pow_two] using hc
   have hsq : ‖z i‖^2=1:=by
     exact hs.trans hnorm
   nlinarith [norm_nonneg (z i),sq_nonneg (‖z i‖-1)]
 obtain ⟨w,hw,hc,hm,hK⟩:=FT.Z10 z hz
 refine ⟨fun i=>(w*z i).re,fun i=>(w*z i).im,hc,hm,hK,?_⟩
 intro i j
 have hr:=FT.Z9v w (z i) (z j) hw
 have hd:=FT.doubled_dot (unit_two hX i) (unit_two hX j)
 have hre (i:Fin n):(z i).re=X i 0^2-X i 1^2:=by
   simp only [z,Complex.add_re,Complex.I_mul_re,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero]
 have him (i:Fin n):(z i).im=2*X i 0*X i 1:=by
   simp only [z,Complex.add_im,Complex.I_mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_add]
 rw [hre,him,hre,him] at hr
 rw [dot_two]
 nlinarith
end F0
namespace F0
abbrev Point:=Fin 2 → ℝ
def pointUnit (u:Point):Prop:= ∑ c,u c^2=1
def pointKernel (p:ℝ) (u v:Point):ℝ:= |∑ c,u c*v c|^p
def clusters (k:ℕ) (u v w:Point):Configuration (k+k+1):=
 Fin.cons u (Fin.append (fun _:Fin k=>v) (fun _:Fin k=>w))
abbrev Zb8 (k:ℕ) (u v w:Point) (f:Point → ℝ) :
   (∑ i,f (clusters k u v w i))=f u+(k:ℝ)*f v+(k:ℝ)*f w:=by
 simp only [clusters,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
 rw [Fin.sum_univ_add]
 simp only [Fin.append_left,Fin.append_right,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,nsmul_eq_mul]
 ring
abbrev Zc9 (k:ℕ) (u v w:Point) (hu:pointUnit u)
   (hv:pointUnit v) (hw:pointUnit w):unit (clusters k u v w):=by
 intro i
 refine Fin.cases ?_ (fun j=> ?_) i
 · simpa only [clusters,Fin.cons_zero,pointUnit] using hu
 · refine Fin.addCases (fun j=> ?_) (fun j=> ?_) j
   · simpa only [clusters,Fin.cons_succ,Fin.append_left,pointUnit] using hv
   · simpa only [clusters,Fin.cons_succ,Fin.append_right,pointUnit] using hw
abbrev Z7d (p:ℝ) (u v:Point):pointKernel p u v=pointKernel p v u:=by
 simp only [pointKernel,mul_comm]
abbrev Z7e (p:ℝ) (u:Point) (hu:pointUnit u):pointKernel p u u=1:=by
 have hself:(∑ c,u c*u c)=1:=by simpa only [←pow_two,pointUnit] using hu
 simp only [pointKernel,hself,abs_one,Real.one_rpow]
abbrev Z80 {n:ℕ} {X:Configuration n} (hX:unit X) (p:ℝ) :
   potential p X=(∑ i,∑ j,pointKernel p (X i) (X j))-(n:ℝ):=by
 unfold potential
 rw [offdiag_sum]
 have hself:(∑ i,|dot X i i|^p)=(n:ℝ):=by
   simp only [dot_self hX,abs_one,Real.one_rpow,Finset.sum_const,Finset.card_univ,
     Fintype.card_fin,nsmul_eq_mul,mul_one]
 rw [hself]
 rfl
abbrev Z82 (k:ℕ) (u v w:Point) (hu:pointUnit u)
   (hv:pointUnit v) (hw:pointUnit w) (p:ℝ) :
   potential p (clusters k u v w)=2*(k:ℝ)*(k-1)+
     2*(k:ℝ)*(pointKernel p u v+pointKernel p u w)+
     2*(k:ℝ)^2*pointKernel p v w:=by
 rw [Z80 (Zc9 k u v w hu hv hw)]
 rw [Zb8 k u v w (fun a=> ∑ j,pointKernel p a (clusters k u v w j))]
 simp_rw [Zb8]
 rw [Z7e p u hu,Z7e p v hv,Z7e p w hw,
   Z7d p v u,Z7d p w u,Z7d p w v]
 push_cast
 ring
def axis0:Point:= ![1,0]
def axis1:Point:= ![0,1]
def plusPoint (a b:ℝ):Point:= ![a,b]
def minusPoint (a b:ℝ):Point:= ![a,-b]
abbrev axis0_unit:pointUnit axis0:=by norm_num [pointUnit,axis0,Fin.sum_univ_two]
abbrev axis1_unit:pointUnit axis1:=by norm_num [pointUnit,axis1,Fin.sum_univ_two]
abbrev Z7c {a b:ℝ} (h:a^2+b^2=1):pointUnit (plusPoint a b):=by
 simpa [pointUnit,plusPoint,Fin.sum_univ_two] using h
abbrev Z64 {a b:ℝ} (h:a^2+b^2=1):pointUnit (minusPoint a b):=by
 simpa [pointUnit,minusPoint,Fin.sum_univ_two] using h
abbrev Zi (k:ℕ) {p:ℝ} (hp:0 < p) :
   potential p (clusters k axis0 axis0 axis1)=2*(k:ℝ)^2:=by
 rw [Z82 k axis0 axis0 axis1 axis0_unit axis0_unit axis1_unit]
 norm_num [pointKernel,axis0,axis1,Fin.sum_univ_two,Real.zero_rpow hp.ne']
 ring
abbrev Zb9 (k:ℕ) {a b:ℝ} (h:a^2+b^2=1) (p:ℝ) :
   potential p (clusters k axis0 (plusPoint a b) (minusPoint a b))=
     2*(k:ℝ)*(k-1)+4*(k:ℝ)*|a|^p+2*(k:ℝ)^2*|a^2-b^2|^p:=by
 rw [Z82 k axis0 (plusPoint a b) (minusPoint a b) axis0_unit
   (Z7c h) (Z64 h)]
 have h1:pointKernel p axis0 (plusPoint a b)=|a|^p:=by
   simp [pointKernel,axis0,plusPoint,Fin.sum_univ_two]
 have h2:pointKernel p axis0 (minusPoint a b)=|a|^p:=by
   simp [pointKernel,axis0,minusPoint,Fin.sum_univ_two]
 have h3:pointKernel p (plusPoint a b) (minusPoint a b)=|a^2-b^2|^p:=by
   have he:(∑ c,plusPoint a b c*minusPoint a b c)=a^2-b^2:=by
     norm_num [plusPoint,minusPoint,Fin.sum_univ_two]
     ring
   simp only [pointKernel,he]
 rw [h1,h2,h3]
 ring
abbrev Zbo (k:ℕ) (hk:1 ≤ k) :
   ∃ X:Configuration (k+k+1),unit X ∧ potential 2 X < 2*(k:ℝ)^2:=by
 have hkp:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
 have hk1:(1:ℝ) ≤ k:=by exact_mod_cast hk
 have hkn:(k:ℝ) ≠ 0:=hkp.ne'
 let a:ℝ:=Real.sqrt ((2*(k:ℝ)-1)/(4*(k:ℝ)))
 let b:ℝ:=Real.sqrt ((2*(k:ℝ)+1)/(4*(k:ℝ)))
 have ha:a^2=(2*(k:ℝ)-1)/(4*(k:ℝ)):=
   Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
 have hb:b^2=(2*(k:ℝ)+1)/(4*(k:ℝ)):=Real.sq_sqrt (by positivity)
 have hc:a^2+b^2=1:=by rw [ha,hb];field_simp [hkn] <;> ring
 refine ⟨clusters k axis0 (plusPoint a b) (minusPoint a b),
   Zc9 k _ _ _ axis0_unit (Z7c hc) (Z64 hc),?_⟩
 have he:=Zb9 k hc (2:ℝ)
 have hr (r:ℝ) : |r|^(2:ℝ)=r^2:=by
   simpa only [Real.rpow_two,sq_abs] using (Real.rpow_two |r|)
 rw [hr,hr,ha,hb] at he
 have hid:2*(k:ℝ)*(k-1)+4*(k:ℝ)*((2*(k:ℝ)-1)/(4*(k:ℝ)))+
     2*(k:ℝ)^2*((2*(k:ℝ)-1)/(4*(k:ℝ))-(2*(k:ℝ)+1)/(4*(k:ℝ)))^2=
     2*(k:ℝ)^2-1/2:=by field_simp [hkn] <;> ring
 rw [hid] at he
 linarith
end F0
namespace Fl
open Real
abbrev Z40 (x:ℝ) (hx:x < 1) :
   exp x ≤ (1-x)⁻¹:=by
 have hp:0 < 1-x:=by linarith
 apply (le_log_iff_exp_le (inv_pos.mpr hp)).mp
 rw [log_inv]
 linarith [log_le_sub_one_of_pos hp]
abbrev Z5z:log 2 ≤ (7/10:ℝ):=by
 linarith [log_two_lt_d9]
abbrev Z5l {m:ℝ} (hm:256 ≤ m) :
   log m/m ≤ (7/320:ℝ):=by
 have he:exp 1 ≤ (256:ℝ):=by linarith [exp_one_lt_three]
 have hmono:log m/m ≤ log (256:ℝ)/256:=
   log_div_self_antitoneOn he (he.trans hm) hm
 have h256:log (256:ℝ) = 8*log 2:=by
   rw [show (256:ℝ) = 2^8 by norm_num,log_pow]
   norm_num
 rw [h256] at hmono
 nlinarith [Z5z]
abbrev Z4a {m:ℝ} (hm:256 ≤ m) :
   m^(4/(3*m)) ≤ (240/233:ℝ):=by
 have hp:0 < m:=by linarith
 have hlog:log m*(4/(3*m)) ≤ (7/240:ℝ):=by
   calc
     log m*(4/(3*m)) = (4/3:ℝ)*(log m/m):=by field_simp <;> ring
     _ ≤ (4/3:ℝ)*(7/320):=mul_le_mul_of_nonneg_left (Z5l hm) (by norm_num)
     _ = 7/240:=by norm_num
 rw [rpow_def_of_pos hp]
 calc
   exp (log m*(4/(3*m))) ≤ exp (7/240):=exp_le_exp.mpr hlog
   _ ≤ (1-(7/240:ℝ))⁻¹:=Z40 _ (by norm_num)
   _ = 240/233:=by norm_num
abbrev Z8y {m:ℝ} (hm:256 ≤ m) :
   0 < 1/m ∧ 1/m ≤ (1/256:ℝ):=by
 have hp:0 < m:=by linarith
 exact ⟨one_div_pos.mpr hp,one_div_le_one_div_of_le (by norm_num) hm⟩
abbrev Zad {m:ℝ} (hm:256 ≤ m) :
   log (2*m/(m-1)) ≤ (359/510:ℝ):=by
 have hp:0 < m-1:=by linarith
 have hi:1/(m-1) ≤ (1/255:ℝ):=
   one_div_le_one_div_of_le (by norm_num) (by linarith)
 have hid:2*m/(m-1) = 2*(1+1/(m-1)):=by field_simp <;> ring
 rw [hid,log_mul (by norm_num) (by positivity)]
 have hl:=log_le_sub_one_of_pos (show 0 < 1+1/(m-1) by positivity)
 linarith [Z5z]
abbrev Zae {m:ℝ} (hm:256 ≤ m) :
   (2*m/(m-1))^(2/(3*m)) ≤ 1+(471/1000:ℝ)*(1/m):=by
 have hp:0 < m:=by linarith
 have hp1:0 < m-1:=by linarith
 obtain ⟨hx0,hx⟩ :=Z8y hm
 have hlog:log (2*m/(m-1))*(2/(3*m)) ≤ (359/765:ℝ)*(1/m):=by
   calc
     log (2*m/(m-1))*(2/(3*m)) ≤ (359/510:ℝ)*(2/(3*m)):=
       mul_le_mul_of_nonneg_right (Zad hm) (by positivity)
     _ = (359/765:ℝ)*(1/m):=by ring
 have hsmall:(359/765:ℝ)*(1/m) < 1:=by nlinarith
 have hpoly:0 ≤ (1/m)*((471/1000:ℝ)-359/765-(359/765)*(471/1000)*(1/m)):=by
   apply mul_nonneg hx0.le
   nlinarith
 have hden:0 < 1-(359/765:ℝ)*(1/m):=by linarith
 have hinv:(1-(359/765:ℝ)*(1/m))⁻¹ ≤ 1+(471/1000:ℝ)*(1/m):=by
   rw [←one_div]
   apply (div_le_iff₀ hden).mpr
   nlinarith [hpoly]
 rw [rpow_def_of_pos (by positivity)]
 exact (exp_le_exp.mpr hlog).trans ((Z40 _ hsmall).trans hinv)
abbrev Z41 {m:ℝ} (hm:256 ≤ m) :
   (m-3)/(2*m^2)*m^(4/(3*m)) +
     (1-1/m)*(2*m/(m-1))^(2/(3*m)) < 1:=by
 have hp:0 < m:=by linarith
 obtain ⟨hx0,hx⟩ :=Z8y hm
 have hcoef:0 ≤ (m-3)/(2*m^2):=div_nonneg (by linarith) (by positivity)
 have hcoef2:(m-3)/(2*m^2) ≤ (1/m)/2:=by
   calc
     (m-3)/(2*m^2) ≤ m/(2*m^2):=
       div_le_div_of_nonneg_right (by linarith) (by positivity)
     _ = (1/m)/2:=by field_simp <;> ring
 have hfirst:(m-3)/(2*m^2)*m^(4/(3*m)) ≤ (120/233:ℝ)*(1/m):=by
   calc
     (m-3)/(2*m^2)*m^(4/(3*m)) ≤ (m-3)/(2*m^2)*(240/233:ℝ):=
       mul_le_mul_of_nonneg_left (Z4a hm) hcoef
     _ ≤ ((1/m)/2)*(240/233:ℝ):=
       mul_le_mul_of_nonneg_right hcoef2 (by norm_num)
     _ = (120/233:ℝ)*(1/m):=by ring
 have hsecond:(1-1/m)*(2*m/(m-1))^(2/(3*m)) ≤
     1-(529/1000:ℝ)*(1/m):=by
   calc
     (1-1/m)*(2*m/(m-1))^(2/(3*m)) ≤
         (1-1/m)*(1+(471/1000:ℝ)*(1/m)):=
       mul_le_mul_of_nonneg_left (Zae hm) (by linarith)
     _ ≤ 1-(529/1000:ℝ)*(1/m):=by nlinarith [sq_nonneg (1/m)]
 nlinarith
end Fl
namespace Fm
open Real
abbrev Z8n {x y:ℝ} (hx:0 ≤ x) (hy:0 ≤ y)
   (m n:ℕ) (hn:0 < n) (h:x^m ≤ y^n) :
   x^((m:ℝ)/(n:ℝ)) ≤ y:=by
 apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy (by exact_mod_cast hn:0 < (n:ℝ))).mp
 rw [←Real.rpow_mul hx,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hn):(n:ℝ) ≠ 0)]
 simpa only [Real.rpow_natCast] using h
abbrev Z8o {x y:ℝ} (hx:0 ≤ x) (hy:0 ≤ y)
   (m n:ℕ) (hn:0 < n) (h:x^m < y^n) :
   x^((m:ℝ)/(n:ℝ)) < y:=by
 apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx _) hy (by exact_mod_cast hn:0 < (n:ℝ))).mp
 rw [←Real.rpow_mul hx,div_mul_cancel₀ _ (by exact_mod_cast (Nat.ne_of_gt hn):(n:ℝ) ≠ 0)]
 simpa only [Real.rpow_natCast] using h
abbrev Z75:(1/5:ℝ)^((89:ℝ)/50) < 57/1000:=by
 apply Z8o (by norm_num) (by norm_num) 89 50 (by norm_num)
 norm_num
abbrev Z76:(2/5:ℝ)^((89:ℝ)/100) < 177/400:=by
 apply Z8o (by norm_num) (by norm_num) 89 100 (by norm_num)
 norm_num
abbrev Z74:4+8*(1/5:ℝ)^((89:ℝ)/50)+8*(2/5:ℝ)^((89:ℝ)/100) < 8:=by
 linarith [Z75,Z76]
end Fm
namespace Fk
abbrev certificate (m u v:ℕ):Prop:=
 m^4 * 1000000^(3*m) ≤ u^(3*m) ∧
 (2*m)^2 * 1000000^(3*m) ≤ (m-1)^2 * v^(3*m) ∧
 (m-3)*u+2*m*(m-1)*v < 2*m*m*1000000
def dataWord:ℕ:=0x7a4b0bed459e92defb5d77a4bf3eda6de931afb7627a4ce3ee0ade9358fb8f87a4ddbee721e9396fba9a7a4ee3eedc1e93d8fbc497a4febef499e941cfbe057a50fbefba5e9462fbfd07a521bf02e9e94acfc1a97a5343f0a6de94f6fc3917a547bf122de9544fc5897a55bbf1a31e9596fc7937a5703f2279e95eafc9ae7a585bf2b09e9642fcbdc7a59c3f33e9e969efce1e7a5b33f3d1de96fcfd0757a5cbbf46a5e9760fd2e37a5e4bf5089e97c6fd5687a5ff3f5acde9832fd8057a61abf6579e98a2fdabe7a6373f7091e9918fdd927a6553f7c21e9994fe0857a674bf8829e9a14fe3977a695bf94b5e9a9cfe6cc7a6b8bfa1cde9b2afea257a6dd3faf7de9bbefeda47a7033fbdd1e9c5cff14e7a72bbfcccde9d02ff5247a7563fdc85e9db0ff92b7a7833fed05e9e6affd667a7b2bffe61e9f2f001d87a7e54010a1e9fff006887a81ac023e5ea0db00b7a7a853c03839ea1c7010b47a890c04db9ea2c30163c7a8d1c06481ea3cf01c1a7a917407cb1ea4ef022567a961c09669ea625028fa7a9b1c0b1d9ea771030107aa0840cf25ea8d9037a47aa6640ee8deaa5f03fc67aacbc11045eac09048867ab3ac1349deadd7051f77abb3c15be1eafd305c2f7ac38c18679eb2030674a7accbc1b4d9eb46d073677ad6ec1e789eb71b080ad7ae24421f39eba1d08f4b7aef0425cb1ebd7f09f7a7afd6c2a0f5ec1570b1807b0dd42ed3dec5bb0c5b77b20b43431decacf0dc917b36a43a499ed0bf0f69f7b506c41455ed7c7114a57b6f34495d1ee03b137aa7b948c52de1eea99161197bc2d45e34def79b192fc7bfdbc6bff1f08671d0567c4b1c7d2c1f1eed21dda7cb554933a1f3eb5283437d502cb0b55f6ee330e467e46b4da581fc0813d9b9800b9519f5a0682d5212884544d86b9227bbb77003
def smallData (i:ℕ):ℕ × ℕ:=
 let x:= dataWord >>> (42*i)
 (x%2097152,x/2097152%2097152)
def checkRange (j:ℕ):Prop:=
 ∀ i:Fin 18,certificate (2*(18*j+i.val)+5) (smallData (18*j+i.val)).1 (smallData (18*j+i.val)).2
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
abbrev check0:checkRange 0:=by unfold checkRange; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
abbrev check1:checkRange 1:=by unfold checkRange; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
abbrev check2:checkRange 2:=by unfold checkRange; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
abbrev check3:checkRange 3:=by unfold checkRange; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
abbrev check4:checkRange 4:=by unfold checkRange; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
abbrev check5:checkRange 5:=by unfold checkRange; decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
abbrev check6:checkRange 6:=by unfold checkRange; decide +kernel
set_option maxHeartbeats 0 in
abbrev ranges (j:Fin 7):checkRange j.val:=by
   fin_cases j
   · exact check0
   · exact check1
   · exact check2
   · exact check3
   · exact check4
   · exact check5
   · exact check6
abbrev Zay (i:Fin 126):certificate (2*i.val+5) (smallData i.val).1 (smallData i.val).2:=by
 let j:Fin 7:=⟨i.val/18,by omega⟩
 let k:Fin 18:=⟨i.val%18,by omega⟩
 have eq:i.val=18*j.val+k.val:=by dsimp [j,k];omega
 have h:=ranges j
 rw [eq]
 exact h k
end Fk
namespace Fk
abbrev Zca (m u v:ℕ) (hm:5 ≤ m) (hc:certificate m u v) :
   ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
     (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1:=by
 have hm0:(0:ℝ) < m:=by exact_mod_cast (by omega:0 < m)
 have hmr:(5:ℝ) ≤ m:=by exact_mod_cast hm
 have hm1:(0:ℝ) < (m:ℝ)-1:=by linarith
 have hm3:(0:ℝ) ≤ (m:ℝ)-3:=by linarith
 have hn:0 < 3*m:=by omega
 have hfirstInt:(m:ℝ)^4*(1000000:ℝ)^(3*m) ≤ (u:ℝ)^(3*m):=by
   exact_mod_cast hc.1
 have hfirstPower:(m:ℝ)^4 ≤ ((u:ℝ)/1000000)^(3*m):=by
   rw [div_pow]
   exact (le_div_iff₀ (by positivity)).mpr hfirstInt
 have hfirst:=Fm.Z8n hm0.le (by positivity)
   4 (3*m) hn hfirstPower
 have hfirst':(m:ℝ)^(4/(3*(m:ℝ))) ≤ (u:ℝ)/1000000:=by
   simpa only [Nat.cast_mul,Nat.cast_ofNat] using hfirst
 have hsub1:((m-1:ℕ):ℝ)=(m:ℝ)-1:=by
   simpa only [Nat.cast_one] using (Nat.cast_sub (R:=ℝ) (show (1:ℕ) ≤ m by omega))
 have hsub3:((m-3:ℕ):ℝ)=(m:ℝ)-3:=by
   simpa only [Nat.cast_ofNat] using (Nat.cast_sub (R:=ℝ) (show (3:ℕ) ≤ m by omega))
 have hsecondInt:(2*(m:ℝ))^2*(1000000:ℝ)^(3*m) ≤
     ((m:ℝ)-1)^2*(v:ℝ)^(3*m):=by
   have h:(((2*m)^2*1000000^(3*m):ℕ):ℝ) ≤
       (((m-1)^2*v^(3*m):ℕ):ℝ):=by exact_mod_cast hc.2.1
   simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,hsub1] using h
 have hsecondPower:(2*(m:ℝ)/((m:ℝ)-1))^2 ≤ ((v:ℝ)/1000000)^(3*m):=by
   rw [div_pow,div_pow]
   apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
   simpa only [mul_comm] using hsecondInt
 have hsecond:=Fm.Z8n (by positivity) (by positivity)
   2 (3*m) hn hsecondPower
 have hsecond':(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) ≤ (v:ℝ)/1000000:=by
   simpa only [Nat.cast_mul,Nat.cast_ofNat] using hsecond
 have hthird:((m:ℝ)-3)*(u:ℝ)+2*(m:ℝ)*((m:ℝ)-1)*(v:ℝ)<
     2*(m:ℝ)*(m:ℝ)*1000000:=by
   have h:((((m-3)*u+2*m*(m-1)*v):ℕ):ℝ)<((2*m*m*1000000:ℕ):ℝ):=by
     exact_mod_cast hc.2.2
   simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,hsub1,hsub3] using h
 have hp1:((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ))) ≤
     ((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000):=
   mul_le_mul_of_nonneg_left hfirst' (div_nonneg hm3 (by positivity))
 have hp2:=mul_le_mul_of_nonneg_left hsecond' (show 0 ≤ 1-1/(m:ℝ) by
   have hi:1/(m:ℝ) ≤ 1:=(div_le_one hm0).mpr (by linarith)
   linarith)
 have hrat:((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000)+
     (1-1/(m:ℝ))*((v:ℝ)/1000000)<1:=by
   apply (mul_lt_mul_iff_of_pos_right (show 0 < 2*(m:ℝ)^2*1000000 by positivity)).mp
   have hid :
       (((m:ℝ)-3)/(2*(m:ℝ)^2)*((u:ℝ)/1000000)+
         (1-1/(m:ℝ))*((v:ℝ)/1000000))*(2*(m:ℝ)^2*1000000)=
       ((m:ℝ)-3)*(u:ℝ)+2*(m:ℝ)*((m:ℝ)-1)*(v:ℝ):=by
     field_simp [hm0.ne'] <;> ring
   rw [hid]
   nlinarith only [hthird]
 linarith only [hp1,hp2,hrat]
end Fk
namespace Fk
abbrev small_upper (m:ℕ) (hm:5 ≤ m) (hm256:m<256) (hOdd:Odd m) :
   ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
     (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1:=by
 let i:Fin 126:= ⟨(m-5)/2,by omega⟩
 have he:m=2*i.val+5:=by rcases hOdd with ⟨k,hk⟩;dsimp [i];omega
 have hc:=Zay i
 rw [←he] at hc
 exact Zca m _ _ hm hc
abbrev all_upper (m:ℕ) (hm:5 ≤ m) (hOdd:Odd m) :
   ((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
     (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))) < 1:=by
 by_cases hsmall:m<256
 · exact small_upper m hm hsmall hOdd
 · exact Fl.Z41 (by exact_mod_cast (by omega:256 ≤ m))
end Fk
namespace Fn
open F0
abbrev Z8z {m:ℝ} (hm:0 < m) (d:ℝ) :
   (1/m)^(2-d)=m^d/m^2:=by
 calc
   (1/m)^(2-d)=m^(-(2-d)):=by rw [one_div,Real.rpow_neg_eq_inv_rpow]
   _ = m^(d-2):=by congr 1 <;> ring
   _ = m^d/m^2:=by rw [Real.rpow_sub hm];norm_num
abbrev Z6v {b:ℝ} (hb:0 < b) (d:ℝ) :
   b^(1-d)=b*(1/b)^d:=by
 rw [Real.rpow_sub hb,Real.rpow_one,Real.div_rpow (by norm_num) hb.le,Real.one_rpow]
 ring
abbrev Z4g (k:ℕ) (hk:1 ≤ k) :
   ∃ X:Configuration (k+k+1),unit X ∧
     potential (2-4/(3*((2*k+3:ℕ):ℝ))) X < 2*(k:ℝ)^2:=by
 let m:ℕ:=2*k+3
 have hm:5 ≤ m:=by dsimp [m];omega
 have hmOdd:Odd m:=by refine ⟨k+1,?_⟩;dsimp [m];omega
 have hmr:(5:ℝ) ≤ m:=by exact_mod_cast hm
 have hm0:(0:ℝ) < m:=by linarith
 have hm1:(0:ℝ) < (m:ℝ)-1:=by linarith
 have hkp:(0:ℝ) < k:=by exact_mod_cast (by omega:0 < k)
 have hkm:(m:ℝ)=2*(k:ℝ)+3:=by dsimp [m];push_cast;ring
 let a:ℝ:=Real.sqrt (((m:ℝ)-1)/(2*(m:ℝ)))
 let b:ℝ:=Real.sqrt (((m:ℝ)+1)/(2*(m:ℝ)))
 have ha:a^2=((m:ℝ)-1)/(2*(m:ℝ)):=Real.sq_sqrt (by positivity)
 have hb:b^2=((m:ℝ)+1)/(2*(m:ℝ)):=Real.sq_sqrt (by positivity)
 have hc:a^2+b^2=1:=by rw [ha,hb];field_simp [hm0.ne'] <;> ring
 have hdiff:a^2-b^2=-(1/(m:ℝ)):=by rw [ha,hb];field_simp [hm0.ne'] <;> ring
 let p:ℝ:=2-4/(3*(m:ℝ))
 have hap : |a|^p=(((m:ℝ)-1)/(2*(m:ℝ)))*
     (2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))):=by
   calc
     |a|^p=(a^2)^(p/2):=(FT.Za3 (a:=a) (p:=p)).symm
     _ = (((m:ℝ)-1)/(2*(m:ℝ)))^(1-2/(3*(m:ℝ))):=by rw [ha];congr 1;dsimp [p];ring
     _ = (((m:ℝ)-1)/(2*(m:ℝ)))*(1/(((m:ℝ)-1)/(2*(m:ℝ))))^(2/(3*(m:ℝ))):=
       Z6v (by positivity) _
     _ = _:=by congr 2 <;> field_simp [hm0.ne',hm1.ne'] <;> ring
 have hdp : |a^2-b^2|^p=(m:ℝ)^(4/(3*(m:ℝ)))/(m:ℝ)^2:=by
   rw [hdiff,abs_neg,abs_of_pos (one_div_pos.mpr hm0)]
   exact Z8z hm0 _
 let X:=clusters k axis0 (plusPoint a b) (minusPoint a b)
 have hX:unit X:=Zc9 k _ _ _ axis0_unit (Z7c hc) (Z64 hc)
 have he:potential p X=2*(k:ℝ)^2+2*(k:ℝ)*
     ((((m:ℝ)-3)/(2*(m:ℝ)^2)*(m:ℝ)^(4/(3*(m:ℝ)))+
       (1-1/(m:ℝ))*(2*(m:ℝ)/((m:ℝ)-1))^(2/(3*(m:ℝ))))-1):=by
   rw [show potential p X=potential p (clusters k axis0 (plusPoint a b) (minusPoint a b)) by rfl,
     Zb9 k hc p,hap,hdp,hkm]
   field_simp [show 2*(k:ℝ)+3 ≠ 0 by linarith]
   ring
 have hu:=Fk.all_upper m hm hmOdd
 refine ⟨X,hX,?_⟩
 change potential p X < 2*(k:ℝ)^2
 rw [he]
 nlinarith
abbrev Z79:(1/2:ℝ)^((8:ℝ)/5)<1/3:=by
 apply Fm.Z8o (by norm_num) (by norm_num) 8 5 (by norm_num)
 norm_num
abbrev Z7a : ∃ X:Configuration 3,unit X ∧ potential (8/5) X<2:=by
 let a:ℝ:=1/2
 let b:ℝ:=Real.sqrt (3/4)
 have ha:a^2=1/4:=by norm_num [a]
 have hb:b^2=3/4:=Real.sq_sqrt (by norm_num)
 have hc:a^2+b^2=1:=by rw [ha,hb];norm_num
 refine ⟨clusters 1 axis0 (plusPoint a b) (minusPoint a b),
   Zc9 _ _ _ _ axis0_unit (Z7c hc) (Z64 hc),?_⟩
 rw [Zb9 1 hc (8/5),ha,hb]
 norm_num [a,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
 linarith [Z79]
abbrev Z77 : ∃ X:Configuration 5,unit X ∧ potential (89/50) X<8:=by
 let a:ℝ:=Real.sqrt (2/5)
 let b:ℝ:=Real.sqrt (3/5)
 have ha:a^2=2/5:=Real.sq_sqrt (by norm_num)
 have hb:b^2=3/5:=Real.sq_sqrt (by norm_num)
 have hc:a^2+b^2=1:=by rw [ha,hb];norm_num
 refine ⟨clusters 2 axis0 (plusPoint a b) (minusPoint a b),
   Zc9 _ _ _ _ axis0_unit (Z7c hc) (Z64 hc),?_⟩
 rw [Zb9 2 hc (89/50),
   ←FT.Za3 (a:=a) (p:=89/50),ha,hb]
 norm_num
 linarith [Fm.Z74]
end Fn
namespace Fi
open Filter
open scoped Topology
def pfx (good:ℕ → ℝ → Prop) (k:ℕ):Set ℝ:=
 {q | ∀ p,0 < p → p < q → good k p}
def threshold (good:ℕ → ℝ → Prop) (k:ℕ):ℝ:=
 sSup (pfx good k)
abbrev Z87 (good:ℕ → ℝ → Prop) (k:ℕ):(pfx good k).Nonempty:=by
 refine ⟨0,?_⟩
 intro p hp hp0
 linarith
abbrev Z86 (good:ℕ → ℝ → Prop) (k:ℕ) (hbad : ¬good k 2) :
   BddAbove (pfx good k):=by
 refine ⟨2,?_⟩
 intro q hq
 by_contra hq2
 exact hbad (hq 2 (by norm_num) (lt_of_not_ge hq2))
abbrev Zbl (good:ℕ → ℝ → Prop) (k:ℕ) (hbad : ¬good k 2) :
   threshold good k ≤ 2:=by
 apply csSup_le (Z87 good k)
 intro q hq
 by_contra hq2
 exact hbad (hq 2 (by norm_num) (lt_of_not_ge hq2))
abbrev Zbk (good:ℕ → ℝ → Prop) (k:ℕ)
   (hbad : ¬good (k+1) 2)
   (hstep : ∀ p,0 < p → good k p → good (k+1) p) :
   threshold good k ≤ threshold good (k+1):=by
 apply csSup_le (Z87 good k)
 intro q hq
 apply le_csSup (Z86 good (k+1) hbad)
 intro p hp hpq
 exact hstep p hp (hq p hp hpq)
abbrev Zbi (good:ℕ → ℝ → Prop)
   (hbad : ∀ k,1 ≤ k → ¬good k 2)
   (hstep : ∀ k,1 ≤ k → ∀ p,0 < p → good k p → good (k+1) p) :
   MonotoneOn (threshold good) (Set.Ici 1):=by
 intro i hi j hj hij
 change 1 ≤ i at hi
 have hs (k:ℕ) (hk:1 ≤ k):threshold good k ≤ threshold good (k+1):=
   Zbk good k (hbad (k+1) (by omega)) (hstep k hk)
 clear hj
 induction j,hij using Nat.le_induction with
 | base=>exact le_rfl
 | succ k hik ih=>exact ih.trans (hs k (by omega))
abbrev Zbf (good:ℕ → ℝ → Prop) (k:ℕ)
   (hbad : ¬good k 2)
   (hdown : ∀ p q,0 < p → p ≤ q → good k q → good k p)
   {q:ℝ} (hq:good k q):q ≤ threshold good k:=by
 apply le_csSup (Z86 good k hbad)
 intro p hp hpq
 exact hdown p q hp hpq.le hq
abbrev Zbh (good:ℕ → ℝ → Prop)
   (hbad : ∀ k,1 ≤ k → ¬good k 2)
   (hdown : ∀ k p q,0 < p → p ≤ q → good k q → good k p)
   (heventual : ∀ p:ℝ,0 < p → p < 2 → ∃ K:ℕ,∀ k ≥ K,good k p) :
   Tendsto (threshold good) atTop (nhds 2):=by
 apply Metric.tendsto_atTop.mpr
 intro ε hε
 let p:ℝ:=2-min (ε/2) 1
 have hp:0 < p:=by dsimp [p];have h:=min_le_right (ε/2) (1:ℝ);linarith
 have hp2:p < 2:=by
   have hmin:0 < min (ε/2) (1:ℝ):=lt_min (by linarith) (by norm_num)
   dsimp [p];linarith
 obtain ⟨K,hK⟩:=heventual p hp hp2
 refine ⟨max K 1,?_⟩
 intro k hk
 have hk1:1 ≤ k:=(le_max_right K 1).trans hk
 have hkK:K ≤ k:=(le_max_left K 1).trans hk
 have hu:=Zbl good k (hbad k hk1)
 have hl:=Zbf good k (hbad k hk1) (hdown k) (hK k hkK)
 rw [Real.dist_eq,abs_of_nonpos (by linarith:threshold good k-2 ≤ 0)]
 have hmin:=min_le_left (ε/2) (1:ℝ)
 dsimp [p] at hl
 linarith
end Fi
namespace F0
def Good (k:ℕ) (p:ℝ):Prop:=
 ∀ X:Configuration (k+k+1),unit X → 2*(k:ℝ)^2 ≤ potential p X
abbrev good_down (k:ℕ) (p q:ℝ) (hp:0 < p) (hpq:p ≤ q) (hq:Good k q) :
   Good k p:=by
 intro X hX
 exact (hq X hX).trans (Z81 hX hp hpq)
abbrev Z6k (k:ℕ) (hk:1 ≤ k) : ¬Good k 2:=by
 intro h
 obtain ⟨X,hX,hE⟩:=Zbo k hk
 exact not_lt_of_ge (h X hX) hE
abbrev Zcb {k:ℕ} {p q:ℝ} (hq:0 < q)
   (hgood:Good k p)
   (hbad : ∃ X:Configuration (k+k+1),unit X ∧ potential q X<2*(k:ℝ)^2):p<q:=by
 by_contra hnot
 obtain ⟨X,hX,hE⟩:=hbad
 have hpq:q ≤ p:=le_of_not_gt hnot
 have hmono:=Z81 hX hq hpq
 have hg:=hgood X hX
 linarith
abbrev Z4k {p:ℝ} (h:Good 1 p):p<8/5:=by
 apply Zcb (by norm_num) h
 simpa only [Nat.cast_one,one_pow,mul_one] using Fn.Z7a
abbrev Z4n {p:ℝ} (h:Good 2 p):p<89/50:=by
 apply Zcb (by norm_num) h
 convert Fn.Z77 using 1 <;> norm_num
abbrev Z4h {k:ℕ} (hk:1 ≤ k) {p:ℝ} (h:Good k p) :
   p<2-4/(3*((2*k+3:ℕ):ℝ)):=by
 have hnr:(5:ℝ) ≤ ((2*k+3:ℕ):ℝ):=by exact_mod_cast (by omega:5 ≤ 2*k+3)
 have hp0:0 < 2-4/(3*((2*k+3:ℕ):ℝ)):=by
   have hdiv:(4/(3*((2*k+3:ℕ):ℝ)):ℝ) < 2:=by
     apply (div_lt_iff₀ (by positivity)).mpr
     linarith
   linarith
 exact Zcb hp0 h (Fn.Z4g k hk)
abbrev Z11 {n:ℕ} {X:Configuration n} (hX:unit X) :
   ∃ c:FC.Circle n,c.K ≤ (n:ℝ)/2 ∧
     ∀ i j,(dot X i j)^2=FB.affinity c i j:=by
 obtain ⟨x,y,hc,hcenter,hK,hpair⟩:=Z12 hX
 let c:FC.Circle n:= ⟨x,y,hc,hcenter⟩
 refine ⟨c,?_,hpair⟩
 simpa only [FC.Circle.K,FC.Circle.moment,pow_zero,one_mul] using hK
abbrev Z3y {k:ℕ} {X:Configuration (k+k+1)} (hX:unit X)
   (c:FC.Circle (k+k+1))
   (hpair : ∀ i j,(dot X i j)^2=FB.affinity c i j) (p:ℝ) :
   potential p X-2*(k:ℝ)^2=FB.excess c p:=by
 rw [Z83 hX]
 simp_rw [hpair]
 unfold FB.excess FB.powerSum
 push_cast
 ring
abbrev good_five {p:ℝ} (hp:0 < p) (hpu:p ≤ 8/5):Good 2 p:=by
 intro X hX
 obtain ⟨c,hK,hpair⟩:=Z11 hX
 have h:=FA.five c hK hp hpu
 rw [←Z3y hX c hpair p] at h
 linarith
abbrev Z3w {p:ℝ} (hp:0 < p) (hp2:p<2) :
   ∃ K:ℕ,∀ k≥K,Good k p:=by
 have hd:0 < 1-p/2:=by linarith
 obtain ⟨K,hK⟩:=exists_nat_gt (2+1/(1-p/2))
 refine ⟨max K 3,?_⟩
 intro k hk X hX
 have hkK:K ≤ k:=(le_max_left K 3).trans hk
 have hk3:3 ≤ k:=(le_max_right K 3).trans hk
 have hkKr:(K:ℝ) ≤ k:=by exact_mod_cast hkK
 have hkr:(3:ℝ) ≤ k:=by exact_mod_cast hk3
 obtain ⟨c,hhalf,hpair⟩:=Z11 hX
 have hsize:1 ≤ (1-p/2)*(((k+k+1:ℕ):ℝ)-2):=by
   have hnum:1/(1-p/2) ≤ ((k+k+1:ℕ):ℝ)-2:=by push_cast;linarith
   have hmul:=mul_le_mul_of_nonneg_left hnum hd.le
   rw [mul_one_div_cancel hd.ne'] at hmul
   exact hmul
 have hnOdd:Odd (k+k+1):= ⟨k,by omega⟩
 have h:=FA.Z3x c hnOdd (by omega) hhalf hp hp2 hsize
 rw [←Z3y hX c hpair p] at h
 linarith
abbrev Zbn
   (hstep : ∀ k,1 ≤ k → ∀ p,0 < p → Good k p → Good (k+1) p) :
   MonotoneOn (Fi.threshold Good) (Set.Ici 1) ∧
     Filter.Tendsto (Fi.threshold Good) Filter.atTop (nhds 2):=by
 exact ⟨Fi.Zbi Good Z6k hstep,
   Fi.Zbh Good Z6k good_down (fun p hp hp2=>Z3w hp hp2)⟩
end F0
namespace FQ
abbrev Zar (x:ℝ):0 ≤ Fd.sign x*x:=by
 by_cases hx:0 ≤ x
 · simp only [Fd.sign,if_pos hx,one_mul]
   exact hx
 · simp only [Fd.sign,if_neg hx,neg_one_mul]
   linarith
abbrev Z1p {n:ℕ} (hn:Odd n) (x y:Fin n → ℝ)
   (hc : ∀ i,(x i)^2+(y i)^2=1) (hm : ∑ i,x i*y i=0)
   (hS:(∑ i,x i)^2+(∑ i,y i)^2 ≤ 1) (hK : ∑ i,(y i)^2 ≤ 3/2) :
   ∃ c:Data n,c.K=(∑ i,(y i)^2) ∧
     ∀ i j,c.x i*c.x j+c.y i*c.y j=x i*x j+y i*y j:=by
 have hX : |∑ i,x i| ≤ 1:=by
   nlinarith [sq_abs (∑ i,x i),sq_nonneg (∑ i,y i),sq_nonneg (|∑ i,x i|-1)]
 rcases Fd.Zas hn x y hc hX hK with hpop | hpop
 · let c:Data n:= {
     x:=fun i=> -x i
     y:=fun i=> -y i
     sigma:=fun i=> -Fd.sign (x i)
     circle:=fun i=>by simpa only [neg_sq] using hc i
     signs:=fun i=>by
       rcases Fd.sign_cases (x i) with hs | hs
       · right;rw [hs] <;> norm_num
       · left;rw [hs] <;> norm_num
     alignment:=fun i=>by simpa only [neg_mul_neg] using Zar (x i)
     population:=by rw [Finset.sum_neg_distrib,hpop] <;> norm_num
     centered:=by simpa only [neg_mul_neg] using hm
     odd:=hn
     first:=by simpa only [Finset.sum_neg_distrib,neg_sq] using hS
     minor:=by simpa only [neg_sq] using hK }
   refine ⟨c,?_,?_⟩
   · simp only [K,c,neg_sq]
   · intro i j
     simp only [c,neg_mul_neg]
 · let c:Data n:= {
     x:=x
     y:=y
     sigma:=fun i=>Fd.sign (x i)
     circle:=hc
     signs:=fun i=>Fd.sign_cases (x i)
     alignment:=fun i=>Zar (x i)
     population:=hpop
     centered:=hm
     odd:=hn
     first:=hS
     minor:=hK }
   exact ⟨c,rfl,fun _ _=>rfl⟩
end FQ
namespace FV
abbrev XYCode (p:Zhr):Prop:= ∀ a ∈ p,∀ i ∈ a.1,i<15 ∨ 29 ≤ i
abbrev Z32 (v w:ℕ → ℝ) (p:Zhr)
   (hv : ∀ i,i<15 ∨ 29 ≤ i → v i=w i) (hp:XYCode p):eval v p=eval w p:=by
 revert hp
 induction p with
 | nil=>intro hp;rfl
 | cons a p ih=>
   intro hp
   have hm:a.1.map v=a.1.map w:=List.map_congr_left (fun i hi=>
     hv i (hp a (by simp) i hi))
   rw [eval_cons,eval_cons,hm,ih (fun b hb=>hp b (by simp [hb]))]
end FV
namespace FQ
open FV
def Data.circleModel {n:ℕ} (c:Data n):FC.Circle n:=
 ⟨c.x,c.y,c.circle,c.centered⟩
abbrev Data.Z18 {n:ℕ} (c:Data n) (i:ℕ) (hi:i<15 ∨ 29 ≤ i) :
   c.circleModel.raw i=c.raw i:=by
 rcases hi with hi | hi
 · interval_cases i <;>
     simp only [Data.circleModel,FC.Circle.raw,FC.Circle.moment,
       raw,moment,pow_zero,mul_one]
 · by_cases he:i=29
   · subst i;rfl
   · obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le (by omega:30 ≤ i)
     have hieq:i=j+30:=by omega
     rw [hieq]
     rfl
abbrev Data.Z17 {n:ℕ} (c:Data n) (p:Zhr) (hp:XYCode p) :
   eval c.circleModel.raw p=eval c.raw p:=Z32 _ _ p (c.Z18) hp
abbrev Z2d:XYCode FX.energy7:=by decide +kernel
abbrev Data.Z16 (c:Data 7) :
   eval c.circleModel.raw FX.energy7=eval c.raw FX.energy7:=
 c.Z17 _ Z2d
end FQ
namespace FC
open FQ
abbrev Z1q {n:ℕ} (c:Circle n) (hn:Odd n) (hS:c.S ≤ 1)
   {κ:ℝ} (hK:c.K ≤ κ) (hκ:κ ≤ 3/2) :
   ∃ d:Data n,d.K ≤ κ ∧
     ∀ i j,FB.affinity d.circleModel i j=FB.affinity c i j:=by
 have hs:(∑ i,c.x i)^2+(∑ i,c.y i)^2 ≤ 1:=by
   simpa only [Circle.S,Circle.X,Circle.Y,Circle.moment,pow_zero,pow_one,mul_one,one_mul] using hS
 have hk:(∑ i,(c.y i)^2) ≤ 3/2:=by
   have h:=hK.trans hκ
   simpa only [Circle.K,Circle.moment,pow_zero,one_mul] using h
 obtain ⟨d,hKeq,hpair⟩:=Z1p hn c.x c.y c.unit c.centered hs hk
 refine ⟨d,?_,?_⟩
 · have hKC:d.K=c.K:=by
     simpa only [Circle.K,Circle.moment,pow_zero,one_mul] using hKeq
   rw [hKC]
   exact hK
 · intro i j
   unfold FB.affinity
   change (1+d.x i*d.x j+d.y i*d.y j)/2=(1+c.x i*c.x j+c.y i*c.y j)/2
   have h:=hpair i j
   linarith
end FC
namespace FB
open FC FV FP
abbrev Z2f (c:Circle 7) :
   eval c.raw FX.energy7=(∑ i,∑ j,
     F6.lowerKernel (11/100) (affinity c i j))-25:=by
 rw [FX.Z2c c.raw (by simp [Circle.raw]),qSeven_sum]
abbrev Z2e (c:Circle 7) {p:ℝ} (hp:0 < p) (hpu:p ≤ 89/50) :
   eval c.raw FX.energy7 ≤ excess c p:=by
 rw [Z2f]
 have hs:=Finset.sum_le_sum (fun i (_:i ∈ Finset.univ)=>
   Finset.sum_le_sum (fun j (_:j ∈ Finset.univ)=>
     F6.Z4e hp hpu
       (Za c i j).1 (Za c i j).2))
 unfold excess powerSum
 norm_num
 linarith
end FB
namespace F0
open FB FQ FV
abbrev Z4l
   (hcertificate : ∀ c:Data 7,c.K ≤ (9/8:ℝ) → eval c.raw FX.energy7 ≤ 0 →
     0 ≤ eval c.raw FX.energy7)
   {p:ℝ} (hp:0 < p) (hpu:p ≤ 89/50):Good 3 p:=by
 intro X hX
 by_contra hbad
 obtain ⟨c,hhalf,hpair⟩:=Z11 hX
 have hE:excess c p<0:=by
   rw [←Z3y hX c hpair p]
   linarith
 have hS:=first_bound c hp (by linarith) hE.le
 have hminor:=FA.seven_minor c hhalf hp hpu hE.le
 obtain ⟨d,hK,hpaird⟩:=FC.Z1q c (by decide) hS hminor (by norm_num)
 have he:excess d.circleModel p=excess c p:=by
   unfold excess powerSum
   simp_rw [hpaird]
 have hQ:=Z2e d.circleModel hp hpu
 rw [d.Z16,he] at hQ
 have hc:=hcertificate d hK (hQ.trans hE.le)
 linarith
end F0
namespace FS
def energy {α:Type*} (S:Finset α) (f:α → α → ℝ):ℝ:=
 (∑ i ∈ S,∑ j ∈ S,f i j)-(S.card:ℝ)
abbrev Z2j {α:Type*} (S:Finset α) (f g:α → α → ℝ)
   (hfg : ∀ i j,f i j ≤ g i j):energy S f ≤ energy S g:=by
 unfold energy
 exact sub_le_sub_right
   (Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>hfg i j))) _
abbrev Z2g {α:Type*} [DecidableEq α] (S:Finset α) (f:α → α → ℝ)
   (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
   (a:α) (ha:a ∉ S) :
   energy (insert a S) f=energy S f+2*(∑ j ∈ S,f a j):=by
 unfold energy
 rw [Finset.sum_insert ha,Finset.card_insert_of_notMem ha]
 simp_rw [Finset.sum_insert ha]
 rw [Finset.sum_add_distrib]
 have he:(∑ i ∈ S,f i a)=∑ i ∈ S,f a i:=
   Finset.sum_congr rfl (fun i _=>hsym i a)
 rw [he,hdiag a]
 push_cast
 ring
abbrev Z2h {α:Type*} [DecidableEq α] (S:Finset α) (f:α → α → ℝ)
   (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
   (a b:α) (hab:a ≠ b) (ha:a ∉ S) (hb:b ∉ S) :
   energy (insert a (insert b S)) f=energy S f+
     2*(f a b+∑ j ∈ S,(f a j+f b j)):=by
 rw [Z2g (insert b S) f hdiag hsym a (by simp [hab,ha]),
   Z2g S f hdiag hsym b hb,Finset.sum_insert hb,Finset.sum_add_distrib]
 ring
def rest {n:ℕ} (a b:Fin n):Finset (Fin n):=(Finset.univ.erase a).erase b
abbrev Z6l {n:ℕ} (a b:Fin n):a ∉ rest a b:=by simp [rest]
abbrev Z6m {n:ℕ} (a b:Fin n):b ∉ rest a b:=by simp [rest]
abbrev insert_rest {n:ℕ} (a b:Fin n) (hab:a ≠ b) :
   insert a (insert b (rest a b))=Finset.univ:=by
 have hb:b ∈ Finset.univ.erase a:=by simp [Ne.symm hab]
 rw [rest,Finset.insert_erase hb,Finset.insert_erase (Finset.mem_univ a)]
abbrev rest_card {n:ℕ} (a b:Fin n) (hab:a ≠ b):(rest a b).card+2=n:=by
 have h:=congrArg Finset.card (insert_rest a b hab)
 rw [Finset.card_insert_of_notMem (by simp [hab,Z6l a b]),
   Finset.card_insert_of_notMem (Z6m a b)] at h
 simpa using h
def row {n:ℕ} (f:Fin n → Fin n → ℝ) (a:Fin n):ℝ:=
 (∑ j,f a j)-1
abbrev Z9e {n:ℕ} (f:Fin n → Fin n → ℝ)
   (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
   (a b:Fin n) (hab:a ≠ b) :
   row f a+row f b-f a b=f a b+∑ j ∈ rest a b,(f a j+f b j):=by
 have ha:=Z6l a b
 have hb:=Z6m a b
 have hrow (i:Fin n):(∑ j,f i j)=f i a+f i b+∑ j ∈ rest a b,f i j:=by
   rw [←insert_rest a b hab,Finset.sum_insert (by simp [hab,ha]),Finset.sum_insert hb]
   ring
 unfold row
 rw [hrow a,hrow b,hdiag a,hdiag b,hsym b a,Finset.sum_add_distrib]
 ring
abbrev Z2k {n:ℕ} (f:Fin n → Fin n → ℝ)
   (hdiag : ∀ i,f i i=1) (hsym : ∀ i j,f i j=f j i)
   (a b:Fin n) (hab:a ≠ b) :
   energy Finset.univ f=energy (rest a b) f+2*(row f a+row f b-f a b):=by
 rw [Z9e f hdiag hsym a b hab,←insert_rest a b hab]
 exact Z2h (rest a b) f hdiag hsym a b hab
   (Z6l a b) (Z6m a b)
abbrev Z9d {n:ℕ} (f g:Fin n → Fin n → ℝ)
   (hfdiag : ∀ i,f i i=1) (hfsym : ∀ i j,f i j=f j i)
   (hgdiag : ∀ i,g i i=1) (hgsym : ∀ i j,g i j=g j i)
   (hfg : ∀ i j,f i j ≤ g i j) (a b:Fin n) (hab:a ≠ b) :
   row f a+row f b-f a b ≤ row g a+row g b-g a b:=by
 rw [Z9e f hfdiag hfsym a b hab,Z9e g hgdiag hgsym a b hab]
 exact add_le_add (hfg a b) (Finset.sum_le_sum (fun i _=>add_le_add (hfg a i) (hfg b i)))
abbrev Z7z {n:ℕ} (w e:Fin n → Fin n → ℝ)
   (hw : ∀ i j,0 ≤ w i j) (hdiag : ∀ i,w i i=0)
   (hpositive:0 < ∑ i,∑ j,w i j*e i j) :
   ∃ a b,a ≠ b ∧ 0 < e a b:=by
 classical
 by_contra h
 push_neg at h
 have hn:(∑ i,∑ j,w i j*e i j) ≤ 0:=by
   apply Finset.sum_nonpos
   intro i hi
   apply Finset.sum_nonpos
   intro j hj
   by_cases hij:i=j
   · subst j
     rw [hdiag i,zero_mul] <;> exact le_rfl
   · exact mul_nonpos_of_nonneg_of_nonpos (hw i j) (h i j hij)
 linarith
end FS
namespace F0
open FS
abbrev Z9u {n m:ℕ} {X:Configuration n} (hX:unit X) (p:ℝ)
   (S:Finset (Fin n)) (hcard:S.card=m) :
   ∃ Y:Configuration m,unit Y ∧
     potential p Y=energy S (fun i j=>pointKernel p (X i) (X j)):=by
 classical
 let e:Fin m ≃ S:=(Finset.equivFinOfCardEq hcard).symm
 let Y:Configuration m:=fun i=>X (e i).val
 have hY:unit Y:=fun i=>hX (e i).val
 refine ⟨Y,hY,?_⟩
 rw [Z80 hY]
 have hsum:(∑ i,∑ j,pointKernel p (Y i) (Y j))=
     ∑ a ∈ S,∑ b ∈ S,pointKernel p (X a) (X b):=by
   calc
     _ = ∑ i:Fin m,∑ b:S,pointKernel p (X (e i).val) (X b.val):=by
       apply Finset.sum_congr rfl
       intro i hi
       exact e.sum_comp (fun b:S=>pointKernel p (X (e i).val) (X b.val))
     _ = ∑ a:S,∑ b:S,pointKernel p (X a.val) (X b.val):=
       e.sum_comp (fun a:S=> ∑ b:S,pointKernel p (X a.val) (X b.val))
     _ = _:=by
       trans ∑ a ∈ S,∑ b:S,pointKernel p (X a) (X b.val)
       · exact Finset.sum_coe_sort S
           (fun a:Fin n=> ∑ b:S,pointKernel p (X a) (X b.val))
       · apply Finset.sum_congr rfl
         intro a ha
         exact Finset.sum_coe_sort S (fun b:Fin n=>pointKernel p (X a) (X b))
 rw [hsum]
 unfold energy
 rw [hcard]
abbrev Z2l {n:ℕ} {X:Configuration n} (hX:unit X) (p:ℝ) :
   energy Finset.univ (fun i j=>pointKernel p (X i) (X j))=potential p X:=by
 rw [Z80 hX]
 simp only [energy,Finset.card_univ,Fintype.card_fin]
abbrev Z78 {n m:ℕ} (hn:n=m+2) (p A:ℝ)
   (hparent : ∀ Y:Configuration m,unit Y → A ≤ potential p Y)
   {X:Configuration n} (hX:unit X) (a b:Fin n) (hab:a ≠ b)
   (hcost:(m:ℝ) < row (fun i j=>pointKernel p (X i) (X j)) a+
     row (fun i j=>pointKernel p (X i) (X j)) b-pointKernel p (X a) (X b)) :
   A+2*(m:ℝ) < potential p X:=by
 have hc:(rest a b).card=m:=by have h:=rest_card a b hab;omega
 obtain ⟨Y,hY,hE⟩:=Z9u hX p (rest a b) hc
 have hp:=hparent Y hY
 rw [hE] at hp
 have he:=Z2k (fun i j=>pointKernel p (X i) (X j))
   (fun i=>Z7e p (X i) (hX i))
   (fun i j=>Z7d p (X i) (X j)) a b hab
 rw [Z2l hX p] at he
 linarith
abbrev Z44 {n m:ℕ} (hn:n=m+2) (p A:ℝ)
   (hparent : ∀ Y:Configuration m,unit Y → A ≤ potential p Y)
   {X:Configuration n} (hX:unit X)
   (q w:Fin n → Fin n → ℝ)
   (hqdiag : ∀ i,q i i=1) (hqsym : ∀ i j,q i j=q j i)
   (hqf : ∀ i j,q i j ≤ pointKernel p (X i) (X j))
   (hw : ∀ i j,0 ≤ w i j) (hwdiag : ∀ i,w i i=0)
   (hdual:0 ≤
     (∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)))/(n:ℝ)+
       (energy Finset.univ q-(A+2*(m:ℝ)))) :
   A+2*(m:ℝ) ≤ potential p X:=by
 by_contra hbad
 have hbad':potential p X < A+2*(m:ℝ):=lt_of_not_ge hbad
 have hEq:energy Finset.univ q < A+2*(m:ℝ):=by
   have hm:=Z2j Finset.univ q (fun i j=>pointKernel p (X i) (X j)) hqf
   rw [Z2l hX p] at hm
   exact hm.trans_lt hbad'
 have hnpos:(0:ℝ) < n:=by exact_mod_cast (by omega:0 < n)
 have hfrac:0 <
     (∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)))/(n:ℝ):=by linarith
 have hnum:0 < ∑ i,∑ j,w i j*(row q i+row q j-q i j-(m:ℝ)):=by
   have h:=(lt_div_iff₀ hnpos).mp hfrac
   simpa using h
 obtain ⟨a,b,hab,hcost⟩:=Z7z w
   (fun i j=>row q i+row q j-q i j-(m:ℝ)) hw hwdiag hnum
 have hmono:=Z9d q (fun i j=>pointKernel p (X i) (X j))
   hqdiag hqsym (fun i=>Z7e p (X i) (hX i))
   (fun i j=>Z7d p (X i) (X j)) hqf a b hab
 have hactual:(m:ℝ) < row (fun i j=>pointKernel p (X i) (X j)) a+
     row (fun i j=>pointKernel p (X i) (X j)) b-pointKernel p (X a) (X b):=by linarith
 have he:=Z78 hn p A hparent hX a b hab hactual
 linarith
end F0
namespace FG
open FV FP FQ FK Fg
def values {n:ℕ} (c:Data n):ℕ → ℝ:=Z6z c (1/(n:ℝ))
def affinity {n:ℕ} (c:Data n) (i j:Fin n):ℝ:=
 (1+c.x i*c.x j+c.y i*c.y j)/2
def q {n:ℕ} (c:Data n) (i j:Fin n):ℝ:=
 F5.lowerKernel (2/(3*(n:ℝ))) (affinity c i j)
def weight {n:ℕ} (c:Data n) (i j:Fin n):ℝ:=(1-affinity c i j)^2
abbrev values_raw {n:ℕ} (c:Data n) (i:ℕ) (hi:i<30):values c i=c.raw i:=
 Z72 c _ i hi
abbrev Zce {n:ℕ} (c:Data n):values c 29=(n:ℝ):=Z70 c _
abbrev Zcf {n:ℕ} (c:Data n):values c 30=1/(n:ℝ):=Z71 c _
abbrev Z2w {n r:ℕ} (c:Data n) (x:Fin r → Fin n) (i j:Fin r) :
   eval (environment c (values c) x) (Z14 i j)=affinity c (x i) (x j):=
 Z31 c (values c) x i j
abbrev eval_delta {n r:ℕ} (c:Data n) (x:Fin r → Fin n) :
   eval (environment c (values c) x) (scale (2/3) (varCode 30))=2/(3*(n:ℝ)):=by
 rw [eval_scale,eval_var,Z2t c _ x 30 (by norm_num),Zcf]
 norm_num
 ring
abbrev eval_q {n r:ℕ} (c:Data n) (x:Fin r → Fin n) (i j:Fin r) :
   eval (environment c (values c) x)
     (Zn (scale (2/3) (varCode 30)) (Z14 i j) 5)=q c (x i) (x j):=by
 rw [Z2y,eval_delta,Z2w]
 rfl
abbrev eval_weight {n r:ℕ} (c:Data n) (x:Fin r → Fin n) (i j:Fin r) :
   eval (environment c (values c) x)
     (powerCode (subCode (constCode 1) (Z14 i j)) 2)=weight c (x i) (x j):=by
 rw [Z3e,Z3n,eval_const,Z2w]
 norm_num
 rfl
abbrev q_sum {n:ℕ} (c:Data n) :
   eval (values c) FX.qFiveRaw=∑ i,∑ j,q c i j:=by
 have h:=Z5d c (values c) (values_raw c) Fh.qFive _
   Fh.Z8c Fh.Z8b Fh.Z8d
 rw [FX.Z8e,Fj.sum_pair] at h
 simpa only [eval_q,Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev weight_sum {n:ℕ} (c:Data n) :
   eval (values c) FX.weightRaw=∑ i,∑ j,weight c i j:=by
 have h:=Z5d c (values c) (values_raw c) Fh.weight _
   Fh.Zcj Fh.Zci Fh.Zck
 rw [FX.Zcl,Fj.sum_pair] at h
 simpa only [eval_weight,Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev Zd2 {n:ℕ} (c:Data n) :
   eval (values c) FX.Zco=∑ i,∑ j,weight c i j*q c i j:=by
 have h:=Fg.eval_integral c (values c) (values_raw c)
   Fh.Zcn Fh.Zcq
 have hw (x:Fin 2 → Fin n) :
     value c (values c) x Fh.Zcn=weight c (x 0) (x 1)*q c (x 0) (x 1):=by
   rw [Fh.Zcn,Fh.Zdr]
   rw [←eval_encode c (values c) x Fh.weight Fh.Zci,
     ←eval_encode c (values c) x Fh.qFive Fh.Z8b]
   simp only [Fh.Zck,Fh.Z8d,eval_weight,eval_q]
 rw [FX.Zcs] at h
 simp_rw [hw] at h
 rw [Fj.sum_pair] at h
 simpa only [Matrix.cons_val_zero,Matrix.cons_val_one] using h
abbrev Zd3 {n:ℕ} (c:Data n) :
   eval (values c) FX.Zcv=∑ i,∑ j,∑ k,
     weight c i j*(q c i k+q c j k):=by
 have h:=Fg.eval_integral c (values c) (values_raw c)
   Fh.Zcu Fh.Zcx
 have hw (x:Fin 3 → Fin n) :
     value c (values c) x Fh.Zcu=
       weight c (x 0) (x 1)*(q c (x 0) (x 2)+q c (x 1) (x 2)):=by
   rw [Fh.Zcu,Fh.Zdr,
     Fh.Zdp,
     Fh.Zds c (values c) x Fh.weight 0 1 (by decide),
     Fh.Zds c (values c) x Fh.qFive 0 2 (by decide),
     Fh.Zds c (values c) x Fh.qFive 1 2 (by decide)]
   rw [←eval_encode c (values c) ![x 0,x 1] Fh.weight Fh.Zci,
     ←eval_encode c (values c) ![x 0,x 2] Fh.qFive Fh.Z8b,
     ←eval_encode c (values c) ![x 1,x 2] Fh.qFive Fh.Z8b]
   simp only [Fh.Zck,Fh.Z8d,
     eval_weight,eval_q,Matrix.cons_val_zero,Matrix.cons_val_one]
 rw [FX.Zcz] at h
 simp_rw [hw] at h
 rw [Fj.sum_triple] at h
 simpa only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
   Matrix.head_cons,Matrix.tail_cons] using h
abbrev Za2 {n:ℕ} (c:Data n) :
   (∑ i,∑ j,weight c i j*(FS.row (q c) i+
     FS.row (q c) j-q c i j-((n:ℝ)-2)))=
     (∑ i,∑ j,∑ k,weight c i j*(q c i k+q c j k))-
       (∑ i,∑ j,weight c i j*q c i j)-(n:ℝ)*(∑ i,∑ j,weight c i j):=by
 have hp (i j:Fin n):weight c i j*(FS.row (q c) i+
     FS.row (q c) j-q c i j-((n:ℝ)-2))=
     (∑ k,weight c i j*(q c i k+q c j k))-weight c i j*q c i j-(n:ℝ)*weight c i j:=by
   rw [←Finset.mul_sum,Finset.sum_add_distrib]
   unfold FS.row
   ring
 simp_rw [hp,Finset.sum_sub_distrib,←Finset.mul_sum]
abbrev Z24 {n:ℕ} (c:Data n) :
   eval (values c) FX.dual=
     (∑ i,∑ j,weight c i j*(FS.row (q c) i+
       FS.row (q c) j-q c i j-((n:ℝ)-2)))/(n:ℝ)+
     (FS.energy Finset.univ (q c)-((n:ℝ)-1)^2/2):=by
 rw [←FX.Z23,FX.dualCode,Z2x]
 simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,eval_mul,
   eval_scale,Z2x,Z3e,Z3n,eval_const,eval_var,
   Zce,Zcf,Zd3,Zd2,weight_sum,q_sum,
   Rat.cast_neg,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,neg_one_mul,add_zero]
 rw [Za2]
 simp only [FS.energy,Finset.card_univ,Fintype.card_fin]
 ring
abbrev Z25 {n:ℕ} (c:Data n) (hn:0<n)
   (h:0 ≤ eval (values c) FX.bernstein) :
   0 ≤ (∑ i,∑ j,weight c i j*(FS.row (q c) i+
       FS.row (q c) j-q c i j-((n:ℝ)-2)))/(n:ℝ)+
     (FS.energy Finset.univ (q c)-((n:ℝ)-1)^2/2):=by
 rw [←Z24]
 rw [FX.eval_dual (values c) (Z73 c hn)]
 exact h
end FG
namespace F0
open FV FQ FB
abbrev Z4j
   (hcertificate : ∀ n:ℕ,9 ≤ n → ∀ d:Data n,
     0 ≤ eval (FG.values d) FX.bernstein)
   {k:ℕ} (hk:3 ≤ k) {p:ℝ} (hp:0 < p) (hparent:Good k p):Good (k+1) p:=by
 intro X hX
 by_contra hbad
 let n:ℕ:=(k+1)+(k+1)+1
 let m:ℕ:=k+k+1
 have hn:n=m+2:=by dsimp [n,m];omega
 have hn9:9 ≤ n:=by dsimp [n];omega
 have hpu:p ≤ 2-4/(3*(n:ℝ)):=by
   have h:=Z4h (by omega:1 ≤ k) hparent
   have he:2*k+3=n:=by dsimp [n];omega
   simpa only [he] using h.le
 have hp2:p ≤ 2:=by
   have hnreal:(0:ℝ) < n:=by exact_mod_cast (by omega:0<n)
   have hd:(0:ℝ) ≤ 4/(3*(n:ℝ)):=by positivity
   linarith
 obtain ⟨c,hhalf,hpair⟩:=Z11 hX
 have hE:excess c p<0:=by rw [←Z3y hX c hpair p];linarith
 have hS:=first_bound c hp hp2 hE.le
 have hminor:=FA.Zc8 c (by omega) hhalf hp hpu hE.le
 have hnOdd:Odd n:=by refine ⟨k+1,?_⟩;dsimp [n];omega
 obtain ⟨d,hK,hpaird⟩:=FC.Z1q c hnOdd hS hminor le_rfl
 have hdPair (i j:Fin n):(dot X i j)^2=FG.affinity d i j:=
   (hpair i j).trans (hpaird i j).symm
 have hqdiag (i:Fin n):FG.q d i i=1:=by
   change F5.lowerKernel _ (affinity d.circleModel i i)=1
   rw [Zc]
   simp [F5.lowerKernel,F5.series]
 have hqsym (i j:Fin n):FG.q d i j=FG.q d j i:=by
   unfold FG.q
   congr 1
   exact Zb d.circleModel i j
 have hqf (i j:Fin n):FG.q d i j ≤ pointKernel p (X i) (X j):=by
   change F5.lowerKernel _ (FG.affinity d i j) ≤ |dot X i j|^p
   rw [←FT.Za3,hdPair]
   exact F5.frame_bound (by omega) hp hpu
     (Za d.circleModel i j).1 (Za d.circleModel i j).2
 have hw (i j:Fin n):0 ≤ FG.weight d i j:=sq_nonneg _
 have hwdiag (i:Fin n):FG.weight d i i=0:=by
   change (1-affinity d.circleModel i i)^2=0
   rw [Zc]
   norm_num
 have hdual:=FG.Z25 d (by omega)
   (hcertificate n hn9 d)
 have hNm:(n:ℝ)-2=(m:ℝ):=by
   have h:(n:ℝ)=(m:ℝ)+2:=by exact_mod_cast hn
   linarith
 have hAxis:((n:ℝ)-1)^2/2=2*(k:ℝ)^2+2*(m:ℝ):=by
   dsimp [n,m]
   push_cast
   ring
 rw [hNm,hAxis] at hdual
 have hresult:=Z44 hn p (2*(k:ℝ)^2) hparent hX
   (FG.q d) (FG.weight d) hqdiag hqsym hqf hw hwdiag hdual
 have hTarget:2*(k:ℝ)^2+2*(m:ℝ)=2*((k+1:ℕ):ℝ)^2:=by
   dsimp [m]
   push_cast
   ring
 rw [hTarget] at hresult
 exact hbad hresult
abbrev Z4m
   (hseven : ∀ c:Data 7,c.K ≤ (9/8:ℝ) → eval c.raw FX.energy7 ≤ 0 →
     0 ≤ eval c.raw FX.energy7)
   (hlarge : ∀ n:ℕ,9 ≤ n → ∀ d:Data n,
     0 ≤ eval (FG.values d) FX.bernstein) :
   ∀ k,1 ≤ k → ∀ p,0 < p → Good k p → Good (k+1) p:=by
 intro k hk p hp hparent
 by_cases hk1:k=1
 · subst k
   exact good_five hp (Z4k hparent).le
 · by_cases hk2:k=2
   · subst k
     exact Z4l hseven hp (Z4n hparent).le
   · exact Z4j hlarge (by omega) hp hparent
abbrev Zbm
   (hseven : ∀ c:Data 7,c.K ≤ (9/8:ℝ) → eval c.raw FX.energy7 ≤ 0 →
     0 ≤ eval c.raw FX.energy7)
   (hlarge : ∀ n:ℕ,9 ≤ n → ∀ d:Data n,
     0 ≤ eval (FG.values d) FX.bernstein) :
   MonotoneOn (Fi.threshold Good) (Set.Ici 1) ∧
     Filter.Tendsto (Fi.threshold Good) Filter.atTop (nhds 2):=
 Zbn (Z4m hseven hlarge)
end F0
namespace F8
open FV FP FQ
abbrev Z1i {n:ℕ} (c:Data n) (i:Fin 7) :
   eval (FG.values c) (FX.coefficients.getD i.val [])=
     eval c.raw (FX.coefficients.getD i.val []):=by
 apply Z33 _ _ 29 _ ?_ (FX.Z1j i)
 intro j hj
 exact FG.values_raw c j (by omega)
abbrev Zm {n:ℕ} (c:Data n) :
   eval (FG.values c) FX.bernstein=
     (∑ i:Fin 7,F4.B6 i (9/(n:ℝ))*
       eval c.raw (FX.coefficients.getD i.val []))+(c.K+c.Y^2)/1000:=by
 rw [FX.Zl]
 rw [FX.Zk,eval_add,Z2x]
 simp only [List.map_map,Function.comp_def,eval_mul,eval_scale,
   FK.Z3e,Z3n,eval_const,eval_var,
   FG.Zcf]
 have h0:=Z1i c (⟨0,by decide⟩:Fin 7)
 have h1:=Z1i c (⟨1,by decide⟩:Fin 7)
 have h2:=Z1i c (⟨2,by decide⟩:Fin 7)
 have h3:=Z1i c (⟨3,by decide⟩:Fin 7)
 have h4:=Z1i c (⟨4,by decide⟩:Fin 7)
 have h5:=Z1i c (⟨5,by decide⟩:Fin 7)
 have h6:=Z1i c (⟨6,by decide⟩:Fin 7)
 have hv0:FG.values c 0=c.K:=by rw [FG.values_raw c 0 (by norm_num),c.raw_K]
 have hv2:FG.values c 2=c.Y:=by rw [FG.values_raw c 2 (by norm_num),c.raw_Y]
 norm_num only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
   List.sum_append,List.sum_cons,List.sum_nil,Fin.sum_univ_succ,Fin.sum_univ_zero,
   F4.B6,Nat.choose,Fin.val_zero,Fin.val_succ,add_zero,zero_add,
   pow_zero,pow_one,Rat.cast_natCast,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h0 h1 h2 h3 h4 h5 h6 ⊢
 rw [h0,h1,h2,h3,h4,h5,h6]
 simp only [eval_scale,eval_add,eval_var,FK.Z3e,hv0,hv2]
 norm_num only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
 ring
end F8
namespace F9
open FV FP FQ FD FE FX
abbrev Packet:=ℕ×ℕ×ℕ×ℕ
def unpackMono (n:ℕ):List ℕ:=
 if n<64 then if n=0 then [] else [n-1]
 else if n<4096 then [n%64-1,n/64-1]
 else [n%64-1,n/64%64-1,n/4096-1]
def unpackTerms (a:ℤ) (b:ℕ):ℕ→ℕ→Raw
 | 0,_=>[]
 | n+1,z=>
    (unpackMono (z%262144),a*((((z>>>18)%2^b:ℕ):ℤ)-2^(b-1)))::unpackTerms a b n (z>>>(18+b))
def unpack (p:Packet):Raw:=unpackTerms (den/p.1:ℕ) p.2.1 p.2.2.1 p.2.2.2
def block (k:ℚ) (e:Zhr) (xs:List Term):Raw:=
 (joinR (accum k e templates (Zag k) xs)).filter fun t=>t.2!=0
def factor (t:Term):Bool:=match t with | .scalar ..=>true | _=>false
def groupA:=sevenTerms.filter factor
def groupB:=sevenTerms.filter (fun t=>!(factor t))
def sumA:Packet:=(4294967296,33,250,0x200046000c9c74001ac00193837ffd58003228b000aa0006450e00091000c861c00080000f3cd800002001e798ffb766003cf05fffc700079c6c05814000f3817fffb8001e696fffce8003cd2a0000e00079a4bffc0c000f343800004001e612fff7a8003cb060000c0007940c003be000f241809a2a001e182fff8700038e35fa946c0071c0c00076000e34b800408001c694fffe280038d260023d00071a2c0067f000e2c17ffbf8001c502fffe28003890608ed160070a0bd637fd00e0c17ffd82001a69afff82c0034d320070d00069a44010fd000d347802277e21a68cfff7b00034d11fff2800069a140137c8f0d3417ffe9c001a618ffeb700034c22000ac0006983bfff75dc0d3067fffcc001a608ffe4d80034c09ff3ad1206980bffffd000d2cb7fffd4001a5950000100034b25fffd80006962bfffbe000d2c37fffd6001a5150000500034a25fff370006942c00166000d2837ffffc001a4930002000034915fff8c0006921bffeda000d2087fe114001a40effca380034819ff9460006902400df0000d202801d74001a402ffa71c003471dfed0800068e33ff9b6000d1c48018e4001a384ffb7e00034705ff7fe00068c33ff847d00d184800090c01a30500680c0034605ffe3180068a2c01204000d14380022c001a209000810003440a000551806880bfccad000d0c37f9104001a104ffbb7e803420600ab50006820bffe29000c30c8033aa00186110093f40030c1e01a9042061833ff824000c304809b7c0018604fe289fb030c06000008006165c00001000c2497ffe8c0018411001610003081dfff2600061034000d2000c2047fe74c0018404ffbbc00030805ffe1800060e3bff9ba000c1c68024380018388fff300003070a0205a80060e0bffceb000c18680217ec018309005c350030609fe78a00060c0bff083000c1047f794800182050248118030406000008006061bff49c000c08280aa5e60181030000ee002cb060000b0005940c0003f000b2417ff810001628300168c002c306035608005140bfffec000a2417ffa240014283001b980028306015a30004920bffd1000091417ff2520012183001ce40020822003a60004103c00b7200082067ff77400104090061cc002080a000570004100bffc8500081c77ffa1c001038cffe92000207120043600040e13ff88e00081c17fffa8001030cffc5380020612000c000040c1400f1400081818044140010208ffcc000020409ff9400004080bffffe00080c37fe5b20010105005da00020206092304004020c001d700071c7800350000e38cffb1c0001c711fff1100038e1403fe780071c17fffa8000e30cff73c0001c6120003d00038c14029e800071818068cc000e209002300001c40a002e50003880c00fa5000708280c460000e102febfb4001c1060000080030c33fef67000618480005c000c3050067b6001860601e2320030824003ed000610280002c000c202fffff8001830e00ef380030413fcf3e00060818084a8000c082fcc0a620145061c992be02860bff6620004104801c5a0008204fa3c592010405fffff0002061bf3c6a00040827350aed808103039fe00010105e2a887601860b4a4090002081883d8e0004082facd1600041060000080002e0c25b6240003cf748872000079d00039c0000f2e000be00001e5401dc400003c97f1eaf00007871c3a3a4000e39ffea340001c5bfa0d0000038971915dc00070b08b883a000e0e0d45f7d801a6bd47caf40034c7fb80a000069100ba980000d1dfd22090001a3404083f0003447fd9204000684ff8f598000d0636da482001863f64c480003077fd1e5800060cdc77f60000c11f77050c001813fd1bcd0003017ea7e180005970355f80000b29fd64dc000164bffbdb80002c3800b180000514ffd9900000a0e0213ec000124c007a280002437e2ffb00004110412a0000081e7f61780001033ff24600002047aace9c00040301cca7000071dff30380000e33ff74000001c47ef94c00003850cf5e6c00070600cdda0000c33ffc1300001847f8f3c0000304eb105c20006061fde0d2000a2baa5426600143949f188800209081666f80040a27425ca00080d02c409e000c3bd3c4ba00010543f6790000205958348040020bffffee00001780bf4bc00001b03ba83a000031fcf4ec80000434bd96f80000782dbc6e80000cfc18d0880001011cb20000001663a5cdf40001)
def sumB:Packet:=(35184372088832,45,267,0xffffffe00006cc32000001c0000d982400000800001b3027fffff3c00036208fffff9000006c409fffff000000d8413ffee79ec6d1938e7ffffb17b3c3270afff2964400064e0e001532d3428c8a2bffaae63000191437ffb77c000032186fffbf309a003cf3601227af7cc079e0c000e30cd800f38d7e9fb3a52781e70300011d62e003cd2e000c7afa00079a53fffc684b400f349800003639801e68b001fa3588003cd0e00215e4d7807960bfffcfa62000f2817ff1019ac081e4830000079ec203c505fb2eb0386207860c003c91d1800e38d82b5d2959dd1c702fffc4efb40038d2dffdfa26880071a54000e7ecd800e3497fee16b9e001c68afffff3a000038d0dff9822341607160c0040c883000e2818001dbd70ba1c482f712e0464a03850629c813020e87060c0027f67b800d34d8007daf87001a698ff8f22d3a8034d21fef03cfec0069a3bfdd884c0000d34680085476c001a689000d853700034d09fec8511f10069a0c0016446b000d30c801492856801a610fff5464f80034c1e0008af65c006983400032081800d304801b2d8be001a60500c53cefa0034c0600003ba58006965c00029ae4800d2ca7fffe8ba6001a5930002898060034b16000407780006961c00028457e00d28a7fffb001d801a513000c82e010034a15ffe985980006941c000077ebc00d2497ffe05a92801a48b000748640003490e00126d571006904401eebcd3800d2078035cbd43001a40d006ba32ab0034811ff21070ee0069013fe28bd76800d2018058e6f8bc01a38f012f72500003471a0064b892c0068e23fe71e076000d1c2804820259801a383008024680003461a007b74b880068c23fff74280000d1827f97fbd52801a303001cf07420034515fedfad5f00068a1bffdd3818800d1047ff7e9d18001a204fffab67d00034406033511740006861c06efc5b8000d082804481f77001a102ff54b47788034106001d82d9c0061863fcc52f62a00c3087f6c12d43001860efe56fd6bc0030c1a007dbec7a0061823f6483b93000c30281d761dd200186030005d0e8b0030821ffa7bfca2006103c0036ad4d800c2067ffcb1a1980184090062d8ba7003080a01110dd98006100c0079d8b0800c1c780191e9f2001838cff6f2e1c400307120033ed1780060e13f7e96d33800c1c1800c59820c01830cff7a0438f0030611fe8f229d40060c14061d8999c00c181803df30a6c018209021ad9dfa0030409f6dfcaa0e006080c016c5d17800c0827eab4e035001810300000667b8030105fffc6a268c05960bfffd13dd800b2817fff02643a816483001fc5ecda02c505ffa5bda6aa05860bf2a7f7cf600a281800051fbc801448300176ad310028505ff91ae7f0005060bfa9759f04189241800bc2411ec122830036bf8380c24305ff8c6fd4c0041043ff168ab160082077fd236297401040d00223c7940020811fe78d61ea0041013ffea8ad36008201800dead9e801038f0017933af002071a005b8d1220040e23fef25b14c0081c2801dc6e25001038300015f14e802061a00eb2fe400040c23ffd007bd80081827fc3a91e10010302feefae0b6802041200d015e36004081401b01d8a8008101803497fdf4010104ff44c1dc40020205edb9ff7bc004020bffc55df560071c77ff95b188400e38d009c819ac001c712001df92140038e13f803239900071c18000ab410400e30d0118795dc001c611fff8439e80038c13fac2e66200071817f2e61d3e000e208ffb9ee6c0001c409ffa36b02c003880bfe0bb58580070827e773ef0d000e1030280aaef9001c105ffffef9cb0030c3402133676c0061847fff3e9f5000c304ff3091eba8018605fc3b8414c0030823ff829b3000061027fffaa894800c202ff10cc596001820a030c3bb8c003040bf7b5a8b88006041833f61c90560a282e366dd574d8143060099d88560020823fe3a5680000410285c3a2694c008203061cba700001020a657a96d54002040be3010cda80040418eabbef2cc3061835adfbfcc20008205be1396030001020c299772a4a0010417fffff4000000d990000054000001b1200001800000036140b2dbf9b0c003cf710bb98439c0079cfff8c2ef4a000f2dffe8331676001e53fc47487076003c992f1b5127200078afec8e46ab6800f0e810a2f1563601c7400573c09420038b7fffff9cdbe0071502f99366e3e00e24dd7f4effca001c2c640feb9cd480383843046f81200069adfa16bd520000d32023fa734b0001a43fa2b133c0000347816efc6c1c00068d0e38bd4a40000d120291628520001a140385445ca00034190d2b87cd0000619000005bd90000c2209b3abe90000183c02e1dbc4400030670614b4fb800060900e1c0fe20000c0a02e462112000180c009e422ec0002cb847f706209c00594fc14034a72000b25ffffec91dd00162c008480bc02002c3649a0e6475c805155f8993a7d3a00a260000225a7540142c01339f7300002834e80f09968400492ffffff7010e00915ff85f29cfdc0121c081cbcf45000208812647f6d800040e7e02106b3800081a00dba7f120001024000033bb00002028aa633c574000402cc4e548f0000071e5c9751f260000e3401181ffe00001c4820d6d2260000384eb7039b470000705804c2dabe8000c34007db02b000018480e18a787800030527315d17c8000606e18af329e3a00a2af014c9862f001437cf9bb95a00002090a86287400000409b17b6a6ee000080e6543d258edc00c385877057c800010478130bcbf000020683fa44e6c800020c00002000000001d800006c0000000370000040000000066000008000000009c0000300000000117e2ad1bff000001b0038f12578000032073ab184100000451afd8f770000007ac8baf10c000000ced1b699ac0000011dc69b00000000013a49d0fda6000001)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev checkA:block (9/8) FX.energy7 groupA=unpack sumA:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev checkB:block (9/8) FX.energy7 groupB=unpack sumB:=by decide +kernel
def Zah:Raw:=keyRows [unpack sumA,unpack sumB]
abbrev nonnegative (c:Data 7) (hκ:c.K ≤ (9/8:ℝ))
   (hE:eval c.raw FX.energy7 ≤ 0) (hER:eval c.reflection.raw FX.energy7 ≤ 0):
   0 ≤ eval c.raw (fromRaw Zah):=by
 have hp (ts:List Term):0 ≤ valR c.raw (block (9/8) FX.energy7 ts):=by
   rw [block,trimRVal,joinVal]
   have he:=Zb6 c (9/8) FX.energy7 templates (Zag (9/8)) (by norm_num;exact hκ) hE hER ts
   rw [fromVal] at he
   have hd:(0:ℝ)<den:=by norm_num [den]
   have hh:=mul_nonneg he hd.le
   rwa [div_mul_cancel₀ _ hd.ne'] at hh
 rw [Zah,fromVal,keyRowsVal,←checkA,←checkB]
 apply div_nonneg _ (by norm_num [den])
 simp only [List.flatten_cons,List.flatten_nil,List.append_nil,FX.pairSum]
 exact add_nonneg (hp groupA) (hp groupB)
def Zai:Raw:=residual FX.energy7
 (sevenParts Zah)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev energyEven:FY.evenCode FX.energy7=FX.energy7:=by
 decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev sevenCheck:ResidualOK Zai:=by decide +kernel
abbrev seven (c:Data 7) (hκ:c.K ≤ (9/8:ℝ))
   (hE:eval c.raw FX.energy7 ≤ 0):0 ≤ eval c.raw FX.energy7:=by
 have havg:=Z35 c FX.energy7
 rw [energyEven] at havg
 have hER:eval c.reflection.raw FX.energy7 ≤ 0:=by linarith
 have hp:=nonnegative c hκ hE hER
 exact Zak c FX.energy7 Zah (by decide +kernel) hp sevenCheck
def Z9c:Fin 7 → List Term:=
 ![Zbu,Zbw,Zby,Zc0,Zc2,Zc4,Zc6]
def classTerms:Fin 6 → List Term:=
 ![Zbv,Zbx,Zbz,Zc1,Zc3,Zc5]
def partIndex (t:Term):ℕ:=match t with
 | .scalar ..=>0
 | .gram f _=>if f<33 ∨ (140≤f ∧ f<182) then 1 else if f<115 ∨ 137≤f then 4 else if f<128 then 2 else 3
def piece (i:Fin 7) (k:ℕ):List Term:=(Z9c i).filter fun t=>partIndex t==k
abbrev Packed:=ℕ×ℕ×ℕ×ℕ×ℕ
def variableAux (a:ℤ) (b m:ℕ):ℕ→ℕ→ℕ→ℕ→Raw
 | 0,_,_,_=>[]
 | n+1,ms,d,z=>if ms%2=0 then variableAux a b m n (ms>>>1) (d>>>18) z
    else
     let k:=z%4
     let w:=if k=3 then m else (k+1)*b
     (unpackMono (d%262144),a*((((z>>>2)%2^w:ℕ):ℤ)-2^(w-1)))::variableAux a b m n (ms>>>1) (d>>>18) (z>>>(w+2))
def variablePack (n d:ℕ) (p:Packed):Raw:=variableAux (den/p.1:ℕ) p.2.1 p.2.2.1 n p.2.2.2.1 d p.2.2.2.2
def unita0 (i:Fin 7):Raw:=variablePack 492 0x74209b0826590995c265705944265105930c64c11930264609910464409908264205904160e0980c25d70975c15d10974415ce3973855ce0d730c5cc1173025c60971815c51571435c41171025c30d70825c205704154209330c4c20920c244e39138544e0d11824460511454450d11044440910c344209108144105014240308f3cd3cf20f3c73cf18f3c43cf08f3c13ce34f3883ce1cf3863ce10f3823ce04f34a3cd24f3453cd0cf3033cb20f2c73cb18f2c43cb08f2c13ca20f2873ca18f2843ca08f2813c920f2473c918f2443c908f2413c814f2033c714f1c33c614f1833c510f1423c504f1033c308f0c138e34e38c38e20e38738e18e38438e08e38138d28e34938d14e34338c28e30338b20e2c738b18e2c438b08e2c138a20e28738a18e28438a08e28138920e24738918e24438908e24138814e20338714e1c338614e18338510e14238504e10338308e0c134d34d34c34d20d34734d18d34434d08d34134c30d30834c1cd30634c10d30234c04d2cb34b28d2c934b14d2c334a28d28934a14d28334924d2453490cd2083481cd20634810d20234804d1c734718d1c434708d1c134618d18434608d18134514d14334410d10234404d0c334208d08134104c30c30c20c30730c18c30430c08c30130b2cc2ca30b24c2c530b0cc28a30a24c28530a0cc24930914c24330820c20730818c20430808c2013071cc1c630710c1c230704c18630610c18230604c1453050cc10430408c1013030cc08230204c0412cb20b2c72cb18b2c42cb08b2c12ca20b2872ca18b2842ca08b2812c920b2472c918b2442c908b2412c814b2032c714b1c32c614b1832c510b1422c504b1032c308b0c128a20a28728a18a28428a08a28128920a24728918a24428908a24128814a20328714a1c328614a18328510a14228504a10328308a0c12492092472491892442490892412481492032471491c32461491832451091422450491032430890c12082082072081882042080882012071c81c62071081c22070481862061081822060481452050c81042040881012030c80822020480411c71c71c61c71071c21c70471861c61071821c60471451c50c71041c40871011c30c70821c20470411861861841860861811851461431841061021840460c31820860811810451441450851411440c50c21430441041040841011030c40821020440410c30830c108208208108104104101d0806c201a68069001a3806420175c05d30173005c80171c05c60171005c20170405420134c04cc0132004c20130404830110804410100c03cf00f3803cb00f2803c900f0c038e00e2c038a00e24038500e0c034d00d30034800d1c034600d10034200d04030c00c20030700c18030400c08030100b2c02ca00b2402c500b0c028a00a24028500a0c02490090c02080081c02060081002020080401c70071801c40070801c10061801840060801810051401430041001020040400c300208008100104001d0006c00190005c00150004c001100034000c000200007000180004000080001 (![(134217728,8,28,0x337f3fcefd060202000000000410c20030c066cfd8007fff2bff040fffe520000000030c0643001fffeffff9ffcfec7f7c0fcba404be5e413ffbf3f8a1f,0x225015b0061bf50280b4a0a035902928060a5d827ad140a08b1026d805e40b02672a4092f2dc295005a9c9027f5b40a0834027ea100b00883ec60f658e027e6ec0b00406a80a475d029ef240be137025ee960900758062b1b827902c0a8040280816de0b1241c01f9cd02819200a075c027f36e09e702027ef980a0c9902c0100a0300a030080806020180c0604017ee06278190c0624018400667016700616817ec06140187805e501748061a01844060301a01e5016b60694816c4060408824bc0636cf828a1a8096a01ad7320a45f902a01c17502811b00a2603027c2b009f3290280a400a15f6827efc809f0980290c6809cbb88283a6009e774028651009e6bc028a05809e1de027f29c0a031902833c409f9cd027ab1008d601ca805a7ec0280cda09efec4297da009bc25828de5a0a904c8277dba09c9e90286ab20a0db982793780a0ea30286ae40a060d026d6c80a3b17027930409db7002501f36f027883b09e763027026a67825fdc40a293b82a360613bc828489809e4de82872030a06688291ad00a6067028cc8809eb95826955409eef302a0275ff82473d409c57a0283c9e0a02ac022fd9e094d6902e8c85a3a48257fac0900ad5c60b8d45428acec0a0bea8280ede09cb3e829874c0ab7f53ac007986021f26609f701ac15a0b867a02697da20c414982bee110949f80281c05d0016740614c10296c100a3b8440361006120172005fc81145720a0c27c27e6b309ee03c2b02c07c405ef01502218dc27eb9009c2014286005ee018a8b20a5459028f08e898e0c0280a3809a4c980c1d79fd264200a800a06873a87bfd89bf4462fc7e40ba5dcca95f420ad96c826990cc0ddacc80397674ba22bd6c3706e40a6c24a2a5dd698f066a5036241a80e18017dc04daffd6db2cf095aa3422567780eb531a03),(1073741824,8,31,0x5967c0c5ec60cbf761ef8ebf7cec0ef3e3d40efd8007ffc237f03efffedfefb0c26fbeff2fbfc3fffffffffffffedfefc185c4ace5f3ff97ffffbf9fff,0x7d7c008026c029f6e0091bfc02830200a0a10027454009f8c05006faa9380385c200ac3b00283283201c1336b00de6f040070265140382bd1601c0dbc500e04018100547c8027d1f0099e28027888009f5f002b54000af001c100728018100690017f12009fd08027f40009fcd0027ef000a08d00294005d80174005c001ac0064c0156004f00106006059002816400a059002e800658017000650017f6e00a48014600602f0027f30009fda002b80060adc0282c200a0bac02814b00a3f080285b980a100184006180180fa00b1c013a005e80187c8009e45802865400a1fd802836e009e9f8028242009e840028172009f988025c7a00a50019a0068c01c500508018200440017f78009fd30027e96009fda8027a00630013400490018400408019b005500112007980180b000868017f6c009fc01da006b001540062458028ad500a339c028ae000ac1ec02812261c5bf002ec00bf0030200c05d004cc008200303b0014a1f0050b3401338d0042000c0c2005408c0141660054e24013fbc004e6700137dd00523d8012f00334140127b3d850200a8d8805bd5d4128d88050200c08030400b08020100ca0033400d2002fe18013d50804fd900143280050400c0850055800ba04004fa580140b0005032e0140fc8050176013d6c4050d840143e800511f0014457005066c011b002f6f0013fb9004f5e40121002f36c01433700489380139e500532f0014edb8053ce4015346004ad60013991004dd5c01386c004d4ec013cf0004be340118dd0050328d0037f005fc018c0060b70027e005eb8c0282005a001857e009f801925d00a2ba402863c00868017ee54a01c23a804feff0153cc805865101561e0051c670141403700f2640027e29ba01c3802c40090803022401769000519a00148e60053800edf300509e201407f005a238014088ee00df9b8e0071ee00141808000deccf380785da0148ae004efa4013f29b800d95a402780061a300254f2009f573b007d0140148cd0050ded7c034321808313e028f4d00a051c02753a00a200002782700a0428580704d48cf381005e5fe9006ef78850312f4009fad344070c93a00364cb0d01c4620800deed91c06f3f8013e931d00e07768806f8af6c038d53009f8017e0063bc00282480097c90027e805d66e0283908781bf402f22778037980588900280ba009f99402808e0095001e05e2da64d002049500a0818028234789ee5c425f33609008a1c809d7900283672181bb2d8050d50000383f5dd01bc139b00d36000281b21161d99af44fd6626037c8a5801c0ce22d0ec5040281e48001c3cc0050f7f2a0384a95ec9bc342b00e12e60006c80f480385c5bd81c1bfe380f4ef69a90f3d041c48496c0e38e12e074a84b603a8613a01b73ce240e0c080283216a01c08030200c0da0600e3c10028468f09f7464006fac7b5ab887c5e41bba7c3e0ca874b40754475d03),(1073741824,8,31,0x5d67c4cdec604bb760efbeff0cec0e7beff6ff7f826effd2a7f00dfffe7fefb6ff67f6ef3fffdffffffffefffffedfefc0bfc41bd7f1f3fbffffbf8f3f,0x2a780050df4013788004c23801219d0051ee4015588004f8dc013f502600df6e400075f300145f00050200c0f89f00e05df30070200bdcb0800c4d640283d87801c09da000e040181005e5a8026834009e8400254f000a83a802a1006c401bd00774010f005a00134004a801c40060d480276006c801ae005a00174005fd5802811c00a0360027e5400a02200296005f9e8027e84009f6e8028105009b00174005f8017e86009d8015c004e001811100ac001808300a02a80292d5009e97002ae005fd98021c0071001d6005e838027ade00a04180285a100bb80185e600a16b0028092009e7080255804ea81020061670027ee6009f57802580400a2438020a00616ac02c3005fb600281c400a18f802809b00a071c027b8e809e7bc02792400a0720026d1000a2c28025ba0009fd14028100603980281005fc6802ba004a801f200602a8027f6c00a17dc0276ec009df6002613e009e9900282cd00a2980027c8c009f198028600648c0027d0063a940296c300a201202877b00859f8027ed3fb01be17004fe00c3dd004e36c01359c004f6b001508e405af9fc14fd0005043c01424f005aef4014099ce00dfb7330070bda011d2f004fd3801489c8058800c403005023bc4037f00616d0022de800a16d0029500602a80280c500b50017efb00a700188ba00a25c8028174009d1300278b8009e1400280c600a268002820060801e8005f6f8025c005a001620067c017f2b00a039002a22800a90d0028200617580263fb0091fc00245e6009ded002b8ca00a70018330009ba48028086009e5b8027e8200a097002814600a156c0280b200a625802997800a0401809e00b98017f64009fc80027cb000a36e0027e1200a1b700275ec009fb780276a6009c508028b2b00a1c8802926300a02e00289b600a2c44027d3200a3ca0027b7e00a5ba8028cbe0095ef80272e300a30e0024e96009fd0802a490782e1a64f90b0bf6623db600b1261a04700a0ee002370c00a1034027c8f00a30e0028ec200aaae002790a00a6d3002c7f400af8017b8000a045648070225c003c29400a0e48023989008aba802095a00a19b8026d62009e4e402baf280a05840282260094bf9c22c4b80a8ad8028f5d00a0dff1406fce1f8036d7200953bc02c0e1809fbbf6007022050036c4c00be07d0281a2a035c0802f4f9d40375916b41d442804fb0b0603c33c009bb6a4c0706236c037c208601bf7e3a00de998027e2200a77900285e1ac01b933004fcdb1c037d791401bf002fc00be16c049392013f8f80501ef0135d24050a6dd8037605809d8651806f3790145bfe04eeed0177003458c014297005088c3b034cf4209fb65580702df013f1b7780e039e029227009b11c027e806060185686701bf0ce100e22c22c0707a73c037a686301a141c0502c4cc03c608208ccb9a282798001be7274c9e04788006fd6fda437eec00a155228070afcfa9b79591e81c1b11080db7878406fb5cec8384f35e81c0cb4279e480b4487151bad8390cc1b81d9a12d40e72c47406e8822a03855aa201c08030200c205cc00dfa4fa006fb686b1f8a3c6721bbc7a470c7baa5c0759c2fb03),(268435456,8,29,0x9df67c7cdc7f978b7600fbeff6cec00fbefe67fef82685fe27ff04dfffe7f0c30c04ffeff7fffc7fffffffffffffedfffe0bd861ff7e3f7bbfbffbfc9bf,0x601a000c169804ed8a0139dd605151a0102c02b000b3484057a80c49d805d600b8d880490a80149304051ae30137ec2053c96014a190052bfe015811804e39a011134004cf5d815a588054af70170402ba80fcc036800bb67e04f5de010be030e00c1cf404ed8a013f2c204b400c34e0058042202f800bdc02f700bdc031f00c113204d000cca030200c08030200d98030102813ec02fb00bec027d00bfbd6050c00ba0030c00bfa08050c00e6c02f700bd0026d00cdc0301d581407560501d5814152204f56d812b8036580bfb9c04fee7013fb9c04fa00c102405023201408c8050232013ee2804fe30013ed64050962013ed64051007013ed6404f56401436340502f7013eff0057100e01c50090a030251013f55a0505ea014105c05041f013fbbc04f98f013d28405022b0140403016601600fe99014040301060120802fc92013ef34041e00c2a03011201674030219816010bcd013e06c0503f28138a038d80f1c030416c051e050c8a812f875acff00be83804804300404fefc013f84804f100c071c04fd01013f1e0042480e140316d2014127404f4548141802f042914388384ec0d013ed50051ea7014ad4dc48037c14046f06214bac0054200acd0302d4013eda204fd7a01410c2053a00f7402fd69814a6032a80caa030100c371404f99cc115c02570095c02f24c0141730050165013f4c0050165013f4c0050165013f4c004fcff013a40303ac0141e7804fe03816a203a900ea4038041ab4040a40bf4d40505a1013f4d40505a0013f4d40505a1013c63404f422014a0de057280c0510052700c049e050119013f88c05026c013f99c050200a5c02fa5f814235a04ea4c014077404eea201416a604f97d013f71604d8710140b9c050eb6013ecc004effd013bbfe0501dd0118c02fca681405a0050b05c14435004f75001423e405164c01418d004f41a015538e056617013fab80510b70148cf404e43681310080518a901375120534d98138434050748814371c04edab3926ec70539170142420058cb1414f9cc04c122013aac20516078131e04053871013a0e804f0de4139a22c5803d277d0373706607035e814603204a2d5c14f13104db0f040e19884c18da1504b300a3dfd04dcdb013f6d80524a80142f3c403ad3a40a406b0280a2809fd76027d06a09c19582201fd4c8280cc609e6b0028624c206403e7ca04e8b5c80df853024fe05c985027300606d402848e80a108f4e1c568004d2bac148aac84400f0143883850167a142fad04f1a241701094b5f0dee9c0288d6c707db8ba13cc322837eea80a83db82834040a138e0206c100a17a5426b53749ec7202c921e0a18afd71bcf9f203d884609c775301bd10340385d28e070a47d9ce5c13bc1c67a78838c38e1877752030e44cacc1b8e518839340628dc029007409f6e3027b35008124d528bf56406de228a0c69ba401dc297183),(2147483648,8,32,0xb5f67c7cde466cbf7e0ffffffbefccffbffff6aef83f833bf4ff04dfffe7fffffffffffffffffefffffffffffffffffefe0b5c65fe7fbb7fff3fbffcdbf,0x210017b5800a4aa002331c008a0300280b61400de7500276ac009fdf8e803831600b339002876c009fb8bf0037dfa7d00e02f07003c5680094c7802d42c00ae07002808e8200e05053803588e009fca0c003cfda00a0225100380a92800e0801841000887c8025d4c009f801840057f4802331c00ad220029a0067801aa005e001c2004e00180b000a036002812000b0001826800a8e88028c0063001900062001b80059801809800a025002809000a03e0028c9000b680181d400a0930028340009fd30027b4c009e460027efc009f9a0027ec8009c9e0027e5c00a0d60027c005f001a000520018d9e00a040181a400a0ac0028216009fb70029a180093804027e805fd8178005f001e40057001815c00938017eb8009f85002812400be001080062cd00291a400a2f9002d0005fa600260dc009edb00279d0009d78002ab98009eef00232d000830013f5c00b8b8e0287c800a0bca828200608017e0060801ab0060c018400610018180680970a009f9f002823c00a0230028728009fcd80218005de80027cc0009f8018ba000a20a0027c005d7a00277d8009c9c180d0c89fdc1681f2ffa2ee005fa300293c400aaf38028187009c96002989a00a034db8037e0053ac0027c0078d90025844009a1e0027f3400a6a00028ca400a020da80394a600a0f40028081e800e038ae0037e06e000e32b8027f786800d4600028d1800952a0024fb8009227a027e005fd01f0035b81e0940f0028c0063001c4005f0017f66008a801814000a0510028348009fdd0027a88009c3b8027f1c009fc80027dfc00ba001847000a2e40027800490017800490017e5400a183002840060d400281be009b0016564009ebe002888800a22a0028d7c009b1c8026c46009bca0027148009bd70026c6c00a6ce0028de400967e00280e0009f3a00282d0009faa002773000a6fc00282a400a0a4002886a009d8e0021488009115802966c00a8148029bd4009da180286fe00a48d00270e4009b8a00260000097740027ad000969f0027e38009f7400223e400991900280a1b000dd43002a2f600a9150027d4600a04f0027f4b00a69400275f400a542002a6f4009fd1010035ff600a5a8002502400b7ec002894a00a5470027af6009aa60027f7e8400e338002393200840f00280e400a1c3c027a03009aa20028d4000ad5280278a300a8ce002595c0087de0029298009c2e002808b5a00e026c400380817c00e84d002bedc009fa0958037ccc00a463c024c6a00a97500280e3e600e2ab00280877800c7ca00280ad1c00f5bb0028664009e780027ee61500cd1ec025e0060bd002553590a10f0027f4f6980e0cae3ce3679200aa93e027ec2ad80d78c8027d1db480dcaa5fe63047f809ea77a0637f30ba00dbaf36403855a3f00df8a1e40378005fbe7b0033404009cf1002819c7e00dfbac8003815b6600df001a9a400959700280d40200d3a9c020e0500a3c0174a500a297002318300a292c94038081009af80ac037c0700939c6027f7704e0e1070026abc00a090002982bb8f1e81888080d20ec02b4d4009fafe7c03a022e3c02b549008e5f0027edd00808018560f600dfbd730036aeb00a2587fc0383c3a300de74f38035e7a80a07daa0037dabc6c0df70f68038196b300df3dc2403427000a0a86a6c384f02950dec7ccc0377323728de9ed47838a39c800dee45b70384eed498e3bf152038e067268e528a0703baca5080e5ec8fd43707cf979e1001824fbe00e08018114e000da23802967c009ebfc080389ccacf4dd3e6d40314f9c200edd55fba3),(536870912,8,30,0xd7f77ffefec60edf9fe3cf3cffcffc3fdffffea40fff8233d7ffffffffffffcf3e3ffffffffffeffffffffcfffffffffff19fc79fe5fff7fbfbffffffff,0x80805fe01852d0097b60028243009e8a6028bc2009ac017f005870002888000a84a0027dbd00a082402630400888ec02a59d00a4c017dea80a18280278350099ba402af0d00a7d74028e7e00b0b6e027c49009a7cc023c8c00aa5a20276c180ae52002aef580a02018080603c4026d31809da017bf38097b60027dbd00a3538027f805fe0180805d8017d805e2017f005f801d30077c01903a00af40151005d001de005f4018a0065c018c805c001818e00a174c0281c580a2c017ee1009eac8027e50009fc017af700a3401824c009d8017f430099001808300a08500280cd00a2e018e00664017ee5009fbf2026d18409bc018900604018a006480128006023402148063c0192007a8017e8d009bc01fd006025802809200a05800228005f35c025f0050801580065e2002090057cf4027b006064c02a5a800a07600280de00a025c0280805fe018080623018cf580a0401d20052c01760068401831e009f498029f005f04402f8004bc018296009fd1002850800a0768027af8009f21c02690060957027d49409d6810280805c820027d7b0096801c98060300027f00c0a07d0028f8980a835f02700077c0181f70098401de005fdc8027a1b00b78016997009c11c0281f700a93d40275006800180d600a027c02f6006407402e800602f00298ac00ab2e00222ee009f62c026f7500a2c8a02a6005be01de00606fc0251e800aa284027f728095a580271ee009d9fc027f805fc018e005e8013a0057401fa00604017d93009ea220230006300181cc00a1e46027f0047401819b009c401818e00af6018139009d118025c80612018680604800264fa809ea3402789cc0b4401e1005fc3802a59e009b5a8025963009a80157005980150005f86c02871f00a0c24028192009f45002594700921e002426d80a052402818b80a0a2e0272e200a0a62025187809fd3c027eb9009fcb0027e7800a4401790a009f7c0027d7a009bfb0028ceb00a08ce380e2601ca005bc0180e200a041802837000a02a6027d40008dc017f400097b700289390099f300279fc00a153802b0006021c0266cf808937c026b0000ba6015f0a0093f840288fa00bce017c00009e73e0289a300af87e0294a88096d1e02b9005a5d802d8bc00bc65402950000a16ee02af0580a1cac0256b000a78e20260e5809e46c02787800a040602b735009c2e38255a780a7bb402736a80b5ea50253d080a950d0282805b4ec02603300a10015b5000a0c589a0dd86802a259009f7dcd30df500027cdf8803709b8c83865900883f2027cf4ba83c24d809b78a880ed56802a5e8009fc0181005bc54024f75009f25c02b69700a6b56027d1100ac44c029474809fc018272009f634027f7000a2064026aadc09bbba027f405ec9b028580809ba7a0287af9d837dc05c394500daa8e825f7ec0a036c027908d89f54f5282b6c0a37dc028d3ca8b3ea8029273009c620027c0500804b502930200a1421028d86c09a6cf0280c060f01846fdb83746000a1f9ca40e0f8ca80de35d7c0dd56b0282414203130e50aff3c027b5e8095fd302be6fa0900c402706d00a0ca03d4dee85800fab40027692ce037770877b885df9037c2ce3c386aff4c39126f6c38f04c3838f117cc3b54fa103a4f694036a9535f380805fe018875809d97a028080602018633809d3c602767f008d7da027b51ab9b8bfabd57722895431325fa03ba2b362b),(67108864,8,27,0x793f7cffec006bf7e01c7ffffcfc317df7ff6ae8834823b04ffef9f7fef81c71c0fdffcf9fffffffffefffffffdfcfefce9dc55fc5e3d3fbfffbbf8fbf,0x1f0398292e05f6e802842e409f4ad0283f1a09b4817a2066e017b6e409dc92a2a2605f76842842400a9f81a02031d42873e409f7a78288406407870e0a044d4283c790a267cc27eaef0a4090261017c0e6096fc181b600a058181b0608c17d60610816f18634818fc06540178c06bd8182e2c0a25817ea064098e0603af826ad06a801b28070d81576041f01e8305b68165c05a7817ee5c098a01d360638817a405c78179205670180c820a02278280c400a0652823fe060339427a14f8a80e01f281836068067a0661818119809c101809900a05bc02be80475017e204908195605fb39828410609f872027e8a00b8c817e92c0a3ba482cf005b041a01c0a024081685c06020aa6c27028080fa809fc158262c0603eb02bd406407f48e0a050150204c88271706c481e8b0628c1e7b05efd6c280dd60a406028020300401007bdd00a213d827efc508100180bbc0a02ae0284028092f81f3406091c028802409d5d44266c05f3ef02ce4066a817f405e081e0a062fa18281905d881c01a70189a064d817ebd40ab8017540602df8266406ca818d607b2017eba60a02e2c284d05ecc17d28a09e5c1834a98a8036e07250183f9e09eb5e027c0ca0b3801c4604c8013bc07180179af009e87f82786ac0a05b74282ca60a04e2027e2f10a1370827e16f09fb68027e5e009f153827c0920bc6817f62008c381809fa09fd25027ba2209e98c8290db3093181819da0a0a14427f6f40a0683422fd860416c2bdc07f4018251a09f281c263f05fc79025b406266e828084d0a0503827ea2709d75a028115609fa15c27d83a09e52582dff04e88186ca50a0ad4c2808220a09ab4281f180a045d827ab640a075f827f22e0a413602980a8091881834100a2741028a4ba09fca3c2839eb08da4109c05e3a9428164a09dd813c8860fad42954980a20b7626c9c18a28498249907418178fc009ef8183f0615ec927a8b10a02990268de709ac8e906ed598146e7dc52e432134d81f0e4c0c827edc30900a01807edfc88dd01848c80a02dec27f3090a3c8242601804d805e2a6c27bd49ca03818fd85fc77e298185f5c382c5e5609ba1b106f7b3793e880454740bf62a04fb348148e0bc50109813c5c144ce7341406a48503a3813f538047840bfb5cc51f6b890ef8338ab6146dfec4cca6f13f0c8a51903d1370c4d507c5c13a3860548c0c8d1c84d569393e0e904f46f3941e4284c92c1117d610423bdc1630370556b56f491bba0e4fc64873925c1599940ceae0c546d79b0d3813ca0a409020279428132e0a07e3c2654ab9bea6842060440848a78876f29c23)] i)
def unita2 (i:Fin 7):Raw:=variablePack 153 0x196426590595c26570594426510591826460591026440590826420590416180986016120984816100984016090982416050981415d70975c15d10974415c60971815c40971015c20970815c105248249205240249005224248905214248505144245105118244605110244405108244205104141009040140909024140509014124908924124508914118608618118408610118208608118104514214504410210404408210204404108208208108104104101d08074101b0806c10196406570194406460191006420190406180184806100182406050175c05d10171805c40170805c10150805410130804c101248049001224048501144044601110044201104041001024040500d08034100c0803010092402450080802010070801c100618018400608018100514010400408010100208008100104001d0006c00190005c00150004c001100034000c000200007000180004000080001 (![(1099511627776,12,40,0xafbfff7dfffeffffffdfffffffffffffffffff,0x20b8d2000281dbba200a171a400028981d06171a46f0256f1d86fa44fda02ca7479710919eb034028fce9a61b7032cc278161060ee00ed82847c5c5f08f723027d358c60ee10c1826d2dcc6292a909c282cb40000baa412f802780efa0009bdf755e07374f14f10d0f93634056226c2a2140820b8f35b289526de290e35bba17ecee01e89dcb32178f371430a8570017d9e18f90a6536a1868ebbc209fa6980002b6fc82200a0054327b27e335b4009ded02c4d2be7cb4b30a1091bb0e26f5c1f2e09f1c829894bfe3109d6022178f41d0709a6dc0180245f8c0aa9d829b152f9028a9cc3e149c3b2b20a28f467e37bd0a0d0e40942e3e18b008c0e80e03460164936b779cf1e8fb6d6283b093708a3353076822749ee36893a6fe83c28850a23930ecda4b8212265ea78c09e7ab1d9c2994de9bd02dde90f1b4e38303a05ea40016bad8c1c10c553c470026a19cbe009f950bdc027b9f964009de053e88a888d5e89ca2aaf99aa4388f1640882d5b3be65166e77016f2a38b0439fabf1e5d5b0a29d961992d42b2e3009f753e400259d2cf95aa5075eb35288164000094a17d9462b8011b7788a9bc3ea002e4db88db89aa380260038c41cdb919cba03434a9883869009ca59bd4626de29cd009e336a0f626c64965d4a7a4851dc29b45a62670dfc8bfaef67743fdd74a0d762eae23171f0637319ea003b26c307488b5d2ec0028d5aaa5fb8e276c3a4ca38a3cfcf1bce6ce5c00028855d5083cd2fec578022f7d7ca499d2225200db9a96e20d74dc10a41a14f8a743734eb3fa383ed226f2a5218a3e6e2d2f2368b211d00950ea9ab6f3ad3c44ef32e8d373311265dea81024f09b7010423f9ba80000be6d715ca23c7499660be74de93e26c0c1c721cdf14f8b6126fbfad8822fde6b07872ab6eee3ea0df6010000284ff800009430cf70583),(1099511627776,12,39,0x157ffffbfffffffffffffffffffffffffffffff,0x38e6c68b850e6ae24014439c10b04c735e8d393f70002697d0ff59473411f004f62c86981723219af4506b6be8013ecea8ec4cfe9671a01373d601274f774b200142445ee2850b32b4c01373d43a834f7747e80148567176852d17470014487647105168f000013d109e4404445eb80b51992fb6005277068ec337d544a0009e70aba6026f629ca2a9ed9c5680051f3aa4e3f411c5b0004e019007953d4c4260053e74aed454238990004e96d52f45408c6b7004c3be670614ced5000051115078f9430ef7e004b4275c63d51193bb005172c2670137f14ff674e322e440144e2c412d50760dfa013806529fd4f5312d00141c7e1ee04fd908d8014dd61a870d00e78760137a2322814e9a26b4015802f1f634b79b83601430a0e6984d8077140115319f8604c86887f6f50d569c80518166d1c340055a0804b2b2ffbd54302b760058bf6983d924d08f74054bb94f0014307eac205077c17e297349586ca4b998b1c01413dac3050000afd2ff99b0c9b0f40002861070000942e3c00028044b0000a976c2e41a6d5d856cca527ec6d767205a6633d4f7f582d5d0694374ed43a770bcd50693726d128aa8716c58764c0001335d2800042a08fee9538c5629ce5227edf33035df7a7bd75a4983291852f65940014a34af524cde689d600297724b703946f55ee8ab6414c6009d5d037402820630000a0111afac2a303078509bf95ffaa07bc01407c14b31ecc8dca379e71813e4da9f6053fc2ec9013dbc15000554ff52581344322c0053e95f67014e124b48056452e87292ec95a000517a81801549f6a9000524c11a2c0f652bc97915d46d2d64c493928df3af8bc6cab50936e5d5922cc66069f0a73724798876e6f7a6013497d4ba38efb5a90688724baec21935a34714acf9a7985062a1d9300001ba2d02b7c495628ca4135d90b8e68d84d574c8a7376c071994851b48e86ea2145f90a760aa97f0831441c0000a6bbe4000067d7c380f83),(2199023255552,12,39,0x7bffc3dfffeffffffdfffffffffffffffffff,0xf953b0bfdb002ddf6a487038f4af8440b3bd03faa27980df500ab84ed3fea6d57e3aa89cb938e4326a1d01cd0a219625802979084f609cb92980126a1e25c1095dfd1f742933c9e3a880ec0fd6d2220e36538a519872bec76f839fbc131dec3f688e764001cac7450e621ad470538b6e4d8663ea292b8d3d12458a1a2efa94e0a329dc52106fd999445cf1cb84a62b000015601800004ecbb9bec1417c8e160481f669a795647ecf64513416592951eabbd984e69cc97b94f6d3e76c4d866b98d92b8d44f844dc6c427e13a4aa8e40573776bf4d41ee7f17e53d21b7fc944a03140851d5c762613781646104515580e21352427a7042fe4350011f018aae353e4578769735b3a1934fdfb136411f522c8fa4eb419bb91482b74dc18f4fd6b4d82a64cea3c09d463b50a29702f5a7998c5cef072522a760c3c8002b49e17ffc33d3186800a32dca3f3621c41a1b69e77b2137ac8f8d55ba996a35fae29e57159b45b23bebb5a578819cee954bd8e5304b353c1901513b232b04585db04916eef98bb2cbde6ef94522aa5a9bf2da45f1876299029d1368d31b2ebaa6dab3f009039f6e53000a5b96ed2246c2047e0015ecb12b984df3f3395339139d7f801c36824c0054754db27b3cefc815f5757d485d137765cdb5eeecde71c62bb398dee49bbf93c6f4715a06c1410b9a807104edd5d600147dc36a004afb48300156ddbec00500706d8013bbcdb1304f260780014a8115f22ce7c1cfb00299933a09bbafd6fa0e98f53316190a31917f34a9b99c801c4430be2caf94a9419f280e9421c2b707bbbe62ecb344330f6b0fe3ae0c2f4741d01d1011b220236c4f15271a12475ddf317653347a9b05aa351253d626cb5da9b45ad9dd8535af359cecc7299f7a9e881dc9a668f6af6a5ea77036cdfac5d9559029d13641be1138cc3),(1099511627776,12,39,0x7bffc3dfffeffffffdfffffffffffffffffff,0x2009e11ba27633904fdb8cab52919b79dc0aa7910e3a26367d6da0a2fb3b72167f5300dc49f0680c89277c57cc68a0a733202a8617f4b409f066e265a77c512c289cfd40ea6a8dfff78f49a944a8a1a52b032accaf8c2033b2a2e4a18308897d293eaef7909390a258293f0a87e83bd869e909865426d6943e74a4b07162728fd020b1ca277b3bec28447293789b086000028e03e00009ffd4c2b2a8510ee4a09bcc0fe46aa11c2d144a08848ce0257bac1db09f4e84788e9227b24b29e90a055826d68fb0c49dbb820f427b42138f8a5682ffeb68a3db841ea40178aa427fed67228a55c8940566b443b85897c6268d32905519a1099de4c8c020c2de1548aa7a30e0caafbbe53ae9fdfa148626e0479e68a1c970c5d2a3f70c330a01c4b075a8da804f509faaed0002f00960bf38bb9f8c122802708dd09ee8e0117cb8533892be07c00287b3080009c9a18000282d9b0000abb54e8002808a31c00b01b47aa826b30c2578aadfb3840296e4e50009eadb6e8029757f26008f205c6802c4d1480009830340002668a482c01b57fc5a00517da200012ab9573a00ce5a91acf29a9f58240b905f636727641bf950a9bb4a800235c395c00b49dea8002874103400a52dca000282d975600a778c9a002406a42028b7f2189d0296f0c6f008d1397a80275635720094be2d1a6298a235b80a3e379bfb25beaecb60a80e481c028d2443e00a24c8280aa68eebf1c0b557d701da672e21e50aca446e402294245200b7a42d571a5d3928ec19d28e0628046a6e2280148c8ead800f395cee002a1f6480009be694711d783aecaa3d39ad1d40009719f1720074ca8c5e00399b1e40001affeb620054781170010b1fd4400404bed8801671419e00563243a4014eaeecc000ecd6413e006e825e00014bed1000047f9c121003),(2199023255552,12,39,0x1efbfff7dffbeffffffdfffffffffffffffffff,0x22ab0000028129396009aaa0000027cc2eff60a21066000295588bc00a0948fe64229ffc88a8a12c62c602a807313a0824868530284b097e0ea0bf1cd1a2798288800993e41288283fc0f214a3a974c9c27982d4d14993e71cfc277cc2bb94a29b4d7a428aac00000a189d9828280f7afd0092ec7926522c7007d20ad68dfa922aab2c5300928644b912a359917441c4be1248052e41c36b13849c04d44b12c44721497b7eb0055c8296c814bdfdf2ac500c3c92e15a7b57fb05089579e294877890a0502ef6d499487d470a30e05c9d88226501e3a20a1a1b7b97a963d94cd89c24a923e25896590609b6d1fb40284b751e90a7322c5edaa8df2bda8a7c902c82285e29ed40b3e904c52a5a2581f5091b84b17e25c8e7e5609f83a98002634c86c8d9c731bf1f856e7d20f314b16a457c4f30fe50b1680f5707c519e035ea137d818ad7ce7cf38aac28579d70f0a546759d9f66367a7ef14ebc003089c009da8e12a84a822f000127881dd7acf475131ad463f4092744107dc82539575de5c51d06aea956e693c3f4591f950e0954ca995284cd0a9847154b404bec44a31824d16662b86aecbb2573f650ad3d97db4e120d8831489ce01b3436911315031d088af78a7f0d1a402915a87c711a4cecbea058bebebc79372a5b8d28e4c3b0ed5072bbe193b13b49dd8ead18fbc04dd5562ca18849c595367d6ccc5b99c56a7977da136aef610f0dcc8d226e22e3a98bf09a5c50b802988021bd89d63b2f602cd89ca184a922bf9082b1ab8629491cf7f9c02948f4770c9c139f58a044280e6c7b22d378a5452990c1ffdb6fd67f3041ec7da442e4c6331b9853b8bd906431ed434082c544b7b1e7b32878e14fcf5024f06a06ebb28a0012454b25b64f164a290b473790a4e4d3268e313eaa532bb890c6df08cbaccb6d6107e7d5e07185abe49538c700158be11a77af4b11206b37083c7f9353be1c036643eaf1d5803),(1099511627776,11,38,0x1efbfff7dfffeffffffdfffffffffffffffffff,0x25b2400013ab04ec02526e00005147a30009ecb2960156c9a00026abda5b84eefe305787c0b16bfca120df01c0de5a6bceace74bd7d2944b9bed7a6ae83c0047d715348a384d13f14c11596d26aec2bfc47d79c228958cb65f14e10a85c296c900004ee569d00a78d0e8011696d8be277f645fc1385e00752c39cd96dd84e684d268c72459d5a8274e7a5800b0749efc5286a963c27bc86d24f3ce7618005083a3aa1a742012510ac2f2daa9145e00002842528f603469a1bfc508bec54095112d891435ce0b511cfca9dec206f7b598517310074b7ba7bc052868c2b427bc86cbeb3755f8f004cbf83ba4ba732330946c877d4f9f369edcc2a05d46cc5155ba1f3e64f21e31a9db961d0d0e211cf1ae0d480540012e036c1e91d0cf4016a87f655f24384d88a3b034f470f885331b1f4967c2e3c1e0a91d383a13c2720be59c221d0d829f958429b3660eebef23ac00016dc401761b7bb78379c99d98033efc73c056d8cb800b813e1f013df7d4f501ab73a645a8497fde48384d1cd33bb8da57391d786fb66c963795d3dc12b86f5647b236c1336c80b87e9fa5203418be90047ba5d108b185a2761795966002431c085d137554c21743feeda4c051b08866186edd0e513070ef49b01a6df4b15ecc71fe5687f475890b84ea15661e3c0f814546414376ee13cdb8f13b4bc1c5a455e249c3f3e27133b7b7591f11d7be65c2a7457a68683897527bc03bde07608451caaa409efec88ec5e1e29ac888e1f8c37cf8dc83c9b580e6df90ddd8db98091560db810f7a91d95cf1c560e618279b48dae42fccaae3a6092414d4cd30a318e4bdaf7150e7d985d0d6e1cc214e00d6d0bad89cf9af894ebfd80e4b80133894b1601daa58deb01cf1a7f8a01b9a8903e01cd17657101b403e94e01a9f5bc7601c4d9f77501bdc5c2c901e003c32a01ec1ad3eb419d6f9a00284520cc00318afd89f83),(1099511627776,11,38,0x1efbfff7dfffeffffffdfffffffffffffffffff,0x4bfd8000270b277004a0140000a3affc001245863802aff811f44c2c45ac09e7865aca6fda0c9f017e1335afa5fc5bb8050d9ab236b23d2e5e1376de402280ecadf05138291549c2bd9081376cb833a80ed49f04ca32c892a9d57ed614bfd80002734741005570608008dc76e6cd3c9bfbe321e24d0763231119d204ecd49d09a71c31ecaf873ab0fcf4a6957a391268f7d7ba494d34385755fd600ad2974ca150a8fbc6a938e51d0483900000a1223ab700c071c49fd258766802769c41835e7026470a98f43a713a4f04882987d3553d8bb54f0093477ea4924a6df6c26cb20a95511f04380ba55df8d34d43c0a011fbbc743f23c0d155051b0e88045f1e30396206f32204f7e7190486e407c46ba0c097415df4ebdc19095e38e1db43deb4ec94993c134f83dcaa93d02bd4c3ac1f08d650968f9afc6f20705f207194d970ca6207f107dd971484648e647d0667c005e2d119374ddd105bc00e10486dd00e118a10600f2c0e8e0144a11160a1bbf5f15b11c275057ae9bdcb2fe981c3b2702ef9c9ad0e40280d83880509e1baf3c6d628ef7ba7088789e8062beef400bb11387d937f3120028489a3c0034dba991b33756e4e8d2384ddb018038ef1f83b83727f2bfa0385543fb9db7431b8bc538c7433ccf38449a7cc031a9e76c05960b5d00a1e9d29c94dcf9a07150e41a0bc0e8e141f7b9dcdcb5ebd9c4d5430d6313b2f2e7bf1c82a779001ea043756278f6670403670d16589b92e5f145a38a6774045b75ddb7000399a128fb036f2e83a2035b4332c6c35f89703da39cd9a4a9eb843403fb4b955c8ae2635fb561c813d34fab7c53a2ff8c4c7c97b4c00985392c586f6a4036b62da91bc001384444ac01db303c3e01c769b22401ba82b4ec01c5afe8ea01b771b40c01a4d8487c01c4d7b79201babc205a01d7ded91401e74319b0818f60c40028613e780032a101a7b03)] i)
def unita3 (i:Fin 7):Raw:=variablePack 147 0x196426590595c26570594426510591826460591026440590826420590416180986016120984816100984016090982416050981415d70975c15d10974415c60971815c40971015c20970815c105248249205240249005224248905214248505144245105118244605110244405108244205104141009040140909024140509014124908924124508914118608618118408610118208608118104514214504410210404408210204404108208208108104104101b0806c10196406570194406460191006420190406180184806100182406050175c05d10171805c40170805c10150805410130804c101248049001224048501144044601110044201104041001024040500d08034100c0803010092402450070801c100618018400608018100514010400408010100208008100104001b00064001700054001300044000d000300007000180004000080001 (![(17179869184,9,31,0x7ffffffffffffffffffffffffffffffffffff,0xfed6bf268e3a4941283b99c495fe50b002ec3ec9637ed6bf128e3a48a2f7b5006c16f2043a6236012d6c2dafe8eff0d66e2002923d312848016240b513c600cf6f988a120058902d45260025b5434297705401b762f409fab3005330c8cf382507733892bfca34a48007593d7003610de801a1cd9847d62c6c426e07e313114928d8b1b860b51303f0c988a4898e0052e30085165d8026481f3e9c2c00bb0fb258f0988004c1840643828015ed897947a7965ce024751c4e6251b16370c16a2924017ee01a1381f8c4c452498e0052e30084fed6bf268e3a4945ef6a00d82de40874c46c025ad85b5fd1dfe1acdc000726cbc841d5f002805398147bdf800e31e7bc06e4ac3fc397705401c72ec9c0e5e6c0aaf109ff5c38f7e4001aa7bb000dd4dc254cee601a98c88f93537094bd309f454e7849aaaefe6fdc3730daa23125c261d4c6d288c4970996292c8a675c905583849a677300d40cf600b6a586006ed4244eb8bdf6801b7ddb000e886b20071993a0031df389562f0b849cef9c4a7d69afa2e97c2254c6447cbcf1ed4546b2839bad680ed43730dab1785c24ca20b228bdf6801b7ddb000e49e720074885e0031df389575a6be8a683ba0069e88800375370957a613e8a76bf89371f37edfb6abb1513fc14e0a792c6e06edf5006343a995c19c6268dadd921cec729448003a5d400172b38009d918c0072cd060038cdf8013b231800e717c0051373a0038a512001d959c0086a64004e5075003),(549755813888,11,36,0x7fffffffffffffffffffffffbffdffffbffff,0x1a204df33a03b69b792ff300ca67d0fa7d54a1eb450ea0489f0014a204df33703b69b78a53cbb143b34c45c004de9e4fe4936b16d96f6e40beab51f29fbf5a3bd800015e1fd143a8261c4004e5438fe49cdce00015e1fd143a8261c4004a02d881688c5400014c953e000747ffe35edcb5630002578b89d84bfcc03299f43e9f5549b960000717bb93b09be65e0003930c4fcd7ce522fd6ab9fb57066d517f0dbc915c23599211213402bf6ae0cd5a2fe1b78aa9f375e53b50ee002fd4ae000400e1ff0a943d68a1d40913e0029304f0000d9fd3df8534f3ee000584b176debac9cc001441a11cd29472380048ae11acc908909a012461bc07289bd000053f6ae0cdaa2fe1b79553e6ebca76a1dc005a204df33a03b69b794a797628766988b8009bd3c9fc926d62db2dedc817d56a5ee9f7eb59a1680026edb68000c4595be154be430000654e136dea6b1918003992a7c000f29132a4d35accb361735c986a89e8a639acc6ae1a00009fae7f6cd495a35400703cd8c009f5cfed996ba6d3002630bd8ca4e7a4c2920367a7200058204340092746000160810d002f10f4000523925c001d0176000292b46a800f045e50003a63689800fbf9500011d4f200029ba23ea54cc2b400014db936d9a3f64c64056dc9b6cc9d78d98015559b800281e6c6005a8803f908fc809d003ae614c0047ec98c809d744000177f2a00023a9e4000571a660389857e000039b726db34ebc6cc00b7a3f1dccb91fe00004fd73fb66b5d3698015f1e87ec267f80a48090af18001483344000637dfc680183f078002e54d2427cdaeecf006b52208000545be80001e3925c00073d02c000a5cae400038598e00053d02c000a45be800035f9840005d62a8000a8e497000338db48000d3c2bf0003),(68719476736,10,33,0x7ffffffffffffffffffffffffffffffffffff,0x1088f7364d684ca04fc6c09ecefb6b80546eaf005218b8805111ee6c4ad099405224b5e00e36511008d2b4f009965d483fc524db011798100155dfe0015eec34015b74d001304c0e01200b40015eec34015b74d001628898013209c0014b926e003a2af8be069a1b1004eada5804fc6c09ecefb6b8053928dc00c72a6b00bdf530008d3166c38d3c49301d3d524d960946901069f8cb918655c0167aa49b148251a40340fdf80278982002ded550021bab7c02a375780290c5c40290da4a00606cef004e9b290053776a8049a6f8805b07ae61cfd87d0041a7e32e4619570050feea80538f200054f5493658251a40481fbf004f1304005088f7364d684ca05224b5e00e36511008d2b4f009965d483fc524db012edec00143f6d00137ff7000322bd7c029759be006b472f805d01e880523e55800d492ba00b26fa575a7ed66901da4bbc00364e044c06facd110529804580ebc8c6809eb34440b24f36809b568bb01cbc4a7b0375bdb0026b50d002af06a0026b50d0029d0b20028572d18274b95e0294c022c06fafabc05a2f18200fa0795681f370d00126a660016041b5003530654027ee255027abbec027dc4aa029d35b0028f906602af231a02844e8c024a1d71406b079bb80dbc2bd009eaefb00921cb800b9b8680093533000a411f4801b25d270037ee255029d35b002c84464006b34fe604facd11059279b4055b4ce980c2d81d009c5e9c00a072c18080e072808ec695501cf44dc203a1a258406a0cd5b40d4ca71c0a9138ff01ca17138148c9a0017634d10133e42f20391934002e44178024bdbf382dc01888285b27802749b100219e76402),(549755813888,11,36,0x7ffffffffffffffffffffffffffdffffbef7f,0x102b0b77d9a69398013eb745f7e6d5af800545cc0292a3699000141585bbea5349cc005b831e6929b30580011ac5d9572652a53ccdfc5f540012e1bbabee8825400057b26a292a9f4300012e59b377257cd400057b26a292a9f4300014f81fc02a56cc2000583e84000a66cbe00032f09ec4049594a0009f5ba2fbf36ad7c002a8c480004dfe1d8001eb5c20002fc7b3410c72b05a001e3c93ff0ec131d6004dd25bb7298d30a400291e49ff86e4131d600338137cb74fa568000b4dab58011932c8002a2e6014951b4c8000b28a03c013483d80006eba3d880a8965cddd4cdc1f00079b8f34b49f472600137496edca634c29000a450df0494df310002c7927fe1d8263ac008e04df2dd3e95a000281585bbecd349cc00b7063cd253660b0002358bb2ae4ca54a799bf8bea800279092b7dd1d214000852270001146200002983690000f6a1cb2dd5422f4000783e84000a48c0a6a93ae7985db531fb6a801d2d55ad746dc4000001b42d43802a593bc0053fa14000942d4380154a31800285a1380e52c47f6001a6fc50002602f60004e15a4000980bd800176c22800292eb20005628b3000a964ef00167d0080029c3f48000f50120a003c38c24004743e4000acd3f835b367e414000d8e7efc014abf8a002473f7e0053fa14000a12eb20014fe8500024817d6770cf48e640038a79dc0052afe2800a1775400161c6120023a1f200052d32be891ad432a0006c73f7e00a7f4280015ca07e39764645c0009a16a1c0154a318002b3a63273cdc792600122418800265fcb000471e4d0001cc05ba00074d0a57189ae13f710074bac8000b2eb2000144bac8002e28b3000512eb2000b8a2cc0013b4538002c62a800054bac80008d14e000109ffa0002),(549755813888,11,36,0x7fffffffffffffffffffffffffffffffff259,0x1b7e5e87d32be88c029f6d7194cfcff42e4a9a7963053c00cac025bf2f43e495f44600a14378b0555016ac02456e3d824df74233c3cf215d88e7041849ef9fd7fd9815ecc07e2ab9a2ea804b5da3bec94761ac015ecc07e2ab9a2ea804fd327a229f9874d01481b0de9f738a113df98c670dd125a4f140053edae3299f9fe85c92eae16312351574004bd9980889f4755a0f1a557f6027b3ad6877acf28c60137aeed49263253f400a59d6b43bbe7946300460e8cc76a38b4560141fb041626f7ca3ba4e9a7963053c00cac0282e597584ae167ee91c2a24a1a2aa2e7da35cb97f500ad78012394a7b230026f5dda924c64a7e801498df485283d855005b3ad6877acf28c601183a331da8e2d15804dbf2f43e995f446014286f160aaa02d58048adc7b049bee8467879e42bb11ce680b8bdf3dc81b302237eca2c468ad7ba4bf41c93d149d2045e372d81f6a01f97b36a2aab66bab94dcd1ba6bb704997802b386d90d4bab8c0001ca5e535c06fa4c7baaa5bf5ff0154bca6b80770e7ff80a4f9a856936ca975656ddde939c13481402028c27df804d2050080a442d8c8140296461a7b8672004fa4c7baa9ee19c8015e94e97c87d5f10fbf5b8318a0026a31400056e5f3d65193a160002707eb5c0520cad200983f5ae014b7ebfe029081234552dfaff80a84091a2928e6ca64e68c52d6101bdd52b802906569004e7b041009c18c50013518a00029a2e5361cd902660003707eb5c052dfaff80a8abe8e94f575408000e52f29ae03b873ffc05480134d0b9c591ab2b6eef49ce09ff178d15505443c52479e2b080cf51adf1550502bed9ed526b300ac621c0003a1768000542ed0000a73cc200039cf308000d8c33e0003),(549755813888,11,35,0x7fffffffffffffffffffffffffffffffffdbf,0xea8c4e619af91e00145296924e72b533be586a14e7aa0c26800135462730a57c8f00055bd7167aa0df880012371b68325a4127dd3facfae2127c84776bd01730000af1479cf551054000259c375864c4b80000af1479cf55105400028391272950f9d0000adc7a0001554f472e4caa12a2013712160028a52d249ce56a677c9944b00013dba460028f30000055cf8db6d8a6aebe6e7b28d879fb07ec00012e58b1284c2d5a00015651b0f3ee83f6000069f21a9869da0e000157c8b2002213313be586a14e7aa0c2680014dd5cf00256bcc9df1be73f4402b9a2cfd75ec51a000af54470794be9800025cb16250985ab40002749e207a53a5f0000b651b0f3f60fd800024f90d4c34ed0700009d5189cc335f23c002adeb8b3d506fc400091b8db4192d2093ee9fd67d71094899c1b5e83bf000047e6a90008f9834ef9767820002a20d3095df6fdb8002b60d000056b32a8c43cff8f55b5cf5d6040b3534be1120266e000f9d4ab0012bdcd131a8326100056752ac003832610005c74a0d4c99e5b96751c73e00024d9f00005865800009367c000151c610000e3043a7552c03a700257b9a2634b00e9c00ad62440007cf99a12db5eb828004cfcd0000bc855676e6c35fc000a21960001379a8000290cb0000564c20000a0e5f098d419308002872f84c643ac764dd31feca6001b79a800026f350000479a8000097ae0a00133f340002adda713d19b822000288658000564c20000aef7be0236af781c003e752ac005064c2000afd6b68766981626ceb38e7c0005072f84c697cdece892563df000e8d7508ad70f234c522f18e7d055eed2c0035711300054438b0008472f400150a96a000d041b00016f7696002c74fb4005086580009de6a000113d110002),(1099511627776,11,36,0x7fffffffffffffffffffffffffffffffffdbf,0x1a15b48012ce1fbd5aab3f5f804c1f68800a40af13003b9efe6004a15b48008ce1fbd5973980100272a36600482945f009764635403b812a44051caf8f0090a9900017b54a30027d6a2a00468d51e009af5100017b54a30027d6a2a004f6fa5600a20f8000148b5de00073ebca7001b4887fc02487cb0005567ebf00983ed100149b10d0007c3c760008a54500011456784025738c0800e5e5e07003959f49756d741ea30035856a8080ebcbc0e003ab3e92eacc768e78014454ab002c5ec54004cc9d1c001c815e2600773dfcc00a56790801318da60006d21b1f00b9cafa2014816bba007dc218f00b25ff30012e83d46006b0ad50101b954158029c29400052f2f03801cacfa4bab63b473c00a22a55801342b6900259c3f7ab5ce6004009ca8d980120a517c025d918d500ee04a9101598e0dc028a3180004dc7430001b72b3b00073bac4c001cefeabe007235d8e801c8b5de00072fde34201cdb8753807317fde055e47aac0024d056b000de930b1ff35c145a00743b4ce009d26163fd4a14267007a6a66800a78be9cd0344bac0005ee990200862d980017ba6408029ebe50000e9d9458012f9d1c0026b828b400c7e18e0015ed13a000730d3d4801a8c27c00232a000005c5211a801c85ed5000782275cff9bee5afd039044eb9fee206dfc015d4dbc002a1da67004eb9de00096330f2003244e57200ee9f9b80137dcb5fa06cfc3400094613e00119500000299dcf2400cc47d00016089d73fe881b7f0056e0b340018214d60027a4c2c7fd285099c01d4d1d360072bb66f6818283600027ae7780059114d0009227c148036db77d000fc02ea801352cf0be0edc9c3f001d3b1038007213f3f001d2fba48006c4f042001c9693600067270fc00b58f2c8016031f00026fe708000db3a268003)] i)
def unitcl (i:Fin 6):Raw:=variablePack 203 0x1e6c279b05e64279905e5c279705e54279505e4c279305e44279105e34278d05e30278c05e1c278705e18278605e10278405e08278205e0416590996416570995c16510994416460991816440991016420990816410586026180584826120584026100582426090581426050580c26030575c25d70574425d10571825c60571025c40570825c20570414920924814900924014890922414850921414830920c14510914414460911814440911014420910814410504024100502424090501424050500c24030492422490491422450490c22430461821860461021840460821820460411450851411430850c11040841011020840811010430c20c304208208204204104104079b01e64079701e54079301e44078d01e30078701e18078401e08078101b0806c10196406570194406460191006420190406180184806100182406050180c05d70174405c60171005c20170405420150404c20130404920124004890121404830114404460111004420110404100102404050100c034200d04030200c0402490091402430070801c10061801840060801810051401430041001020040400c300208008100104001b00064001700054001300044000d000300007000180004000080001 (![(415051741658464911360,20,64,0x7ffffffffffffffffffffffffffffffffffffffffffffffffff,0x3ea487977d95f78ad050fbbf2ef0af29114578f6b86683a11dddfe149fdc7c90430383f37fe7c2e0956b9c0c6b7b49d84f4dbbb25db027d54d00fe29fb9c8e5360a27821d4e28848818786b98e52d5cb611bfa4acefe23d2fb14a60543a9d84f4dbbb25db027d54d00fe29fb9c9ca580b703921ad1bb82ea5584639d709bc498a04a686d18b73e5f1aab758a39ef5ee3114c04d17ba90bd5cb5ad41641ae2009f7ef1cc4acc7b3d263f9c1d84aea411ed9223ffd2829086ac5a71da7e55dd165e84a5e62d693777bdeb4b043bbc2deb11fc98b0b060e925d6b44482432ca422c1e58a13c40ad89366a5fbd5cf69e66736407a703ba6ef7bd6960877784dd623f9316160c1a88b0bf84111721c2f8c1d955572eefa20dbe154f7ba955c9df4574d73bcd3c2984fccdc3f0f4109780d6e5554a4e3a3bb13dbc0e0c310add67b88c00ab3f2d2bfa59006c2ff49948ee8ff3279efa4895d39f5955ac2add67b88c00ab3f2d2bfa59006c2ff48590376f4427e7628f71b4564d989dcb06a328ba669e23a7f066fae1e582181c1f9bff3e2b04ab5ce0635bda9908f5490b742dd2506247bbc275dd8a4975ad112090cb2908b0796284f102b5996ff52c89d8627959cbfbfa146e6a411ed9223ffd2828a1b16c536b01080c55e8de821c0d3525ee51f4ffa7ff242dba34a7849cb168bfab0541ce905f4f56e75655001a1fdf8833dca3e9ff4ffe484d74694f093962d17b8ef6fc9a3c42a50a70114855c874f3a90313f6fdac71a86dfba4ff761165221b064274102a21f314acb16d8d87d89366a5fbd5cf69e66736407a703ba7d6a82c6d39e32ea4e1cde75fcb2af53b79605fd554a854a0e50c10f8a13f026ea00274b07d2e56dbd81203150fc3227739f91b795339f5aeac15073a417d3d5b9d595400687f7e20e39a593a6b7ea173364aa86bf33e52ce9b51e5515bcbb41f381309dbc4e57b947d3fe9ffc90b6e8d29e1272c5a2fe3bdbf268f10a9429c045215721d3cea40c4fdbf6b1c6a1b7ee93fdd845ddef7ad2c10eef0b7ac47f262c2c183a22c2fe10445c870be30765555cbbbe8836f8553deea557277d15d35cef34f0a613f3370fc3d04267a0dbbad42364dcdc76beb0005c8350f9c0f2e7a2273f7bce571a5bf922ab7ffb1006530b9565deea2adae992d65027dba5389ab90d265289656a928cc6d44426baa2709aeed0636dd66a7bd7a21bc62777e47ddadac28a68d82181c1f9bff3e2bbdf2a614865bc684a217fbcb7f56ca8c2076544387d2b3e93fb3f13d8447a536577ae14b117f9d2d787d06af275d9d938e38b1342b7fd9d0d36f74fcbed229fa7a67ca536d47d4598e38e2c4d0adff67436a43ab8ffc8a6535e3d76a344e29fde33e6239eac0fcded3a6629180059a629a62f82c8c11f02ee4e6b2a6863d4b3d2af77012ab3703ff60ecce9a337f6a83c7a65d52db85c12b4abe377efb3957fe3f2b6f4fcc28739262492ea96dc2e095a55b924eab909f958ffee39cf35acc5ba4573893b7ca5c0baddf6d66094197da9147bf64852ba077851c90e2318ae62a605902364852ba077851c90e67852a255ea4010b10fe01627092dd69bc3e835793aececb9839ad87c0c52f00e377efb3957fe3f2b945585d157f51516d87cec49e23c0e91329857bd986af1d8a625afd92d70f2603911f1e113b966754d78cb28e7d42a2a83574163372bc8110ed40d01b127aa6368fd7c49f0429d45f1cc81a03624f54c6d1b926320c549d799aadd696659dd573cb936053f541940ad9fbdbd3f30a1ce498924ec32f68ed12f142ea72f689d3f819587b2c8d6bc28379040d40d7edd8d21673a7d7c49f0429d45f1ce216908b95159c933731a8ac6d87d756a625afd92d70f2603911f1e113b966754d976fb07f51c0220b5c4672f31eb71c00d40d01b127aa6368f926320c549d799aadd696659dd573cb93779fed7c81767f4ecd946f33fe004e0a65d52db85c12b4abe493aae427e563ffb937db80ba49ca564e476b874ef5d50225cd06bd5505c3b72eae6aa90d1ef3559b544467dfb51acbf2e60c4c4f35309be97aebfd9332ce0accadbf0e2c9993a9e34372fedff4e80bb9c2c0c8e0f603a1fafe106fae7e5f81299a72175e740506f5335b1bff292ce9530ee741f4dcfb83f447395a126f3bd692708d25d134d8cac7cfdf99d4679acee94110e56849bcef5a49c236e731cfb28c3128be393499a357078df37257a020620d1559d3056be0004eb8aa1e0be543628989cd95ad5ba834d7d8d7),(415051741658464911360,20,64,0x7ffffffffffffffffffffffffffffffffffffffffffffffffff,0x2d65554b2f993afac6bdad8bc69a4ca8d479213690bd51a5829d47ebb8fd7c85dadd648b666ff289db6fd594a12274e354d2a7939c4b2a6e89eca84c562859d6707d90d35feba78229a486dea7fe5bb925c026c83ae7ea4806f23cb84fb3a354d2a7939c4b2a6e89eca84c562859ddbea8ab07d9c2e89f3341b72763d8bd7a8605d4a12913035c5a03d90103f407e33dc3cc41af7ea679910298541640156eb9179a25a8f3aa6104c581360e76e7904753ec1f98103290e6535701bc4806dd727edac87fe609f67f63a82a9e6a16bd290d81f8adc2a68a0a2a9514379c8ab733819c41d729aaabfd610cf5e69a88696b20b6347a2a4fec750553cd42ca3a521b03f15b854ba5a17c2274510ce9c1e38cc2986156a35af507508bc78c8ae79cafdc44032d28f3fa7442dd8c10900e45fa9b03986e5bc66b401ab246b9cde49d81ef0ab5134150b64cde723d0b489c82f11919372de641259818abf69cde49d81ef0ab5134150b64cde723d0b0cb4ed213d9fe9a44a8f448c5b29aaa50777f151f320ea7e6f3ad9a052ed6eb245b337facedb7eaca50913aa4b9d85cdd70fd4a78a9ede0ddf0bc0a2828aa5450de722adcce0671075ca6adfc9688ba7f1a2a3b83d70ad2ceaaa904753ec1f9810328c5be852b22e1b96ddbde394a1322afb359c78fca87026018d7ce1b1830b16ff9bb643b2b1c1d48308ee26ac0d43133a07b338f1f950e04c030cf9c36306162dff338a8a89acd4be575cd1e0fdba84653912a50c70b966d1c0c9fdfbcf498963e1c57dba88216b14e9187e52b739eaabfd610cf5e69a88696b20b6347a2a4e8ecab18f26992a31e044fa99ea8a13bebfcda8ffa77829a7f089c2f10faca0a88f6992bd7e729a79e4750757cf16369f489da64bc2014ed90ecac707520c23b89ab0350c4ce81ee26d4b67d591827b3604b37518f4029c9d1b6315f7c5af8f3807e4dd6be5671e3f2a1c0980635f386c60c2c5bfe6e2a2a26b352f95d734783f6ea1194e44a9431c2e59b470327f7ef3d26259fd8ea0aa79a85af4a43607e2b70a9a9685f089d14433a7078e330a61855a8d6bd41d422f1e322b9e72bf71100cb4a3cfe9d10b76304259912a975b4afa57d94c5d9a0d2fdc747b13bcb673fd006aaec178338cb30e03fb52a33fb67e85192a3dbac0f4ad6cd91bb4b5a313eb6fdba907907dac1bd05ba76954b9f20fcbe12dbc9779472c6c79df6c382324d24bd549d2ed6eb245b337fafad6cd88b0e4ddc9d670e5ea28ba330b886e5e24aa319fc1e48f4c5e2dab81e3b070bfedfc2efde494b057c8d7f73df8ba56caef2c88cdc8bd5d41859425065ba3556867297c3b404a95b2bbcb2233722f132e31107f0494a8d8db8f6dda10f46b6222e74ef290ba7d509392fc59e43b8353b641300758aa82ecbfdef11251c5d9f89dadb3e77476c22e2742674c122ef69b6742f2b6af265625ff960e87f640f6e273bc0007bb20003ad3a1795b57932b12b961f1af9a2eeba70e078d166357fdd0a91d9a9baa70778292faf809d984b158f6a617e4c46314d64e277b3cfb7f6ad8836a617e4c46314d64f0e92ba273a077e9b43fe00969d1a2126da582be46bfb9efc79b3465830f92daccff960e87f640f6e29715f8917db5c694d5e91b0d3fdca99dbece87c26b8d827ea92df4f768e7027fba811d6ffbb65b0c3d268c05d8bfa3c2bf3c609cc2eeef4b63d41a4bdeebf8249a3dfa5dc55dfb25826c83497bdd7f0493436d283ec01083b3bcfefd4e6dc545e7fa6173c67ec70a2650dcef0001eec8000eb552decac3cbedaa6ebbd455a6ee884337baa9fc5c3b0a3a89cd5ae1717826814fbdfa5dc55dfb25826e4dfc18412d15d9ebab795974393cc114e92df4f768e7027fba811d6ffbb65b0c3d33f15b23ef3cfdb740cc779bab58f02dd41a4bdeebf8249a36d283ec01083b3bcfefd4e6dc545e7fa8905a69492605958e2b9fec21ff196c876742f2b6af265625e587c6be68bbae9c389ace04b73a0e98fe8498622df02546240d8a0ca7b4bed5ffdc912a5f74fe85b35afd18e424db0a7be8985d9326153216fb007069d73c04c77cb5f698d45e8584076fe9f8388d14dff5e286a60444e556727297cf2fdaf659fee878a06affabac98b56ce5e4c7eb55adceb126fb3fe29d55fb96d9c33aff45c3bdcadd338f83700ba03c372496e9c1e1d0ce5b670cebfd170ef73db1ffb6c46e360ed1d74ae4d887575e5a114df4ace6e769eef8c257261346bc3ad3ea0dca023081ed37275fe9c3ab47e7),(415051741658464911360,20,65,0x7ffffffffffffffffffffffffffffffffffffffffffffffffff,0x14045260f4ba155d711a12ae94755bb4880d28610944e512bd41b37f802b2243bf65904350be154301931b38dbb37e3a0b08e37ba52581947dfd40080bf8b6793c22ee643a2ddcf08aaee02209f4767e1719e65b77cdc601b9ffc914cc99c5a541611c6f74a4b0328fbfa801017f16d3d7e3e7c83f0d5743f8f426c583681476e10b2558937cf43edc3d4cc0528dede3e22a8e3b09603f8d5c80dd3b1922589e238c674d6752a51a89ec5cdb9ccb232fc196ac10a1f288695510d4ffc79def2dd4de0be7653893125d1bc36669c94e64fadfb83aa0d90f8d8d43b707b5a0eb64a5529e3d5573ec7f945b492851de74f74668555a3f4ce3b9386ccd3929cc9f550fb83aa0d90f8d8ce02a5911a8b88b927700a26b386d1d706ed59ce5a65c61a95ca6a740e1e817d509e721c9241f0b11e773033fed7ad3cc2c163cd89ab58f3bf570661025fac83592f2b9eaeb353aa117987412f9be731ec86191a76428de4efd5c1984097eb20d64bcae7abacd4eae081e551725bf828b31f1d180590aa27692dc0b84b13569f65d080c894efd96410d42f85b80c98d9c6dd9bf2a9eec43dbc06cec9f33fafe0e98a832876e0f6b41d6c94aa53c7aaae7d8ff2b341dd108923c189064d538884c14022d582143e510d2aa1b9a2999f25a4d45bd500e1582a23c8b36cd304271557aee76ddf627baec870933e722ceb442fd60cddcf77861816317ab3359a6084e2aaf5dce6bbec4f75d90e1266e16d061291d1e05a997d9467b1214bb84eef6834889e5ea53fe4d9e2672d3aa344682ba6837c9c4268e1ace04516d24a14779d3dd19a15568fd338ee4b251f63ade5e2094482cee4cb4ae5193b94ea000cc1e29c97a3921047e897fa794f86a6632b55ba6e88e1ed6f561f0d6dcef8b5f4ac4a6c73ce459d6885fac19bb9eef0c302c62f5667dca5dc2d7d2a13526e251148001eec4f6b4697c5eb52e6ce098559fea96cd304271557aee76ddf627baec870933e16d061291d1e05a997d9467b1214bb84eef6834889e5ea53fe4d9e2672f0d99a7253993eb7ee0ea83643e36350152c88d45c45c93b8051359c368eb8376ace72d32e30d4ae5353a070f40bea84f390e4920f8589af9e07e5275d514bb944e80a0808daf139ba99921bb3dcef4734d6ab13fa34dfe0d9f02b8cd5e79ee28929e84b3ebedf91763c1212b148ec111baa9ae6ea2ee624f187016b4790425cdd850cd225ba41d0bba5993f6604677a534efd96410d42f85a111d6fbcaf4bd9cdbd04d92c699b94c3b862814e04ffaa17070f9fb886256d5a40cb524249a83342d266df84ec3ba6169772b09bf65626762ecdaced41750cd277bdbda617e72ecdd3f0f9584dfb2b133b17664c3b447357304fd05b6d38419fe4fa53f2eb7a709c474f6d990260b4596f337fb3c65ed80a130bb7b9cbf16bf68a6b9f2f0f73ac171bab2af2fce38a63d5b963aa73b1673661a10598fbced2e5d71a85393c33b7ac0e6e1b72b6762ce6cc3420b31718d805f91dfe5bf8c1c60ade224ed792c952bd0e0c38976990c1e9008d5f42bdbad179f9ac7dd2e5b86202ff8be48dda26eb45e7e6b1f74b96e98207bc299c1ec3dae165a22add177e23736fc2761dd30b4bf1a9ece42429db384f79da5cbae350a728bb36699b9a6b6246d443f94be9fb21b4e14f53bd1716c7f4dc978312159fb5b09f94f2facac0005ec9ec50b32e5555abe97d66ba7e166cd2e253b41e7c15c8451eb97b079b303d807bb016a0f3e0ae4228f5cadcd5f812edaffb981c30fc378a379bd613709a975480684baaef0cedeb039b86dcadabf0fbd403e73721cc42ec0e60c7892f39fa6e5797d8a6e136b07b21e378b1c264ec1e6cc0f601eec05c52e318297d77baab99c06373b7029e4e725e0c48567ed6c27e53cbeb2b00017b27b1c3570573edf25175cc040b0847c0e4fed079f05721147ae5dcd5f812edaffb981c30fc378a379bd61386b45199d00302b8f0a196348f36b5abddcec59cd986841663c636017e477f96fe3bee33f7447a34aa9b2af9faf8850f8a5e045efac6c1f1b4f856c245ed309cf54db84c3b5b88ca1ed9c9d92c0267f6c25239867970c818ef3b86a07395ede948008edd9ffa44833fb6f1be9396f977fc60854f4e57248c8a9bf60e47d672d228a08d41b57a342f5c60127f39873424febd9e891716e8de15a22d904cd4979f5ab7c3596e5d2e5d79afa14515578b746f0ad116c8266b45cb35be38825b2c385e80ec7a38ed26a34384ec457d5997466beefe525e1609e6481ec4f1167a5a5b1cc8ec73315075af),(415051741658464911360,21,65,0x7ffffffffffffffffffffffffffffffffffffffffffffffffff,0x104310b3269692282927c57c1c14bda7d3dc0c646b54673269ee57b32033595e14e804fab8f7d9c20a9c092ee2435e63e942d9f858a59184089ddc65a2dbf3b85acc1a38dc92cc4758298026c7bf14e41114ddff66e38588baf9fc34a1e76529dadd0b67e162964610227771968b6fcee16b418fec02d67527a0a821650cfb69e72d46c93260660850b823c8a2ae30b0f61875314113107b2fb3eb1bc63e6b56caa2fd017d4f95184070666a57c6ae45a6d1133a8dff1bbbe83592a8aa627adfb31eedcb278477161a33d527f4df3617c3ed205488115c63e69c55da056b4f7284bf40150b36260385ddfa727fe052b4c94d24693d009ad75d56b2a29fa6f9b0be1f690254408ae31f34e2aea7fa239c4721b0b412deec50616947ae8a007b0ec8e8669d951071d496a079bd1a7cf217db7e23aa453bfb1a20dde622339f0faf1aeb088283cbba3385440558e327d7ba29948f93f194a3b04902d50d84ea2f666ca2ac36f244bba3385440558e327d7ba29948f93f194642ae69f197e60e9c9e412269575a7b4fac5cccec31b2ae27fd9b02fad97a013eae3df6708347024bb890d798faa19b1e0fd3f561cb5017b7b14cf58a8ba815ad3dca12fd00542cd8980e1777e9ca1936d23456ef7f24f13f68e3cd857f4a751bfe3777d06b254ec8c560f78f377c999e5c0bff5f361f466fe0196ef998d0a3b0ffeadc69711c579a07419ca978010bfef08dde363685a4b37f00cb77ccc684d761ffd5b8d2e2389cb4434c1792e87d09d5f612b527923a84fd2439ab394f83f27fb69eb31e17d37b4f3f4d95df74934a80d71e452aa9ff814ad3253491a4f4026b5d755aca8a7be51ef75a35d5c553afe5898451f912a1e74da52cd488bb4f6abd07ee6be7c8a5e61e0ea370d6fbd2878d0c8d6399f9593831c6a0d9b44d25e681d0672a5e0042ffbc23778d8da16946253bc590eda5229daab08ef03ba7524db0f57db9cfba252807bb52f501337f00cb77ccc6851d87ff56e34b88e2a5a21a60bc9743e84eafb095a93c91d427e921cd59ca7c1f93fdb4f598f0bfa6f9b0be1f6902a4408ae31f34e2aecff447388e43616825bdd8a0c2d28f5d1400f61d91d0cd3b2a20e3a92d40f37a34f9e42fb6fc47548a2f036fb5d8d0b603262c1edc3a8bcee5bc93f1c8e39a6fe65d56541b37b5b440a7dfb5d64e19b49d352fc534250d76bc5a19098ae048894ba4eb73d74967ae19b260811fb172a469b92b2f29dba91a481a94736d4ed5f321a9cf4027d5c7bece106927c20fa5a093fa5327396fcb00c1510a77ad21e712726b95376054f721bd5eaa75cf26e05194fded0b6150a46d632d20b712eb23ef16ed23c546ade65156a85a66737ef14bdfa14f96e25d647de2dda479d705282acffba57cdd860b9d78969326a10445d91cb92f2f6293e403b05dfd2da1b7705ced87ff8e17c2a557656e1857ca893844845a20520511064f6ff8b2b74a4e7e279e2e2f09d9450fe5a4a05f1c9097911d2288938cd4439f89e78b8bc2762b540c7bac9dd86a1351394c11328e36aa28f5135b79a8c7b41caadf0794cea70e562fb09db46826254cf042c83d13ad96958bec276d1a098954f49424893c34c78d69f83ea80032c3a1a5b0a85236b19690ace3f6b4ad800a985143f9692817c7242ae676c3eab1d8461132d83cbb057c6dea5c3d93322a8545e5979de52c08e41702d5f22cdeb63c78f704c53bcaab5a722895eb2304e80e735d190c88178accdd20bac35d4698f93650dda86440bc5666e905b483549737a6fc4114e04b95a004725c490723871b668d5a14bc88e914449c66a22ca435796612bdb9708f0cd07eb7edb1a82bac2ce8c2ce8e3ab92c3bcc78533627b0d751a63e4d9437757f2790ba3fd9472ea54f947b74ca9e965e7794b023905c0b57c8b37ad8f1e3dc1745fa5d16d2eb225c4ba204108cc4136432205e2b337482e483549737a6fc4114e04b95a004725c4a726881bf2d9431c5222322591914f4764e7e279e2e2f09d95aa063dd64eec350a0e85c7b113321014f592839efa9a1ee65d2a43b719eb6de878a5135c4daac669cce565ed42ea79c435a4ffb5ca4e7d111ee1bd92b4c63419b727071da14e3ea165b575ed347f1764c1d4628c992fc141f159b7655f5c7019c4759717b5b052934d1a2d673108c4f5d47572447d1893c00390ab3b492b3524d970ca2687567850e6db7e9d593cb9a9d92409d67692566a49b2e196081154a9afb8ac3b7a017243676f8ff89b985519f7937455499431ccfdb710fafa4f57adc94e697041260214bbb160a72),(415051741658464911360,20,65,0x7ffffffffffffffffffffffffffffffffffffffffffffffffff,0x47fbea91d38800950b5a6dd3cb627c1ed92abad86fd6e0a25ca86c470d8022a87fbe6ac64b2778a878d0d342d639c367664f8cfb612f31d157a0dac2730fbc4ef2a9993c7bc36cee1b6cff97bb8d8b5dc3d8d7df662369a0385d68a96c6412c9acc9f19f6c25e63a2af41b584e61f78a40fa21694a6df728801fa2bf46a20e06daf2ecb004ecba08dbf4cee4142bc9f2dc4ef4482bc1c8dab39268a9615a121ea870c313c431040e313d384f8145f3ecebf2457c2eff45cb92a22b9abb22b4b40adbab186d5d33a9cbf77c429d043df7f63a11dfb7e317eed785c5eb6a06723c05955bf31ddedd109313d35f29791a3f474c6299168a8ca7753c429d043df7f63511dfb7e317eed784df17ce7085db9fa276eafcb73ae9b2fb70de586056c0e30562fbb4aaffc2b9c4a9678fd2b4e231d20bcdd18e7ef89f4c2ac2e40355a4a53b9ffcaecc17801937813ee8afac3034a15f01e51b32684e1f173f02c75d1d024ee7ff2bb305e0064de04fba2beb0c0d2e181a7d53cf8310813fe76a92e12462691bc9e8bf1d30ca0020427b014ff7cd58c964ef1be3434d0b58e70dab9a9a427b17eb76a3a7e6cb3d779e3a8bd6d40ce4780b2ab7e63bbdba21262b2b6e124fb779f492191b1b6386a81a2457c2eff45cb92a1e18d2ba31402ee9bc896ea989a393f9b6cdbcc97072d9cacedd3be53e61f33f3ae73e33ac7ea54ff05d02f284e98dbb516359b7992e0e5b39596ba77ca7cc3e67e74e1674937c91a2ebb59627547bb8a518c4eacb8190c10e4c540969883d62d3c6b4d78786f334280cff99d9f5f9fb7a6be52f2347e8e98c5322d15194eea5f59c37b03c0994a2862aa74f3152645df7e366cfd214034b007273d3bbcaad3b54d379cd0793e9b7433d21067e76acdee6f0e623cb27e70fe73e33ac7ea54ff05d02f284e98dbb5163dde5a287c172f8e89410c4bbb2a75d27b529272a783765d6f9313904ecb66de64b8396ce5676e9df29f30f99f9d70b3a49be48d175dacb13aa3ddc528c627565c0c86087262a04b4c41eb17c429d043df7f63a11dfb7e317eed785be2f9ce10bb73f44edd5f96e75d365f6e1bcb0c0ad81c60ac5f76955ff85738952cf1fa569c463a6bc3f186cec6e285ee6d689f1bb9023d0e734e6511ee082405cd4dd77e40db08d5371b906137df515ea263be28b1e0900cdd992cc668ae53aa456d159c2114a19d3bfa13579bf8383a37570e28e1f615bb4ee8db84b1d18db37dd3fdf35632593bc684d67b615982f2976f1a855c147a7e9a6e20a0f018451724c5c338080f58e3374ab2882162514d605e9936ee246ddff1d2dcc19c6b810b7555936a1b8c443fb51ded6f10b1bfc33d3c324e60ce35c085baaac99ca19c1d3cc95004f6b506cf81636f96e866989885a3cf5f9b23eaf890bef0465b668476de638b781b73df7556c3770ab28e23b29de3badb021dd26ba460586be094e71a89b355e71137f21fd44558c7e57a76fb2eef34c984ee6ce351366abce226ee38000b0abf05b37dbcbd287cac6c2501bd30e0adafe3641c98cbfd52f1201c07fbaab21c99b8f81ffb86890bac492883f66eaac87266e3e07feea25614605f8f4b89accf3eb6dddde4acb726ddc48dbbfe3a5f1907cef1400a7634f21fd44558c7e57a8b88abb1872721636d2c3718dc7d124a4e19a02612bdfcb5b5c98324288d611182b95d9fb59950216446c4810c08f5ff3b72d5a8a7a9d255f30a5b43bdc115cef68e8fb0ffbcb3f40329ce6a1dee08ae77b4746dc51dd58003ee3a39c3afbc919184c6d4b7052ccaeaf9ffe7e6edf65dde699309dcdad00663c32536d19cc1416c0249bc6253a160dc26a8b0c339ead1b1cf9f57a601eec3fef2cfd00ca739c5c014f1d16102da39b41ad86cc657cc07260c90a23584460ae5767ed6654085911b1602256cc1c0ee135c4fd5912f090a386d0ef704573bda3a3dc51dd58003ee3a39c3afbc919184c6d4b87536945013203c07f3c65ad0c4eb93539c6a26cd579c44df8e0002c2afc16cdf712f17ee1dd5c7552658f96269b3f7b4b9647b7dbaf51da0f195abbd764b04e59b73d48dd03f432b1f95098a52ac196baf73079147e5d88c5e7d33f05a7bc7e22523bab72fb9a794ca5a7edb1a91d8b083989ef79efda2fa5a58dc9d746beca0bbb89b6bf7d113fdf42739732f7124338e90fcae2c5632dbc452db29a84a10cc10815df3ba82db4f8c120aa2e7162b196de2296d94d5c10c6db4b24a9f1bdbd8006b9546630b69a8b75f9cd05e9a74ae38b53d38eb4bae6c911db92200e2d5b0ac8f486f4c91263),(415051741658464911360,20,65,0x7ffffffffffffffffffffffffffffffffffffffffffffffffff,0x48b94f0ec845e1f50d5bd7902177b2dcdaf11c95bd41b552570957f90627e0e87e86831be044aca87f1a5869b3fad417685b4fc5626b73b0c416c9142677424ede1a00e016e80efe1e72d4a52a05c231c442e311887afefd790fa2b9d7095a4fad0b69f8ac4d6e761882d92284cee84a11e89f367ef7d0687e7fbb69894171e6dad08089d476ddd3dc1d3b38638bad801c503a13fc243a67c392ccbe1713d7d41171382f9d515479633d324b1d7f8b953471fa54db5bbbdf42a22b369f563ed958fba6758cb1659761ef7f146849e2e871da12d23f4ff3f59f7dc6a349c23e6bdf955b824b217f9bb7d3b8ec6e7a602de44e3da94bc83d7f013f146849e2e871d512d23f4ff3f59f7cde3c1c4391713dfa76c23e93a663e85271a8f4bb1c2ba205634e458c8decd7a487290ee0268e6252246c1f0f7ec4694beb36de77b52e7d3b8a092d0cac9179b84a9e3f7fbbf35ca172404ee78c05ef5f1e47143b94e2e84ee2824b432b245e6e12a78fdfeefcd72dc892ebb30d6b969ef472d82b3439bb1b594b3ec59f20dd502218880b8a7e86831be044acdfe34b0d367f5a836047bd15765df6452b491cf7c29dea146a349c23e6bdf955b824b217f9bb7d59a3ea2905af6e34955536834f13de50fd2a6dadddefa150f25809ddf3156c8de2e6d1535817e69db66aa74b26672a2cb6e7b90ed7a70447173a1f232fa953985ee82c7e8c99e04b941acd54e964cce545935cf721daf4e088e270b6f548366c2f696cc2abc76614d03027776dc1ad8be058a02be8847316a5bef3bd98f050a153efc6e3683731dbb8ec6e7a602de44e3da94bc83d7f012ed084ed890539451454573e43b4c3ecf0230fb9d31885e2553cf8aa64633389d817e4b39b406ca9ba165656591c78feb73668b468760948273a1f232fa953985ee82c7e8c99e04b941edea34b1f3cb57c42f1a7317178b1413d98024176a69ae5b8103982f085b3553a5933395165b73dc876bd382238b85b7aa41b3617b4b66155e3b30a681813bbb6e0d6c5f02c5015f442398bf8a3424f17438ed09691fa7f9facfbede3c1c4391713dfa76c23e93a663e85271a8f4bb1c2ba205634e458c8decd7a487290ee0268e62535e64c80b1e46d12b73aef7d52fb211e6739c6d01a0f1dd3dee69e584071f2a3131b92cc1748db1efad131df8af226dda1cecd16ad8b3e2961a2be106c1d1f82449dfb4cc66aab68c65bab0c5e6342ca738b746bbd8f71d5691169fa1a0c6f8112b3427b9642242e03cdf78947433f449106ff113a7006d3f618ffe177f5b2e1295a79d9208cb73b9f68854c87165607f12923ae647ed8f4ebbd2419b4d1329e651327a237776266093b1ab547323f6c7a75de920cd023efa5971f7faa7af25a1a0fe5969d743d8e9a648086dfed9067507297ff5dfdb322c1ead1ca9732b9fb9993336eb085d71266026ed88d5e52e25a346a70953492737b2818892f3203784ebe3bae1db0793b373b3d16fa8d03b66f65031125e640671d1a11c78faee292de1f42dde2e319851eb4ce43b0a38cf44c5ee8fbc7716c435dd4bdc337a5351521c33a510ddac0ee44b752f70cde94d45487528bc106f756ac26d6465d0a2c1823d31b90e2cac0fe2524778c32ea74f002b196784ebe3bae1db07945bf1260d3eab5f0369485967f5b73ec470df6b8ddaab153d8e4c8d52b00923bcd7cb1c7f73414691b7362338c6730d7fa7ceab651b8463988f10da236ad9c51bd7ae5d887c05ee3b5aba13511b56ce28debd726e15f6a42756cffdce1ee94e94b95cb3d9b81cd9b219ce735bf766e767a2df51a076d6be3f79dfa49280e5fda62e215021c3fd1181dc9659af80df561b6c571076eee47621f017b8ed6ae84e305902ee3e202c95cdd09424b556412cb932354ac0248ef35f2c71fdcd051a46dcd8afc85607571626fae303cc52144107b3688dab67146f5eb96e15f6a42756cffdce1ee94e94b95cb3d9c3c8c9fc2b5e80ad7f0e5f8873d85ea09cdeca06224bcc80dc7468471e3ebb8a4b7d59c62ea96ef9c92a0128a8fdd29325c5083055d38a68bf8e54f9aa1399c47cdba8251c51592522fcaa0865e28b0a8cdf980bc28009898edfe987b31430a98382bdd47d3147a0106cd7fab1a05a63d4ea5c02a6bb222b0b4cb4a310c5bf45ed058b6ca3adbc124e2c2b73374f854b8d5a336e2bb5f2c5d2ff4d29a8234d99516daf1e3a8be33ff5ed91ff4715daf962e97fa694d5899c7f89e03208dbda1313d56e72bd5b69e192420d3893e174bbd816d34f110f2e6f1d353f01dadb8db03ee2d81e2e3901b)] i)
def outerPart (i:Fin 7):Raw:=
 if i.val=5 ∨ i.val=6 then variablePack 398 0x64c31930464c09910464409908260e09814260309738e5ce1573835cc3173045cc0971455c50d71045c40970c35c208f3cd3cf20f3c63cf10f3c23cf04f38d3ce20f3863ce10f3823ce04f34a3cd24f3453cd0cf2c83cb18f2c43cb08f2c13ca20f2863ca10f2823ca04f2483c918f2443c908f2413c814f2033c614f1833c510f1423c504f1033c308f0c138e34e38c38e20e38738e18e38438e08e38138d2ce34a38d24e34538d0ce30b38c28e30938c14e30338b20e2c638b10e2c238b04e28838a1ce28638a10e28238a04e2483891ce24638910e24238904e2053880ce1c53870ce1853860ce14438508e1413840ce0c238304d34134c04d2cb34b28d2c934b14d2c334a28d28934a14d28334924d2453490cd20134704d18134514d14334404d0c334204d04130c30c30830c1cc30630c10c30230c04c2cb30b28c2c930b14c2c330a28c28930a14c28330924c2453090cc2083081cc20630810c20230804c1c730718c1c430708c1c130618c18430608c18130514c14330410c10230404c0c330208c08130104b2c82cb18b2c42cb08b2c12ca20b2862ca10b2822ca04b2482c918b2442c908b2412c814b2032c614b1832c510b1422c504b1032c308b0c128a20a28728a18a28428a08a28128920a24728918a24428908a24128814a20328714a1c328614a18328510a14228504a10328308a0c12492092472491892442490892412481492032471491c32461491832451091422450491032430890c12082082072081882042080882012071c81c62071081c22070481862061081822060481452050c81042040881012030c80822020480411c71c71c61c71071c21c70471861c61071821c60471451c50c71041c40871011c30c70821c20470411861861841860861811851461431841061021840460c31820860811810451441450851411440c50c21430441041040841011030c40821020440410c30830c108208208108104104101930064401908060e0181406030173005c40170803cf00f3803cb00f2803c900f1403c300e38038b00e28038900e14038300d34034c00d20034700d18034400d08034100c30030800c1c030600c10030200c0402cb00b2802c900b1402c300a28028900a1402830092402450090c02080081c02060081002020080401c70071801c40070801c10061801840060801810051401430041001020040400c30020800810010400190005c000c000200007000180004000080001 (if i.val=5 then (140737488355328,13,48,0x3f1fff7dfef7bcff8ff81e79e1ffffffffffffffffffbdef3fcf3c3fcf0ff77fe77ff9dfffffffdf8fbeffffe0fffffffffd,0x2bac3f5000443e77d800280a8600001403c7fdf14007016b20f00001c026de2700007215d85f0024fb13812015f2d980000a0191780000037f43cfc00000dfe0a2a0000039dbd243c216ba0000c02c1b4f0000700eb3c500001bfad2e00000079cd2e000028005d4c0012081f80c026bf8600a00558fe005007d048102dd4c001801376c8813eb1e9d4009f40ce4000500b40f2f027e105c400140bd826000a018c830004fa2b400002801cfa30413fd9ca30009fd11be0004ff2d345f828084bfb38139c7ef98009e6a2c4c004e3a38e39027fa78987c1447e3d0800a08ce0380051af71fe0827f9546ac0140dff20000a0142e540050bd4fd8002764295ec013df2e970009bd9413c005499ccdc0026a9d8017fcfe173e1446cd8fe00a0137ec4f0003a2fae63021400294f000a0231dc4004ff66a5e0027ff9ccf0013fd6daf0009fdc2e4b785058b8d40027b9a9d000141a7f1c9109f5be85e90517310220028076a2902000dfbe71d1705036acc6c4275071480014e956fe00091ef9fe4785041f61940277596e00014015ac78009fd9e0431000380628f7c0138a063e0009cb474a0004fef1072be001bfdcc2ac0aa6a221e0004fff31750027d6b10000140d649d000a0135d08004fdf67aa002670c57b0014b656b10009fc22c080058f840000027c44add001414519500090c403e80050bca2a35227132b5e8e94453c41920a02f3bb4004daa8c0400272d14b2e19698128d400a089a43ee84f96b2263c28134d000013f2d8600009eb588000051224c00002705d615c0155bf000000bdf22a6f00500fb8000027d0d8000013824000000a03ee000004fa1b000002846bc0000157940000009f43600000511af000002fdc00000013824000000abca00000050269a0000280e26000013b76d000009f7e10e200514df0000027fbeeaf30400df712000004eddb4000027f9f1193c000cfa0000000502faef754001c6cdc80000a011228a74003804893000000e23d3c4800500fb8000027d0d80000139037a3000a02466d0440037e9d6c58d800e11af000005016f80000001c0b2e59ef8007031376c65001bfcaac78fca00b88300050465630002811cfc26093e176919908be600064da9d5000506e23519c2828b2f2e113fce0f20009c6d9f90004d758b6e3e283119b5501398f838000a01efb50004e716cf00027e185dcb013b1943c000b7721000005024b8660027741b509e140360b1bdc0070096006a7001c053d38d95887174e5291c27f6986222000d35466ac004fe57134b7721c7077bf30091400880004cf5c43c0027f6002dc9000d83f8d5e805019eff000001c0785eced400701f0985e0001be0f02dffcba3d76df0052f2738b00280853a1c9004dda86b42c054ea232000290825840014c8f57d000a018887213a037f73fdf65800dfda6373880037ddcd37e0800dfa24c00004fd126000027ad65a8c013250a97ee89ee6e400005232380000286620060014bb6800000a01c2b56a542395f63000013fdae3b000a5db4000004ff687cc73e81c04ac6dae000702f7924b4001c029540e2afc701fdac000001c05dfb0e1610678bef09d827cb4ac00014ed2fa0000aced2a80005464700000216381f85d5274b0a00009fe2d12b940037fb9b9000000e01ad22c620837ed79bfd6000df6391b1bc0037f62e8dc49acc8930000004e0beedcd428104c0844d70cb6933000047b4b19a0027fa827400000f1a47743404f4b2987002af6ed00001404597e67800702b807e20001c0ba177821f0638f0000002224c00000142ca3620a0406fb0349f75b01bff8c02c00a016afa5ac0037fbda372ebf0dff7a310004fea314f00001c15ab9c6880079e5a998002816c388e3000dfd353d0e8dab96053bf00140fd0869ec0070daff3181561bf7e2fb1ba48703f2e80fd801bd317eaa92007233b0d4b0d41bd6a78a072e0702dc11f4fb41c0021de0009fe0e1aa840037f95d9640000e015f490000037fadaae40000c48e4c0000500445c44027b75df7c013f774778009effa6010052093f868023ba3bc00016eac05bd00a48a2084005882fcf7802a9ad528c013ea559fd0000700df0f57c64c93d4c0013c93e26c14a3def2e8a94e7abd0e9429d204e7add43448013489f48246d4c50a9c17390001bfc3ea7fe000703190909c001c892eb80009f1b199f060037e6fe31d8000df501dd28e0038222e220014802cff8008fb603cc005011171100001cf0545f1009fe175471e8038200b3fe0000fa31ab25524fdb6cb0390e9c0397a360c906fe20a1209619bf2fea2686e86fea41fe081e1c0c443d691d0efe523f1b57a1c05d71260cbf6fbe3ef785611c06e1afa65ec70173ae788481bfa2cc157d186fd6825e67e81bf856deb6de0703c037ec3201b4afe373000070eb695998dc3c7910825ebfc6e7929a4f4a51e581fe80000070fcea0389421ac7cdd1d8bb070e79eac06321e43c9de800a99aff00005655f60000280dffa160000ce108c00004708460000278f800b81a00e2a1dda8ff803) else (140737488355328,14,48,0x3ffc65beff7bdf3fff7fefffffff83ffffffffffffffdef7cffffffffffffffffffffffffffffffff1ffffffffffffffff7f,0x92300dfc0025e8e9578002620000065a99a25000a5f20010000a39fe140000a00beb000009fe82a00000a03f9000000a44c05cf80097b810e98009fb05f00000a42c5955b809fef7f800009dd96000000a001800183c800060053f89a00ab6d000180664cbe0e2800300064e60001803a19ef0027fd556c000280e3efcb1427e020006061800180660005f40000180580005fed2b2c800a00289100009e3fc0017a280005fce2641000a01d6d48000a02ab70d5b0b600000181455eca002802241e00027887c5e63225c9800056a200017f8e9fb2002802c5ec00027f26104d522803782ec0027e90af4000284c60969b4298007400000665880017f0c1a800027a410fa80028201f07c80298fa54c00028ce304553c27f808006018600180198005fd0000198000004b00000198000006c0000017ffd000000280e40006006ca7c8009a3800017fe4bc79b8270dc0006030c7800009fcf38800009dccf2de000aa7ef9f00009d9fd02a908a000e4000009e9227c0000a16dd840000a0c5b168800a03ae19000097038beac48891100011eec00061863c00000a1557480000a2a03a48000963751800009f39b95d8009370b8200009f96c1c5f509f6210c8000a087f36000092797e476989ffd591ddd6a0ff5c6b000aa9560013f410005bc44001ff80000663060018cf300047a0000180ea03140e27e15e8945328146166b38281b180059a000017dff226ecd2e0000006014ec1e9309fdf32ce410a01d4840000a00eeab68009fb68ec2800a0a0d0c28009f309793800ae9663600009fa14d2e4009d000001d4000005a00000150000006000c0000009fff6d00000b50000018002a0000027ff5800000274000005400000180030000002853404200027e70ae9400276c9108400279ae68f40027afd7580002681b2ba40027f4dc6740027ae0e2d80026ca07e800026e9a8d80002cde0981400282e52c64002969a41ec002a92b0d8000270b82b3e002500000060018000000a00fad55000940fe2b10008bccc4888009ffd0000000a37450c0000b69d99c8800be385fbe800a0008001804df5d50027ffdb34000280b3ba9d3827fbc0005fec80ae8009fd94550000a08fa653370a10000017e900f1a0028055f0c000282176b387827e640005f93000180cdf3080027e6acb800027f945688dc27c9c32c00028a2e50800027a3a7811b4282420005ff63e80000a009c180000a5aeacf4c00a418bf26000a762caa43768f00000182495a000027db6a6000026030af8a00288e6d4f00025cc96d8d3829b5c000673d00017d8fa0000027dddac0000282706000002822254000027dcfb3740024b09d7200027c3a61a7692c6f95bb0002b7048c00002bca98068a9280080000002776cee80002889311800028e87916d00281a2bd980023bd7d21c61a7ff990000027ff93000002924ad000002900176000026db530000026ffe8a000028279afd80028044d1a0002db809746a525410166800262aedd80002230ab382002869cfe800027b65a6a000270c9342000280270b5400283cd5c00002746159c0a627b6e2c0a0027bd9e60400278925fc400276fcb9800028f4fd26f1e28403a09a0027120b9f400270094f8000267d9914f302d2e20006000af6c000a7131f12800b259e104000a3f50972088b7348001b9837c000029a38ae0e7828879233aa827dfcbe6a00280c40fae0024bbed9ae0027f5cf180002887089803da72a3d3be002614a7690002591e4500002841fe7e7782763e80000026eed6000002126e44ee0027c57eedb3000db622dd86949e21f68000099d36a0000098978dacbb0b518db0ef909bf7209e8009a99ad6f000967054e0000a3eaf2165809ee058e8000bb5d4400000a77a5b1e800b2fd4d96000baa4be96e209f3c066600003674da80000286517f84df80df5da6d702a0381b2f3020029e7c9d6000244cb38fbb326664000537cf800000a1c535d9c5cb37fe0145e002fba6cb140025c4ad9851da7acd7ca60028205419aa800e2710243ef94327504fa89c28212507f0000dcd2a51d26f1b32053580002967aab7d4b60de78f27a89903823b82b3e860df7fc6720009bbb56520009a5a3ec00009ff41500000a017d6000009fc07000000a006ec75aaca045bc79f889fdf7bb44009fd640f4778a1af349e6d49fcfb710c149d972d79dc8ace2c61bc989fcd521d1b0a35be32de74af972eced949f719917f5423821ef6610e1ce0042a9b73f9e2064df8009fb8d7ae7aca07ff53e60e9f8c81c0cb0a10e075d732a031b72da389ff052b49e8a16b7e536080372ce5570002eae0a3280028eb7d45f0027bd5b89be400c786c479c009f42cfdaa700381197af3ac280967f23b626f5ab3d24c282b08a3eb628560f5a57228772eb4433e61abf2a12c273799d78e2aa15bbe7b02a82a5bc8833b7df7626b5e208bbea06793002932f48d10724e42f257532b57ef5ff3825e82f3ebcd2379c9d3a4c254018f0d04282300f2afe8fd88fca4bb30b5c42c4ae22866557da678b03ef53eca8b085e6fc3c09cb632a72d096d59ca90c084f8d88fc40a12a22006f23b5a2dbb63453ee2234b873c53f905794fe0288dc7d1959dd963e5c9dca29e57e249208bb5bc3529db9539ea0e1794efda35c388d6e6bc0029078a400002a19608d40025e717e000025e717e000027767e1414000d3fb73a0000a38ff6056c003))
 else block (3/2) [] (piece i 1)
def base (i:Fin 7):Raw:=keyRows [outerPart i,block (3/2) [] (piece i 4)]
def Z93 (i:Fin 7):Raw:=keyRows [unita0 i,base i,unita2 i,unita3 i]
def groupCheck (i:Fin 7):Prop:=
 block (3/2) [] (piece i 0)=unita0 i ∧
 block (3/2) [] (piece i 2)=unita2 i ∧
 block (3/2) [] (piece i 3)=unita3 i
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece0c0:block (3/2) [] (piece 0 0)=unita0 0:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece0c2:block (3/2) [] (piece 0 2)=unita2 0:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece0c3:block (3/2) [] (piece 0 3)=unita3 0:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece1c0:block (3/2) [] (piece 1 0)=unita0 1:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece1c2:block (3/2) [] (piece 1 2)=unita2 1:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece1c3:block (3/2) [] (piece 1 3)=unita3 1:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece2c0:block (3/2) [] (piece 2 0)=unita0 2:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece2c2:block (3/2) [] (piece 2 2)=unita2 2:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece2c3:block (3/2) [] (piece 2 3)=unita3 2:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece3c0:block (3/2) [] (piece 3 0)=unita0 3:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece3c2:block (3/2) [] (piece 3 2)=unita2 3:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece3c3:block (3/2) [] (piece 3 3)=unita3 3:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece4c0:block (3/2) [] (piece 4 0)=unita0 4:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece4c2:block (3/2) [] (piece 4 2)=unita2 4:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece4c3:block (3/2) [] (piece 4 3)=unita3 4:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece5c0:block (3/2) [] (piece 5 0)=unita0 5:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece5c2:block (3/2) [] (piece 5 2)=unita2 5:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece5c3:block (3/2) [] (piece 5 3)=unita3 5:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece6c0:block (3/2) [] (piece 6 0)=unita0 6:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece6c2:block (3/2) [] (piece 6 2)=unita2 6:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev piece6c3:block (3/2) [] (piece 6 3)=unita3 6:=by decide +kernel
abbrev checkGroup (i:Fin 7):groupCheck i:=by
 fin_cases i
 · exact ⟨piece0c0,piece0c2,piece0c3⟩
 · exact ⟨piece1c0,piece1c2,piece1c3⟩
 · exact ⟨piece2c0,piece2c2,piece2c3⟩
 · exact ⟨piece3c0,piece3c2,piece3c3⟩
 · exact ⟨piece4c0,piece4c2,piece4c3⟩
 · exact ⟨piece5c0,piece5c2,piece5c3⟩
 · exact ⟨piece6c0,piece6c2,piece6c3⟩
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev outerCheck5:block (3/2) [] (piece 5 1)=outerPart 5:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev outerCheck6:block (3/2) [] (piece 6 1)=outerPart 6:=by decide +kernel
abbrev checkOuter (i:Fin 7):block (3/2) [] (piece i 1)=outerPart i:=by
 fin_cases i
 · rfl
 · rfl
 · rfl
 · rfl
 · rfl
 · exact outerCheck5
 · exact outerCheck6
def classActual (i:Fin 6):Raw:=unitcl i
def regular (i:Fin 7):Raw:=Z93 i
def endpoints (i:Fin 6):Raw:=Z1g (classActual i)
def lefts (i:Fin 6):Raw:=classLeft (classActual i)
def Zx (f:Fin 7→Raw) (g h:Fin 6→Raw):Fin 7→List (ℤ×Raw):=
 ![[(60,f 0),(360,h 0)],[(60,f 1),(60,g 0),(150,h 1)],
   [(60,f 2),(60,g 1),(80,h 2)],[(60,f 3),(60,g 2),(45,h 3)],
   [(60,f 4),(60,g 3),(24,h 4)],[(60,f 5),(60,g 4),(10,h 5)],[(60,f 6),(60,g 5)]]
abbrev Z30 (v:ℕ→ℝ) (f:Fin 7→Raw) (g h:Fin 6→Raw) (i:Fin 7):
 ((Zx f g h i).map fun p=>eval v (amount p)).sum=
 F4.carried (fun j=>eval v (fromRaw (f j))) (fun j=>eval v (fromRaw (g j)))
   (fun j=>eval v (fromRaw (h j))) i:=by
 fin_cases i <;> norm_num [Zx,F4.carried,amount,eval_scale] <;> ring_nf
 all_goals first | rfl | (rw [add_right_comm];rfl) | (rw [add_comm (eval v (fromRaw (f 2)))];rfl)
def residuals (i:Fin 7):Raw:=residual (FX.coefficients.getD i.val [])
 (Zx regular endpoints lefts i)
abbrev Z94 {n:ℕ} (c:Data n) (i:Fin 7):
 0 ≤ eval c.raw (fromRaw (Z93 i)):=by
 have hp (ts:List Term):0 ≤ valR c.raw (accum (3/2) [] templates (Zag (3/2)) ts):=by
   have he:=Zb6 c (3/2) [] templates (Zag (3/2)) (by norm_num;exact c.minor) (by simp) (by simp) ts
   rw [fromVal] at he
   have hd:(0:ℝ)<den:=by norm_num [den]
   have hh:=mul_nonneg he hd.le
   rwa [div_mul_cancel₀ _ hd.ne'] at hh
 obtain ⟨a,b,d⟩:=checkGroup i
 rw [Z93,fromVal,keyRowsVal,←a,←b,←d,base,←checkOuter]
 apply div_nonneg _ (by norm_num [den])
 simp only [List.flatten_cons,List.flatten_nil,List.append_nil,FX.pairSum,keyRowsVal,block,trimRVal,joinVal]
 exact add_nonneg (hp _) (add_nonneg (add_nonneg (hp _) (hp _)) (add_nonneg (hp _) (hp _)))
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev cert0:block (3/2) [] (classTerms 0)=classActual 0:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev cert1:block (3/2) [] (classTerms 1)=classActual 1:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev cert2:block (3/2) [] (classTerms 2)=classActual 2:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev cert3:block (3/2) [] (classTerms 3)=classActual 3:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev cert4:block (3/2) [] (classTerms 4)=classActual 4:=by decide +kernel
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
abbrev cert5:block (3/2) [] (classTerms 5)=classActual 5:=by decide +kernel
abbrev classCheck (i:Fin 6):block (3/2) [] (classTerms i)=classActual i:=by
 fin_cases i
 · exact cert0
 · exact cert1
 · exact cert2
 · exact cert3
 · exact cert4
 · exact cert5
abbrev Z19 {n:ℕ} (c:Data n) (i:Fin 6) :
   0 ≤ eval c.raw (fromRaw (classActual i)):=by
 rw [←classCheck i,block,fromVal,trimRVal,joinVal,←fromVal]
 exact Zb6 c (3/2) [] templates (Zag (3/2)) (by norm_num;exact c.minor)
   (by simp) (by simp) (classTerms i)
abbrev affineRaw (p:Raw) (h:∀ a∈p,a.1.count 29 ≤ 1):AffineOK (fromRaw p):=by
 intro a ha
 obtain ⟨w,hw,hv⟩:=List.mem_filterMap.mp ha
 by_cases he:w.2=0
 · simp [he] at hv
 · simp only [he,if_false,Option.some.injEq] at hv
   rw [←hv]
   exact h w hw
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z1a:AffineOK (fromRaw (classActual 0)):=affineRaw _ (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z1b:AffineOK (fromRaw (classActual 1)):=affineRaw _ (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z1c:AffineOK (fromRaw (classActual 2)):=affineRaw _ (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z1d:AffineOK (fromRaw (classActual 3)):=affineRaw _ (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z1e:AffineOK (fromRaw (classActual 4)):=affineRaw _ (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z1f:AffineOK (fromRaw (classActual 5)):=affineRaw _ (by decide +kernel)
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z9j:ResidualOK (residuals 0):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z9k:ResidualOK (residuals 1):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z9l:ResidualOK (residuals 2):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z9m:ResidualOK (residuals 3):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z9n:ResidualOK (residuals 4):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z9o:ResidualOK (residuals 5):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 50000 in
abbrev Z9p:ResidualOK (residuals 6):=by decide +kernel
abbrev classAffine (i:Fin 6):AffineOK (fromRaw (classActual i)):=by
 fin_cases i
 · exact Z1a
 · exact Z1b
 · exact Z1c
 · exact Z1d
 · exact Z1e
 · exact Z1f
abbrev Z9i (i:Fin 7):ResidualOK (residuals i):=by
 fin_cases i
 · exact Z9j
 · exact Z9k
 · exact Z9l
 · exact Z9m
 · exact Z9n
 · exact Z9o
 · exact Z9p
abbrev large {n:ℕ} (hn:9 ≤ n) (c:Data n) :
   0 ≤ eval (FG.values c) FX.bernstein:=by
 let z:ℝ:=9/(n:ℝ)
 have hnr:(9:ℝ) ≤ n:=by exact_mod_cast hn
 have hn0:(0:ℝ) < n:=by linarith
 have hz:0 ≤ z:=by dsimp [z]; positivity
 have hz1:z ≤ 1:=by dsimp [z]; exact (div_le_one hn0).mpr hnr
 have hNz:c.raw 29*z=9:=by
   change (n:ℝ)*(9/(n:ℝ))=9
   field_simp [hn0.ne']
 let f:Fin 7 → ℝ:=fun i=>eval c.raw (fromRaw (regular i))
 let g:Fin 6 → ℝ:=fun i=>eval c.raw (fromRaw (endpoints i))
 let h:Fin 6 → ℝ:=fun i=>eval c.raw (fromRaw (lefts i))
 let R:Fin 7 → ℝ:=fun i=>eval c.raw (resCode (residuals i))
 let P:Fin 7 → ℝ:=fun i=>eval c.raw (FX.coefficients.getD i.val [])
 have hf : ∀ i,0 ≤ f i:=fun i=>
   Z94 c i
 have hgh : ∀ i,0 ≤ z*g i+(1-z)*h i:=fun i=>
   Z9 c (classActual i) (Z19 c i) (classAffine i) z hz hNz
 have hR : ∀ i,-(c.K/1250) ≤ R i:=fun i=>
   (abs_le.mp (Z9q c (residuals i) (Z9i i))).1
 have hP : ∀ i,P i=F4.carried f g h i+R i:=by
   intro i
   have ht:(∀ j:Fin 7,fits (FX.coefficients.getD j.val []) den=true):=by decide +kernel
   have he:=Z9s c.raw (FX.coefficients.getD i.val [])
     (Zx regular endpoints lefts i) (ht i)
   rw [Z30] at he
   exact he
 have hglue:=F4.glue_lower P f g h R (c.K/1250) hz hz1 hf hgh hR hP
 change -(c.K/1250) ≤ ∑ i:Fin 7,F4.B6 i (9/(n:ℝ))*
   eval c.raw (FX.coefficients.getD i.val []) at hglue
 rw [F8.Zm]
 nlinarith only [hglue,c.Z2,sq_nonneg c.Y]
end F9
namespace F0
def Z9f (k:ℕ):Configuration (k+k+1):=
 fun i c=>if c=(if i.val ≤ k then 0 else 1) then 1 else 0
abbrev axis0_apply (c:Fin 2):axis0 c=(if c=0 then 1 else 0):=by
 fin_cases c <;> rfl
abbrev axis1_apply (c:Fin 2):axis1 c=(if c=1 then 1 else 0):=by
 fin_cases c <;> rfl
abbrev Z9g (k:ℕ):Z9f k=clusters k axis0 axis0 axis1:=by
 funext i c
 refine Fin.cases ?_ (fun j=> ?_) i
 · simpa only [Z9f,Fin.val_zero,Nat.zero_le,if_true,clusters,Fin.cons_zero]
     using (axis0_apply c).symm
 · refine Fin.addCases (fun a=> ?_) (fun b=> ?_) j
   · have ha:a.val+1 ≤ k:=by omega
     simpa only [Z9f,Fin.val_succ,Fin.val_castAdd,ha,if_true,
       clusters,Fin.cons_succ,Fin.append_left] using (axis0_apply c).symm
   · have hb : ¬k+b.val+1 ≤ k:=by omega
     simpa only [Z9f,Fin.val_succ,Fin.val_natAdd,hb,if_false,
       clusters,Fin.cons_succ,Fin.append_right] using (axis1_apply c).symm
abbrev Z9h (k:ℕ) {p:ℝ} (hp:0<p) :
   potential p (Z9f k)=2*(k:ℝ)^2:=by
 rw [Z9g]
 exact Zi k hp
end F0
namespace FZ
open F0 FV FQ
abbrev Zaz (k:ℕ) {p:ℝ} (hp:0<p) :
   OMA.S_arxiv_2212_04444.framePotential p (OMA.S_arxiv_2212_04444.repeatedAxes k)=2*(k:ℝ)^2:=by
 let E:ℕ → ℝ:=fun N=>F0.potential p
   (fun (i:Fin N) (c:Fin 2)=>if c=(if i.val ≤ k then 0 else 1) then 1 else 0)
 change E (2*k+1)=2*(k:ℝ)^2
 rw [show 2*k+1=k+k+1 by omega]
 exact F0.Z9h k hp
abbrev Z4i (k:ℕ) {p:ℝ} (hp:0<p):Good k p ↔
   ∀ X:OMA.S_arxiv_2212_04444.Configuration (2*k+1),
     OMA.S_arxiv_2212_04444.UnitConfiguration X →
     OMA.S_arxiv_2212_04444.framePotential p (OMA.S_arxiv_2212_04444.repeatedAxes k) ≤
       OMA.S_arxiv_2212_04444.framePotential p X:=by
 rw [Zaz k hp]
 let G:ℕ → Prop:=fun N=> ∀ X:F0.Configuration N,
   F0.unit X → 2*(k:ℝ)^2 ≤ F0.potential p X
 change G (k+k+1) ↔ G (2*k+1)
 rw [show 2*k+1=k+k+1 by omega]
abbrev Zbg (k:ℕ) :
   Fi.threshold Good k=OMA.S_arxiv_2212_04444.transition k:=by
 unfold Fi.threshold Fi.pfx OMA.S_arxiv_2212_04444.transition
 congr 1
 ext q
 constructor
 · intro h p hp hpq
   exact (Z4i k hp).mp (h p hp hpq)
 · intro h p hp hpq
   exact (Z4i k hp).mpr (h p hp hpq)
abbrev Zba
   (hseven : ∀ c:Data 7,c.K ≤ (9/8:ℝ) → eval c.raw FX.energy7 ≤ 0 →
     0 ≤ eval c.raw FX.energy7)
   (hlarge : ∀ n:ℕ,9 ≤ n → ∀ d:Data n,
     0 ≤ eval (FG.values d) FX.bernstein) :
   type_of% @OMA.S_arxiv_2212_04444.main:=by
 have h:=F0.Zbm hseven hlarge
 have he:Fi.threshold Good=OMA.S_arxiv_2212_04444.transition:=
   funext Zbg
 rw [he] at h
 exact h
end FZ
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_04444.main := by
 exact FZ.Zba F9.seven (fun n hn d => F9.large hn d)
end
