import OMAStatements.S_oeis_a097913

namespace OeisA097913

def IsUnimodularGram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  G.IsSymm ∧ (G.map (Int.cast : ℤ → ℝ)).PosDef ∧ G.det = 1

def IsStrictlyOddUnimodularGram {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  IsUnimodularGram G ∧ ∃ v : Fin n → ℤ, ¬ Even (dotProduct v (G.mulVec v))

noncomputable def genus2RepCount {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (a b c : ℤ) : ℕ :=
  Nat.card {p : (Fin n → ℤ) × (Fin n → ℤ) // dotProduct p.1 (G.mulVec p.1) = a ∧
    dotProduct p.1 (G.mulVec p.2) = b ∧ dotProduct p.2 (G.mulVec p.2) = c}

noncomputable def genus2Theta {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) : (ℤ × ℤ × ℤ) → ℚ :=
  fun t => (genus2RepCount G t.1 t.2.1 t.2.2 : ℚ)

noncomputable def thetaSpace (n : ℕ) : Submodule ℚ ((ℤ × ℤ × ℤ) → ℚ) := Submodule.span ℚ
    {f | ∃ G : Matrix (Fin n) (Fin n) ℤ, IsUnimodularGram G ∧ f = genus2Theta G}

noncomputable def strictlyOddThetaSpace (n : ℕ) : Submodule ℚ ((ℤ × ℤ × ℤ) → ℚ) := Submodule.span ℚ
    {f | ∃ G : Matrix (Fin n) (Fin n) ℤ, IsStrictlyOddUnimodularGram G ∧ f = genus2Theta G}

noncomputable def genus2Conv (f g : (ℤ × ℤ × ℤ) → ℚ) : (ℤ × ℤ × ℤ) → ℚ := fun t =>
    if 0 ≤ t.1 ∧ 0 ≤ t.2.2 then
      let M : ℤ := t.1 + t.2.2
      ∑ a₁ ∈ Finset.Icc 0 t.1, ∑ c₁ ∈ Finset.Icc 0 t.2.2, ∑ b₁ ∈ Finset.filter (fun b₁ : ℤ =>
            b₁ ^ 2 ≤ a₁ * c₁ ∧ (t.2.1 - b₁) ^ 2 ≤ (t.1 - a₁) * (t.2.2 - c₁))
          (Finset.Icc (-M) M),
          f (a₁, b₁, c₁) * g (t.1 - a₁, t.2.1 - b₁, t.2.2 - c₁)
    else 0

def poincareSeq (n : ℕ) : ℕ := (Finset.filter
    (fun t : ℕ × ℕ × ℕ × ℕ => 18 * t.1 + 8 * t.2.1 + 12 * t.2.2.1 + 24 * t.2.2.2 ≤ n)
    (Finset.range 2 ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1))).card

def strictlyOddPoincareSeq (n : ℕ) : ℕ := poincareSeq n -
    (Finset.filter (fun t : ℕ × ℕ => 8 * t.1 + 24 * t.2 = n)
      (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).card

def gramZ : Matrix (Fin 1) (Fin 1) ℤ := fun _ _ => 1

def gramE8 : Matrix (Fin 8) (Fin 8) ℤ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 4
  else if i.1 = 7 ∧ j.1 = 7 then 2
  else if i.1 = 7 ∨ j.1 = 7 then 1
  else if i.1 = 0 ∨ j.1 = 0 ∨ i = j then 2
  else 1

def gramD12Plus : Matrix (Fin 12) (Fin 12) ℤ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 4
  else if i.1 = 11 ∧ j.1 = 11 then 3
  else if i.1 = 11 ∨ j.1 = 11 then 1
  else if i.1 = 0 ∨ j.1 = 0 ∨ i = j then 2
  else 1

def gramA17A1 : Matrix (Fin 18) (Fin 18) ℤ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 3
  else if (i.1 = 0 ∧ (j.1 = 14 ∨ j.1 = 17)) ∨ (j.1 = 0 ∧ (i.1 = 14 ∨ i.1 = 17)) then 1
  else if i.1 = 0 ∨ j.1 = 0 then 0
  else if i = j then 2
  else if (i.1 + 1 = j.1 ∧ j.1 < 17) ∨ (j.1 + 1 = i.1 ∧ i.1 < 17) then -1
  else 0

def gramD24Plus : Matrix (Fin 24) (Fin 24) ℤ := fun i j => if i.1 = 0 ∧ j.1 = 0 then 4
  else if i.1 = 23 ∧ j.1 = 23 then 6
  else if i.1 = 23 ∨ j.1 = 23 then 1
  else if i.1 = 0 ∨ j.1 = 0 ∨ i = j then 2
  else 1
private lemma bD (a : Fin 2) : a=0∨a=1:=match a with | 0 => .inl rfl | 1 => .inr rfl
private lemma ad {c : Prop} [Decidable c] {α : Sort*} {t e : α} (h : ¬c) :
  ite c t e = e := if_neg h
private lemma ai {c : Prop} [Decidable c] {α : Sort*} {t e : α} (h : c) :
  ite c t e = t := if_pos h
private abbrev aR {n : ℕ} := @IsUnimodularGram n
private abbrev c8 {n : ℕ} := @IsStrictlyOddUnimodularGram n
private abbrev ay {m n : ℕ} : Fin m ⊕ Fin n ≃ Fin (m+n):=finSumFinEquiv
private noncomputable abbrev aX {R : Type*} [Semiring R] : Polynomial R:=Polynomial.X
private noncomputable abbrev aV {R : Type*} [Semiring R] : R →+* Polynomial R:=Polynomial.C
private lemma aB {α : Type*} {m : ℕ} (x : α) (u : Fin m -> α) :
  Matrix.vecCons x u 0 = x := rfl
private lemma aH {α : Type*} {m : ℕ} (x : α) (u : Fin (m + 1) -> α) :
  Matrix.vecCons x u 1 = u 0 := rfl
private lemma cz (R : Type*) [AddMonoidWithOne R] (p : ℕ) [CharP R p] :
  (p : R) = 0 := CharP.cast_eq_zero R p
private lemma Y {α β : Sort*} {a₁ a₂ : α} (f : α -> β) (h : a₁ = a₂) :
  f a₁ = f a₂ := congrArg f h
private lemma aC {α β : Type*} [AddCommMonoid β] [TopologicalSpace β] {f g : α -> β}
  (h : ∀ b, f b = g b) : ∑' b,f b=∑' b,g b:=tsum_congr h
private lemma aE {a b c : ℝ} (h : a ≤ b) (w : 0 ≤ c) : c*a ≤ c*b :=
 mul_le_mul_of_nonneg_left h w
private lemma ag {α β : Type*} [AddCommMonoid β] {s₁ s₂ : Finset α} {f g : α -> β}
  (h : s₁ = s₂) (w : ∀ x ∈ s₂, f x = g x) : s₁.sum f=s₂.sum g:=Finset.sum_congr h w
private noncomputable abbrev cr : PowerSeries ℚ:=PowerSeries.X
private lemma bb (x : ℝ) : 0 < Real.exp x:=Real.exp_pos x
private lemma aS : (0:ℝ) < Real.pi:=Real.pi_pos
private lemma av {X zY : Type*} [TopologicalSpace X] [TopologicalSpace zY] {y : zY} :
  Continuous (fun _ : X => y) := continuous_const
private lemma bM : Continuous (Complex.ofReal:ℝ->ℂ):=Complex.continuous_ofReal
private lemma cV : Continuous Complex.exp:=Complex.continuous_exp
private lemma bZ {α : Type*} (f : α -> ℂ) (a : ℂ) : (∑' x,a*f x)=a*∑' x,f x :=
 tsum_mul_left
private lemma bw (n : ℕ) : (0:Fin (n+1)).val=0:=rfl
private lemma aZ (n : ℕ) : (1:Fin (n+2)).val=1:=rfl
private lemma bS {n : ℕ} {a b : Fin n} : a=b↔a.1=b.1:=Fin.ext_iff
private lemma cn {α β : Type*} (a₁ : α) (b₁ : β) (a₂ : α) (b₂ : β) :
  ((a₁, b₁) = (a₂, b₂)) = (a₁ = a₂ ∧ b₁ = b₂) := Prod.mk.injEq a₁ b₁ a₂ b₂
private lemma c9 (n : ℕ) : Fintype.card (Fin n)=n:=Fintype.card_fin n
private lemma bq {x y : ℝ} (h : x ≤ y) : Real.exp x ≤ Real.exp y:=Real.exp_le_exp.mpr h
private lemma cD {r : ℝ} (h : r ≠ 0) : (r:ℂ)≠0:=Complex.ofReal_ne_zero.mpr h
private lemma aT (a : ℕ) : (0:ℝ) ≤ (a:ℝ):=a.cast_nonneg
private lemma dJ (a : ℕ) : (0:ℝ) ≤ (a:ℝ)+1:=a.cast_add_one_pos.le
private lemma d4 {a b : ℤ} (h0 : 0 ≤ a) (h : a ≤ b ∨ a ≤ -b) : a^2 ≤ b^2 :=
 sq_abs b▸pow_le_pow_left₀ h0 (le_abs.mpr h) 2
private lemma c_ {α E : Type*} [SeminormedAddCommGroup E] [CompleteSpace E]
  {f : α -> E} {g : α -> ℝ} (hg : Summable g) (h : ∀ a, ‖f a‖ ≤ g a) :
  Summable f := Summable.of_norm_bounded hg h
private lemma da {α : Type*} {s : Set α} (hs : s.Finite) {a : α} :
  a ∈ hs.toFinset ↔ a ∈ s := Set.Finite.mem_toFinset hs
private lemma ah {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a*b:=mul_nonneg ha hb
private def br (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ):=Finset.filter
  (fun t:ℕ × ℕ × ℕ × ℕ=>18*t.1+8*t.2.1+12*t.2.2.1+24*t.2.2.2 ≤ n)
  (Finset.range 2 ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1))
private def cs (n : ℕ) : Finset (ℕ × ℕ) :=
 Finset.filter (fun t:ℕ × ℕ=>8*t.1+24*t.2=n)
  (Finset.range (n+1) ×ˢ Finset.range (n+1))
private lemma dt (n : ℕ) : poincareSeq n=(br n).card:=rfl
private lemma bm {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ} : t∈br n ↔
   t.1 < 2∧18*t.1+8*t.2.1+12*t.2.2.1+24*t.2.2.2 ≤ n := by
 simp only[br,Finset.mem_filter,Finset.mem_product,Finset.mem_range];omega
private lemma du {n : ℕ} {t : ℕ × ℕ} :
  t ∈ cs n ↔ 8 * t.1 + 24 * t.2 = n := by
 simp only[cs,Finset.mem_filter,Finset.mem_product,Finset.mem_range];omega
private lemma f_ (m : ℕ) : poincareSeq (2*m+1)=poincareSeq (2*m) := by
 simp only[dt];congr 1;ext t;simp only[bm];omega
private lemma fd (n : ℕ) :
   (cs n).card = if 8 ∣ n then n / 24 + 1 else 0 := by
 by_cases h8:8∣n
 · rw[ai h8];rcases h8 with⟨k,rfl⟩
   have c:(cs (8*k)).card=(Finset.range (k/3+1)).card:=by
    refine Finset.card_bij (fun t _=>t.2) (fun t ht => ?_) (fun s l t ht h => ?_)
      (fun d o => ?_)
    · rw[du] at ht;rw[Finset.mem_range];omega
    · rw[du] at l ht;ext<;>omega
    · rw[Finset.mem_range] at o;exact⟨(k-3*d,d),du.mpr (by omega),rfl⟩
   rw[c,Finset.card_range];omega
 · rw[ad h8,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
   intro t ht;rw[du] at ht;exact h8 ⟨t.1+3*t.2,by omega⟩
private lemma gG (n : ℕ) : (cs n).card ≤ poincareSeq n := by
 rw[dt]
 refine Finset.card_le_card_of_injOn (fun t:ℕ × ℕ=>(0,t.1,0,t.2))
   (fun t c => ?_) (fun s _ t _ h => ?_)
 · rw[Finset.mem_coe,du] at c;rw[Finset.mem_coe,bm];dsimp only;omega
 · simp only[cn] at h;exact Prod.ext h.2.1 h.2.2.2
section
open Finset PowerSeries
private lemma fe (f : ℕ -> ℚ) (d n : ℕ) : PowerSeries.coeff n (mk f*(1-cr^d)) =
   f n-if d ≤ n then f (n-d) else 0 := by
 rw[mul_sub,mul_one,map_sub,coeff_mk,coeff_mul_X_pow',coeff_mk]
private lemma fD {α : Type} (d : ℕ) (c : 0 < d) (R : ℕ -> Finset α) (w : α -> ℕ)
   (l : ∀ m x, x ∈ R m ↔ w x ≤ m) :
   mk (fun m => (((range (m + 1) ×ˢ R m).filter
    (fun p => d * p.1 + w p.2 = m)).card : ℚ)) * (1 - cr ^ d) =
   mk (fun m => (((R m).filter (fun x => w x = m)).card : ℚ)) := by
 ext n;rw[fe,coeff_mk]
 let S:=fun m=>(range (m+1) ×ˢ R m).filter fun p=>d*p.1+w p.2=m
 have q:((S n).filter fun p=>¬ 1 ≤ p.1).card=((R n).filter fun x=>w x=n).card :=
   card_bij (fun p _=>p.2)
    (fun⟨k,x⟩ o=>by
     simp only[S,mem_filter,mem_product,mem_range,l] at o ⊢;obtain rfl:k=0:=by omega
     exact⟨o.1.1.2,by linarith[o.1.2]⟩)
    (fun⟨_,_⟩ ha ⟨_,_⟩ hb h=>by
     simp only[S,mem_filter] at ha hb;exact Prod.ext (by omega) h)
    (fun x v=>⟨(0,x),by
     simp only[S,mem_filter,mem_product,mem_range,l] at v ⊢
     omega,rfl⟩)
 by_cases hd:d ≤ n
 · have o:((S n).filter fun p=>1 ≤ p.1).card=(S (n-d)).card :=
    card_bij (fun p _=>(p.1-1,p.2))
     (fun⟨k,x⟩ o=>by
      simp only[S,mem_filter,mem_product,mem_range,l] at o ⊢
      have h1:d*(k-1)+d=d*k:=by rw[<-Nat.mul_succ];exact Y (d * ·) (by omega)
      have A:d ≤ d*k:=Nat.le_mul_of_pos_right d (by omega)
      by_cases c:d=0
      · subst c;simp only[zero_mul,zero_add,Nat.sub_zero] at *; omega
      · have H:k-1 ≤ d*(k-1):=Nat.le_mul_of_pos_left _ (by omega);omega)
     (fun⟨_,_⟩ ha ⟨_,_⟩ hb h=>by
      simp only[S,mem_filter,cn] at ha hb h;exact Prod.ext (by omega) h.2)
     (fun⟨k,x⟩ hu=>⟨(k+1,x),by
      simp only[S,mem_filter,mem_product,mem_range,l] at hu ⊢
      have h1:d*(k+1)=d*k+d:=Nat.mul_succ d k;have:=Nat.le_mul_of_pos_left k c
      exact⟨⟨⟨by omega,by omega⟩,by rw[h1];omega⟩,by omega⟩,rfl⟩)
   rw[ai hd,<-card_filter_add_card_filter_not (fun p:ℕ × α => 1 ≤ p.1),o,q];push_cast;ring1
 · have r:S n=(S n).filter fun p=>¬ 1 ≤ p.1:=by
    ext ⟨k,x⟩;simp only[S,mem_filter];refine⟨fun h=>⟨h,fun h1 => ?_⟩,fun h=>h.1⟩
    have:=Nat.mul_le_mul_left d h1;have:=h.2;omega
   rw[ad hd,sub_zero,<-q,<-r]
private lemma fE :
   mk (fun n => (poincareSeq n : ℚ)) * (1 - cr) * (1 - cr ^ 8) *
     (1 - cr ^ 12) * (1 - cr ^ 24) =
     1 + cr ^ 18 := by
 let l:Fin 2->ℕ:=fun e=>18*e.1
 let o:ℕ × Fin 2->ℕ:=fun p=>24*p.1+l p.2
 let q:ℕ × ℕ × Fin 2->ℕ:=fun p=>12*p.1+o p.2
 let R3:=fun m=>(univ:Finset (Fin 2)).filter fun x=>l x ≤ m
 let R2:=fun m=>(range (m+1) ×ˢ R3 m).filter fun x=>o x ≤ m
 let R1:=fun m=>(range (m+1) ×ˢ R2 m).filter fun x=>q x ≤ m
 have H:∀ m x,x∈R3 m↔l x ≤ m:=fun _ _=>by simp[R3]
 have J:∀ m x,x∈R2 m↔o x ≤ m:=fun _ ⟨_,_⟩=>by
   simp only[R2,o,mem_filter,mem_product,mem_range,H];omega
 have r:∀ m x,x∈R1 m↔q x ≤ m:=fun _ ⟨_,_,_⟩=>by
   simp only[R1,q,o,mem_filter,mem_product,mem_range,J];omega
 let S1:=fun m=>(range (m+1) ×ˢ R1 m).filter fun p=>8*p.1+q p.2=m
 have P:mk (fun n=>(poincareSeq n:ℚ))*(1-cr) =
     mk (fun m=>((S1 m).card:ℚ)):=by
   ext n;simpa only[pow_one] using (fe _ 1 n).trans (by
     rw[coeff_mk]
     have M:∀ A:Finset (ℕ × ℕ × ℕ × ℕ),(∀ t,t∈A↔t.1 < 2∧18*t.1+8*t.2.1+12*t.2.2.1 +
       24*t.2.2.2=n)->A.card=(S1 n).card:=fun A v =>
       card_bij (fun t ht=>(t.2.1,t.2.2.1,t.2.2.2,⟨t.1,((v t).mp ht).1⟩)) (fun t ht=>by
         simp only[v,S1,q,o,l,mem_filter,mem_product,mem_range,r] at ht ⊢; omega)
        (fun⟨_,_,_,_⟩ _ ⟨_,_,_,_⟩ _ h=>by
         simp only[cn,bS] at h;simp only[h])
        (fun⟨b,c,d,e⟩ hu=>⟨(e.1,b,c,d),by
         simp only[v,S1,q,o,l,mem_filter,mem_product,mem_range,
          r] at hu ⊢; exact⟨e.2,by omega⟩,rfl⟩)
     by_cases hn:1 ≤ n
     · have N:br (n-1)⊆br n:=fun t ht=>by
        rw[bm] at ht ⊢; omega
       rw[ai hn,dt,dt,<-Nat.cast_sub (card_le_card N),<-Finset.card_sdiff_of_subset N,
        M _ fun t=>by simp only[mem_sdiff,bm];omega]
     · rw[ad hn,sub_zero,dt,
        M _ fun t=>by simp only[bm];omega])
 have Q:(fun m=>(((R1 m).filter fun x=>q x=m).card:ℚ))=fun m=>(((range (m +
   1) ×ˢ R2 m).filter fun x=>12*x.1+o x.2=m).card:ℚ):=funext fun m=>by
     congr 2;ext ⟨c,d,e⟩
     simp only[R1,R2,R3,q,o,l,mem_filter,mem_product,mem_range,mem_univ,true_and];omega
 have e2:(fun m=>(((R2 m).filter fun x=>o x=m).card:ℚ))=fun m=>(((range (m +
   1) ×ˢ R3 m).filter fun x=>24*x.1+l x.2=m).card:ℚ):=funext fun m=>by
     congr 2;ext ⟨d,e⟩;simp only[R2,R3,o,l,mem_filter,mem_product,mem_range,mem_univ,true_and];omega
 rw[P,fD 8 (by omega) R1 q r,Q,fD 12 (by omega) R2 o J,e2,fD 24 (by omega) R3 l H]
 ext n;rw[coeff_mk,map_add,coeff_one,coeff_X_pow]
 let A:=(R3 n).filter fun x=>l x=n;change (A.card:ℚ)=_
 by_cases h0:n=0
 · subst h0;rw[show A = {0} by ext e;rcases bD e with rfl | rfl<;>simp[A,R3,l]];simp
 · by_cases h18:n=18
   · subst h18;rw[show A = {1} by ext e;rcases bD e with rfl | rfl<;>simp[A,R3,l]];simp
   · rw[show A = ∅ by ext e;rcases bD e with rfl | rfl<;>simp[A,R3,l,Ne.symm h0,Ne.symm h18]]
     simp[h0,h18]
private lemma gH : mk (fun n=>((cs n).card:ℚ)) *
     (1-cr^8)*(1-cr^24)=1 := by
 let c:ℕ->ℚ:=fun n=>if n % 24=0 then 1 else 0
 have q:mk (fun n=>((cs n).card:ℚ))*(1-cr^8)=mk c:=by
   ext n;rw[fe,coeff_mk,fd]
   by_cases h8:8 ≤ n
   · rw[ai h8,fd]
     by_cases o:8∣n
     · have hd':8∣n-8:=by rcases o with⟨k,rfl⟩;exact⟨k-1,by omega⟩
       rw[ai o,ai hd']
       by_cases h24:n % 24=0
       · have hq:n/24=(n-8)/24+1:=by omega
         simp only[c,ai h24,hq];push_cast;ring1
       · have hq:n/24=(n-8)/24:=by omega
         simp only[c,ad h24,hq];ring1
     · have hd':¬ 8∣n-8:=fun⟨k,hk⟩=>o ⟨k+1,by omega⟩
       have h24:n % 24≠0:=fun h=>o ⟨n/8,by omega⟩
       simp only[c,ad o,ad hd',ad h24,Nat.cast_zero,sub_zero]
   · rw[ad h8,sub_zero]
     by_cases hn0:n=0
     · subst hn0;simp[c]
     · have o:¬ 8∣n:=by omega
       have h24:n % 24≠0:=by omega
       simp only[c,ad o,ad h24,Nat.cast_zero]
 rw[q];ext n;rw[fe,coeff_one]
 by_cases h24:24 ≤ n
 · rw[ai h24,ad (by omega:n≠0)]
   have l:n % 24=0↔(n-24) % 24=0:=by omega
   by_cases hc:n % 24=0
   · simp only[c,ai hc,ai (l.mp hc),sub_self]
   · simp only[c,ad hc,ad (fun h=>hc (l.mpr h)),sub_self]
 · rw[ad h24,sub_zero]
   by_cases hn0:n=0
   · subst hn0;simp[c]
   · simp only[c,ad hn0,ad (by omega:n % 24≠0)]
private lemma gJ : mk (fun n=>(strictlyOddPoincareSeq n:ℚ)) *
   (1-cr)*(1-cr^8) *
   (1-cr^12)*(1-cr^24) =
   1+cr^18-(1-cr)*(1-cr^12) := by
 have h:mk (fun n=>(strictlyOddPoincareSeq n:ℚ))=mk (fun n=>(poincareSeq n:ℚ)) -
    mk (fun n=>((cs n).card:ℚ)):=by
  ext n;simp only[map_sub,coeff_mk,strictlyOddPoincareSeq];exact Nat.cast_sub (gG n)
 rw[h]
 have c:∀ (A zB u v w z:PowerSeries ℚ),(A-zB)*u*v*w*z=A*u*v*w*z-(zB*v*z)*(u*w) :=
  fun _ _ _ _ _ _=>by ring1
 rw[c,fE,gH,one_mul]
private lemma gK : Filter.Tendsto (fun n:ℕ=>(poincareSeq n:ℝ)/(n:ℝ)^3)
   Filter.atTop (nhds (1/6912)) := by
 let A (K:ℕ):=((range (K+1) ×ˢ range (K+1) ×ˢ range (K+1)).filter
   fun t:ℕ × ℕ × ℕ=>t.1+t.2.1+t.2.2 ≤ K)
 have v (K:ℕ):6*(A K).card=(K+1)*(K+2)*(K+3):=by
   have e:(A K).card=((range (K+1)).sigma fun a=>(range (K+1-a)).sigma fun b =>
      range (K+1-a-b)).card :=
    card_bij (fun t _=>⟨t.1,t.2.1,t.2.2⟩)
      (fun _ h=>by simp only[A,mem_filter,mem_product,mem_range,mem_sigma] at h ⊢; omega)
      (fun⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h=>by
       simp only[Sigma.mk.injEq,heq_eq_eq] at h;exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
      (fun⟨a,b,c⟩ h=>⟨(a,b,c),by
       simp only[A,mem_filter,mem_product,mem_range,mem_sigma] at h ⊢; omega,rfl⟩)
   simp only[e,card_sigma,card_range];rw[mul_sum]
   have p (m:ℕ):∑ b∈range (m+1),2*(m+1-b)=(m+1)*(m+2):=by
    induction m with
    | zero=>rfl
    | succ m ih =>
      rw[sum_range_succ'];simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub,ih];ring1
   have q (m:ℕ):∑ a∈range (m+1),6*∑ b∈range (m+1-a),(m+1-a-b) =
      (m+1)*(m+2)*(m+3):=by
    induction m with
    | zero=>rfl
    | succ m ih =>
      rw[sum_range_succ']
      simp only[Nat.sub_zero,Nat.succ_sub_succ_eq_sub,ih,
       show 6*∑ b∈range (m+2),(m+2-b)=3*∑ b∈range (m+2),2*(m+2-b) by
        simp only[mul_sum,<-mul_assoc];rfl,p (m+1)];ring1
   exact q K
 let l:=range 2 ×ˢ range 3 ×ˢ range 2
 have H:l.card=12:=by simp only[l,card_product,card_range]
 have o (n:ℕ) (hn:46 ≤ n):12*(A ((n-46)/24)).card ≤ poincareSeq n:=by
   rw[poincareSeq];conv_lhs=>rw[<-H,<-card_product]
   refine card_le_card_of_injOn
    (fun p=>(p.1.1,3*p.2.1+p.1.2.1,2*p.2.2.1+p.1.2.2,p.2.2.2))
    (fun⟨⟨_,_,_⟩,_,_,_⟩ hp=>by
      simp only[l,A,mem_coe,mem_product,mem_filter,mem_range] at hp ⊢; omega)
    (by
      rintro ⟨⟨_,a2,a3⟩,b1,b2,_⟩ hp ⟨⟨_,c2,c3⟩,d1,d2,_⟩ hq e
      simp only[l,A,mem_coe,mem_product,mem_filter,mem_range] at hp hq;simp only[Prod.mk.injEq] at e
      exact Prod.ext (Prod.ext e.1 (Prod.ext (show a2=c2 by omega) (show a3=c3 by omega)))
       (Prod.ext (show b1=d1 by omega) (Prod.ext (show b2=d2 by omega) e.2.2.2)))
 have r (n:ℕ):poincareSeq n ≤ 12*(A (n/24)).card:=by
   rw[poincareSeq];conv_rhs=>rw[<-H,<-card_product]
   refine card_le_card_of_injOn
    (fun t=>((t.1,t.2.1 % 3,t.2.2.1 % 2),(t.2.1/3,t.2.2.1/2,t.2.2.2)))
    (fun⟨_,_,_,_⟩ ht=>by
      simp only[l,A,mem_coe,mem_product,mem_filter,mem_range] at ht ⊢; omega)
    (by
      rintro ⟨_,a2,a3,_⟩ _ ⟨_,c2,c3,_⟩ _ e;simp only[Prod.mk.injEq] at e
      exact Prod.ext e.1.1 (Prod.ext (show a2=c2 by omega)
       (Prod.ext (show a3=c3 by omega) e.2.2.2)))
 have J (c:ℝ):Filter.Tendsto (fun n:ℕ=>2*(1/24+c/(n:ℝ))^3)
    Filter.atTop (nhds (1/6912)):=by
   have M:Filter.Tendsto (fun n:ℕ=>c*(1/(n:ℝ))) Filter.atTop (nhds (c*0)) :=
    tendsto_const_nhds.mul tendsto_one_div_atTop_nhds_zero_nat
   simp only[mul_one_div,mul_zero] at M;rw[show (1/6912:ℝ)=2*(1/24+0)^3 by norm_num1]
   exact tendsto_const_nhds.mul ((tendsto_const_nhds.add M).pow 3)
 have N (n:ℕ) (hn:(n:ℝ)≠0) (c:ℝ) :
    2*(1/24+c/(n:ℝ))^3*(n:ℝ)^3=2*((n:ℝ)/24+c)^3:=by
   rw[mul_assoc,<-mul_pow,add_mul,div_mul_cancel₀ _ hn,one_div_mul_eq_div]
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (J (-3)) (J 3)
   (Filter.eventually_atTop.mpr ⟨72,fun n hn => ?_⟩)
   (Filter.eventually_atTop.mpr ⟨1,fun n hn => ?_⟩)
 · have hn0:(0:ℝ) < n:=Nat.cast_pos.mpr (by omega)
   rw[le_div_iff₀ (pow_pos hn0 3),N n hn0.ne' (-3)]
   set K:=(n-46)/24
   have hK:(n:ℝ)/24 + -3 ≤ (K:ℝ)+1:=by
    have h1:((n-70:ℕ):ℝ) ≤ (24:ℕ)*(K:ℝ):=by exact_mod_cast (show n-70 ≤ 24*K by omega)
    rw[Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_ofNat] at h1;linarith only[h1]
   have h1:12*(((K:ℝ)+1)*(K+2)*(K+3)) ≤ 6*(poincareSeq n:ℝ):=by
    exact_mod_cast (show 12*((K+1)*(K+2)*(K+3)) ≤ 6*poincareSeq n by
      linarith only[o n (by omega),v K])
   have hk0:(0:ℝ) ≤ K:=Nat.cast_nonneg K
   have h2:((K:ℝ)+1)^3 ≤ ((K:ℝ)+1)*(K+2)*(K+3):=by
    linarith only[hk0,sq_nonneg (K:ℝ),mul_nonneg hk0 (sq_nonneg (K:ℝ))]
   have h3:((n:ℝ)/24 + -3)^3 ≤ ((K:ℝ)+1)^3 :=
    pow_le_pow_left₀ (by linarith only[show (72:ℝ) ≤ n from Nat.ofNat_le_cast.mpr hn]) hK 3
   linarith only[h1,h2,h3]
 · have hn0:(0:ℝ) < n:=Nat.cast_pos.mpr hn
   rw[div_le_iff₀ (pow_pos hn0 3),N n hn0.ne' 3]
   set K:=n/24
   have hK:(K:ℝ)+3 ≤ (n:ℝ)/24+3:=by
    have h1:(24:ℕ)*(K:ℝ) ≤ n:=by exact_mod_cast Nat.mul_div_le n 24
    rw[Nat.cast_ofNat] at h1;linarith only[h1]
   have h1:6*(poincareSeq n:ℝ) ≤ 12*(((K:ℝ)+1)*(K+2)*(K+3)):=by
    exact_mod_cast (show 6*poincareSeq n ≤ 12*((K+1)*(K+2)*(K+3)) by
      linarith only[r n,v K])
   have hk0:(0:ℝ) ≤ K:=Nat.cast_nonneg K
   have h2:((K:ℝ)+1)*(K+2)*(K+3) ≤ ((K:ℝ)+3)^3:=by
    linarith only[hk0,sq_nonneg (K:ℝ),mul_nonneg hk0 (sq_nonneg (K:ℝ))]
   have h3:((K:ℝ)+3)^3 ≤ ((n:ℝ)/24+3)^3 :=
    pow_le_pow_left₀ (by linarith only[hk0]) hK 3
   linarith only[h1,h2,h3]
end

theorem oeis_a097913_poincare_gf : PowerSeries.mk (fun n => (poincareSeq n : ℚ)) *
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 8) *
      (1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 24) =
      1 + PowerSeries.X ^ 18 ∧
    (∀ m : ℕ, poincareSeq (2 * m + 1) = poincareSeq (2 * m)) ∧
    Filter.Tendsto (fun n : ℕ => (poincareSeq n : ℝ) / (n : ℝ) ^ 3)
      Filter.atTop (nhds (1 / 6912)) :=
  ⟨fE, f_, gK⟩
section
open Complex Equiv Finset Matrix MvPolynomial Submodule
private abbrev U := MvPolynomial (Fin 4) ℂ
private noncomputable def aG (v : Fin 4 -> U) : U →ₐ[ℂ] U:=aeval v
private noncomputable def b_ : U →ₐ[ℂ] U:=aG ![X 0,X 1,C I*X 2,C I*X 3]
private noncomputable def db : U →ₐ[ℂ] U:=aG ![X 0,X 1,-X 2,-X 3]
private noncomputable def ch : U →ₐ[ℂ] U:=aG ![X 0,X 1,X 2,-X 3]
private noncomputable def cL : U →ₐ[ℂ] U:=aG ![X 0,X 2,X 1,X 3]
private noncomputable def dK : U →ₐ[ℂ] U:=aG ![X 0,X 1,X 3,X 2]
private noncomputable def ci : U →ₐ[ℂ] U:=let s:U:=C ((Real.sqrt 2:ℂ)⁻¹)
 aG ![s*(X 0+X 2),s*(X 1+X 3),s*(X 0-X 2),s*(X 1-X 3)]
private noncomputable def ca : U →ₐ[ℂ] U:=let h:U:=C (1/2:ℂ)
 aG ![h*(X 0+X 1+X 2+X 3),h*(X 0+X 1-X 2-X 3),h*(X 0-X 1+X 2-X 3),
  h*(X 0-X 1-X 2+X 3)]
private lemma gL {g : U →ₐ[ℂ] U} {p q : U} : g (p+q)=g p+g q:=map_add g p q
private lemma eM {g : U →ₐ[ℂ] U} {p : U} {n : ℕ} : g (p^n)=g p^n:=map_pow g p n
private lemma gM {g : U →ₐ[ℂ] U} : g 0=0:=map_zero g
private def dN (P : U) : Prop :=
 db P=P∧ch P=P∧cL P=P∧dK P=P∧ci P=P
private noncomputable def bf (d : ℕ) : Submodule ℂ U where
 carrier := {P | P.IsHomogeneous d∧dN P}
 zero_mem':=⟨isHomogeneous_zero (Fin 4) ℂ d,by
  simp only[dN,gM,and_self]⟩
 add_mem':=fun {P Q} hP hQ=>⟨hP.1.add hQ.1,
  by simp only[dN,gL,hP.2.1,hQ.2.1,hP.2.2.1,hQ.2.2.1,
    hP.2.2.2.1,hQ.2.2.2.1,hP.2.2.2.2.1,hQ.2.2.2.2.1,hP.2.2.2.2.2,hQ.2.2.2.2.2,
    and_self]⟩
 smul_mem':=fun c {P} hP=>⟨by
    rw[smul_eq_C_mul];simpa using (isHomogeneous_C (Fin 4) c).mul hP.1,
  by simp only[dN,AlgHom.map_smul_of_tower,hP.2.1,hP.2.2.1,
    hP.2.2.2.1,hP.2.2.2.2.1,hP.2.2.2.2.2,and_self]⟩
private lemma bx (v : Fin 4 -> U) (P : U) (x : Fin 4 -> ℂ) :
   eval x (aG v P) = eval (fun i => eval x (v i)) P :=
 by
 induction P using induction_on with
 | C c => simp [aG]
 | add p q hp hq => simp only [map_add, hp, hq]
 | mul_X p i hp =>
   rw [map_mul, map_mul, hp, map_mul, eval_X]; simp only [aG, aeval_X]
private lemma ga : ∀ (n:ℕ) (P:MvPolynomial (Fin n) ℂ),(∀ x:Fin n -> ℂ,eval x P=0) -> P=0
 | 0,P,h=>by
   rw[MvPolynomial.eq_C_of_isEmpty P]
   have h0:=h Fin.elim0;rw[MvPolynomial.eq_C_of_isEmpty P,eval_C] at h0;rw[h0,map_zero]
 | n+1,P,h=>by
   apply (finSuccEquiv ℂ n).injective
   rw[map_zero];refine Polynomial.ext fun k => ?_
   rw[Polynomial.coeff_zero]
   refine ga n _ fun y => ?_
   have hpol:Polynomial.map (eval y) (finSuccEquiv ℂ n P)=0:=Polynomial.funext fun t=>by
     rw[Polynomial.eval_zero,<-MvPolynomial.eval_eq_eval_mv_eval' y t P]
     exact h (Fin.cons t y)
   simpa only[Polynomial.coeff_map,Polynomial.coeff_zero] using
    Y (fun q:Polynomial ℂ=>q.coeff k) hpol
private lemma bz {P Q : U} (h : ∀ x : Fin 4 -> ℂ, eval x P = eval x Q) : P=Q :=
 sub_eq_zero.mp (ga 4 _ fun x=>by rw[map_sub,h x,sub_self])
private lemma eo : ((Real.sqrt 2:ℂ)⁻¹)^2=(1/2:ℂ) := by
 rw[inv_pow,<-ofReal_pow,Real.sq_sqrt (by norm_num1:(0:ℝ) ≤ 2),ofReal_ofNat];norm_num1
private lemma gN (i j : Fin 4) (hij : i ≠ j) (hi0 : i ≠ 0) (hj0 : j ≠ 0) :
  swap i j = swap 0 i * (swap 0 j * swap 0 i) :=
 Equiv.ext fun k => by
  change swap i j k = swap 0 i (swap 0 j (swap 0 i k))
  by_cases hk0 : k=0
  · subst hk0
    rw[Equiv.swap_apply_of_ne_of_ne hi0.symm hj0.symm,Equiv.swap_apply_left,
     Equiv.swap_apply_of_ne_of_ne hi0 hij,Equiv.swap_apply_right]
  · by_cases hki:k=i
    · subst hki
      rw[Equiv.swap_apply_left,Equiv.swap_apply_right,Equiv.swap_apply_left,
       Equiv.swap_apply_of_ne_of_ne hj0 (Ne.symm hij)]
    · by_cases hkj:k=j
      · subst hkj
        rw[Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne hk0 hki,Equiv.swap_apply_right,
         Equiv.swap_apply_left]
      · rw[Equiv.swap_apply_of_ne_of_ne hki hkj,Equiv.swap_apply_of_ne_of_ne hk0 hki,
         Equiv.swap_apply_of_ne_of_ne hk0 hkj,Equiv.swap_apply_of_ne_of_ne hk0 hki]
private lemma eN {α : Type} {a b : Fin 4 -> α} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
   (h2 : a 2 = b 2) (h3 : a 3 = b 3) : a=b:=funext fun
 | ⟨0,_⟩=>h0 | ⟨1,_⟩=>h1 | ⟨2,_⟩=>h2 | ⟨3,_⟩=>h3
private lemma gO {P : U} (c : ∀ x : Fin 4 -> ℂ, eval ![x 0, x 2, x 1, x 3] P = eval x P)
   (l : ∀ x : Fin 4 -> ℂ, eval ![x 0, x 1, x 3, x 2] P = eval x P)
   (pO : ∀ x : Fin 4 -> ℂ, eval ![x 2, x 1, x 0, x 3] P = eval x P)
   (σ : Perm (Fin 4)) : rename σ P=P := by
 have q:∀ (yT : Perm (Fin 4)) (y:(Fin 4->ℂ)->Fin 4->ℂ),(∀ x,
   (x ∘ yT : Fin 4->ℂ)=y x)->(∀ x,eval (y x) P=eval x P) ->
     rename yT P=P:=fun yT y J h=>bz fun x=>by
   rw[eval_rename,J x,h x]
 have r:=q (swap 0 1) (fun x=>![x 1,x 0,x 2,x 3]) (fun _=>eN rfl rfl rfl rfl)
   fun x=>(pO ![x 2,x 0,x 1,x 3]).trans ((c ![x 2,x 0,x 1,x 3]).symm.trans (pO x))
 have v:=q (swap 0 2) (fun x=>![x 2,x 1,x 0,x 3]) (fun _=>eN rfl rfl rfl rfl) pO
 have A:=q (swap 0 3) (fun x=>![x 3,x 1,x 2,x 0]) (fun _=>eN rfl rfl rfl rfl)
   fun x=>(pO ![x 2,x 1,x 3,x 0]).trans ((l ![x 2,x 1,x 3,x 0]).symm.trans (pO x))
 have o:∀ j:Fin 4,rename (swap 0 j) P=P:=fun j=>by
   rcases j with⟨_ | _ | _ | _ | j,M⟩;exacts[by simp,r,v,A,by omega]
 have H:∀ i j:Fin 4,rename (swap i j) P=P:=fun i j=>by
   by_cases hij:i=j
   · subst hij;simp
   by_cases hi0:i=0
   · subst hi0;exact o j
   by_cases hj0:j=0
   · subst hj0;rw[Equiv.swap_comm];exact o i
   rw[gN i j hij hi0 hj0,Perm.mul_def,Perm.mul_def,coe_trans,coe_trans,<-rename_rename,
    <-rename_rename,o i,o j,o i]
 induction σ using Perm.swap_induction_on with
 | one=>simp
 | swap_mul _ a b _ ih =>
   rw[Perm.mul_def,coe_trans,<-rename_rename,ih,H a b]
private lemma aO {x : Fin 4 -> ℂ} {p q : U} : eval x (p+q)=eval x p+eval x q :=
 map_add _ _ _
private lemma a_ {x : Fin 4 -> ℂ} {p q : U} : eval x (p-q)=eval x p-eval x q :=
 map_sub _ _ _
private lemma ar {x : Fin 4 -> ℂ} {p q : U} : eval x (p*q)=eval x p*eval x q :=
 map_mul _ _ _
private lemma aP {x : Fin 4 -> ℂ} {p : U} {n : ℕ} : eval x (p^n)=eval x p^n :=
 map_pow _ _ _
private lemma eO {x : Fin 4 -> ℂ} {p : U} : eval x (-p) = -eval x p:=map_neg _ _
private lemma dO {x : Fin 4 -> ℂ} : eval x (0:U)=0:=map_zero _
private lemma aA {x : Fin 4 -> ℂ} {r : ℂ} : eval x (C r:U)=r:=eval_C r
private lemma be {x : Fin 4 -> ℂ} {i : Fin 4} : eval x (X i:U)=x i:=eval_X i
private lemma eP {ι : Type*} {x : Fin 4 -> ℂ} {s : Finset ι} {f : ι -> U} :
  eval x (∑ i ∈ s, f i) = ∑ i ∈ s, eval x (f i) := map_sum _ _ _
private lemma d5 (p : Fin 4 -> ℂ) (j : Fin 4) :
    (∀ a b : U, eval p (pderiv j (a + b)) = eval p (pderiv j a) + eval p (pderiv j b)) ∧
    (∀ a b : U, eval p (pderiv j (a - b)) = eval p (pderiv j a) - eval p (pderiv j b)) ∧
    (∀ a b : U, eval p (pderiv j (a * b)) =
      eval p a * eval p (pderiv j b) + eval p b * eval p (pderiv j a)) ∧
    (∀ (a : U) (n : ℕ), eval p (pderiv j (a ^ n)) =
      n * eval p a ^ (n - 1) * eval p (pderiv j a)) ∧
    (∀ r : ℂ, eval p (pderiv j (C r)) = 0) ∧
    (∀ i : Fin 4, eval p (pderiv j (X i)) = if j = i then 1 else 0) :=
  ⟨fun _ _ => by rw [map_add, aO], fun _ _ => by rw [map_sub, a_],
   fun _ _ => by rw [Derivation.leibniz, aO, smul_eq_mul, smul_eq_mul, ar, ar],
   fun _ _ => by
     rw [Derivation.leibniz_pow, nsmul_eq_mul, ar, smul_eq_mul, ar, map_natCast, aP, mul_assoc],
   fun _ => by rw [pderiv_C, dO],
   fun i => by
     rw [pderiv_X, Pi.single_apply]; by_cases h : j=i
     · rw[ai h.symm,ai h];exact map_one (eval p)
     · rw[ad (Ne.symm h),ad h];exact dO⟩
private lemma bT (x : Fin 4 -> ℂ) :
  (fun i : Fin 4 => eval x (![X 0, X 1, C Complex.I * X 2, C Complex.I * X 3] i)) =
   ![x 0, x 1, Complex.I * x 2, Complex.I * x 3] ∧
  (fun i : Fin 4 => eval x (![X 0, X 1, X 2, -X 3] i)) = ![x 0, x 1, x 2, -x 3] ∧
  (fun i : Fin 4 => eval x (![X 0, X 2, X 1, X 3] i)) = ![x 0, x 2, x 1, x 3] ∧
  (fun i : Fin 4 => eval x (![X 0, X 1, X 3, X 2] i)) = ![x 0, x 1, x 3, x 2] ∧
  (∀ s : ℂ, (fun i : Fin 4 => eval x (![C s * (X 0 + X 2), C s * (X 1 + X 3),
   C s * (X 0 - X 2), C s * (X 1 - X 3)] i)) =
   ![s * (x 0 + x 2), s * (x 1 + x 3), s * (x 0 - x 2), s * (x 1 - x 3)]) ∧
  (fun i : Fin 4 => eval x (ca (X i))) =
   ![(1 / 2 : ℂ) * (x 0 + x 1 + x 2 + x 3), (1 / 2 : ℂ) * (x 0 + x 1 - x 2 - x 3),
     (1 / 2 : ℂ) * (x 0 - x 1 + x 2 - x 3), (1 / 2 : ℂ) * (x 0 - x 1 - x 2 + x 3)] := by
 have m (c:ℂ) (k:Fin 4):eval x (C c*X k)=c*x k:=by rw[ar,aA,be]
 have p (s:ℂ) (j k:Fin 4):eval x (C s*(X j+X k))=s*(x j+x k):=by rw[ar,aA,aO,be,be]
 have q (s:ℂ) (j k:Fin 4):eval x (C s*(X j-X k))=s*(x j-x k):=by rw[ar,aA,a_,be,be]
 have n (k:Fin 4):eval x (-X k) = -x k:=by rw[eO,be]
 refine⟨funext fun | 0=>eval_X 0 | 1=>eval_X 1 | 2=>m _ 2 | 3=>m _ 3,
  funext fun | 0=>eval_X 0 | 1=>eval_X 1 | 2=>eval_X 2 | 3=>n 3,
  funext fun | 0=>eval_X 0 | 1=>eval_X 2 | 2=>eval_X 1 | 3=>eval_X 3,
  funext fun | 0=>eval_X 0 | 1=>eval_X 1 | 2=>eval_X 3 | 3=>eval_X 2,
  fun s=>funext fun | 0=>p s 0 2 | 1=>p s 1 3 | 2=>q s 0 2 | 3=>q s 1 3,
  funext fun
   | 0=>by simp only[ca,aG,aeval_X,aB,ar,aO,aA,be]
   | 1=>by simp only[ca,aG,aeval_X,aH,aB,map_mul,map_add,map_sub,eval_C,eval_X]
   | 2=>by
     rw[ca,aG,aeval_X]
     change eval x (C (1/2:ℂ)*(X 0-X 1+X 2-X 3))=_;simp only[ar,aO,a_,aA,be];rfl
   | 3=>by
     rw[ca,aG,aeval_X]
     change eval x (C (1/2:ℂ)*(X 0-X 1-X 2+X 3))=_
     simp only[ar,aO,a_,aA,be];rfl⟩
private lemma gP {P : U} (i : Fin 4)
   (v0 : ∀ x, eval ![-x 0, x 1, x 2, x 3] P = eval x P)
   (v1 : ∀ x, eval ![x 0, -x 1, x 2, x 3] P = eval x P)
   (v2 : ∀ x, eval ![x 0, x 1, -x 2, x 3] P = eval x P)
   (v3 : ∀ x, eval ![x 0, x 1, x 2, -x 3] P = eval x P) :
   aG (Function.update X i (-X i)) P = P := bz fun x => by
 have hg : (fun j=>eval x (Function.update (X:Fin 4->U) i (-X i) j)) =
     Function.update x i (-x i):=funext fun j=>by
   by_cases h:j=i
   · rw[h,Function.update_self,Function.update_self,eO,be]
   · rw[Function.update_of_ne h,Function.update_of_ne h,eval_X]
 have u:∀ {a:Fin 4} (hi:i=a) (y:Fin 4->ℂ),
     (a=0->y 0 = -x 0)∧(a≠0->y 0=x 0) ->
     (a=1->y 1 = -x 1)∧(a≠1->y 1=x 1) ->
     (a=2->y 2 = -x 2)∧(a≠2->y 2=x 2) ->
     (a=3->y 3 = -x 3)∧(a≠3->y 3=x 3) ->
     Function.update x i (-x i)=y:=fun {a} hi y h0 h1 h2 h3=>by
   cases hi
   have f:∀ (k:Fin 4),((i=k->y k = -x k)∧(i≠k->y k=x k)) ->
       Function.update x i (-x i) k=y k:=fun k hk=>by
     by_cases h:k=i
     · cases h;rw[Function.update_self,hk.1 rfl]
     · rw[Function.update_of_ne h,hk.2 (Ne.symm h)]
   exact eN (f 0 h0) (f 1 h1) (f 2 h2) (f 3 h3)
 have q:∀ {a k:Fin 4},a≠k->(a=k->x k = -x k)∧(a≠k->x k=x k) :=
   fun h=>⟨fun he=>absurd he h,fun _=>rfl⟩
 rw[bx,hg]
 rcases (by omega:i=0∨i=1∨i=2∨i=3) with h | h | h | h
 · rw[u h ![-x 0,x 1,x 2,x 3] ⟨fun _=>rfl,fun n=>absurd rfl n⟩
     (q (by omega)) (q (by omega)) (q (by omega))];exact v0 x
 · rw[u h ![x 0,-x 1,x 2,x 3] (q (by omega))
     ⟨fun _=>rfl,fun n=>absurd rfl n⟩ (q (by omega)) (q (by omega))];exact v1 x
 · rw[u h ![x 0,x 1,-x 2,x 3] (q (by omega)) (q (by omega))
     ⟨fun _=>rfl,fun n=>absurd rfl n⟩ (q (by omega))];exact v2 x
 · rw[u h ![x 0,x 1,x 2,-x 3] (q (by omega)) (q (by omega))
     (q (by omega)) ⟨fun _=>rfl,fun n=>absurd rfl n⟩];exact v3 x
private lemma gQ {P : U} (l : dN P) :
  (∀ i : Fin 4, aG (Function.update X i (-X i)) P = P) ∧
  (∀ σ : Perm (Fin 4), rename σ P = P) := by
 rcases l with⟨_,A,Q,ab,am⟩
 have r:∀ x:Fin 4->ℂ,eval ![x 0,x 1,x 2,x 3] P=eval x P :=
  fun x=>Y (fun u=>eval u P) (eN rfl rfl rfl rfl)
 have H:∀ (L:U →ₐ[ℂ] U),L P=P->∀ (g:ℂ->ℂ->ℂ->ℂ->Fin 4->ℂ)
   (f:Fin 4->U),L=aG f ->
   (∀ a b c d i,g a b c d i=eval ![a,b,c,d] (f i)) ->
   ∀ a b c d,eval (g a b c d) P=eval ![a,b,c,d] P:=fun L hL g f a0 hg a b c d=>by
  have h:=Y (eval ![a,b,c,d]) hL;rw[a0,bx] at h
  exact (Y (fun u=>eval u P) (funext (hg a b c d))).trans h
 have ht:=H ch A (fun a b c d=>![a,b,c,-d]) _ rfl fun a b c d i =>
  (congrFun (bT ![a,b,c,d]).2.1 i).symm
 have M:=H cL Q (fun a b c d=>![a,c,b,d]) _ rfl fun a b c d i =>
  (congrFun (bT ![a,b,c,d]).2.2.1 i).symm
 have N:=H dK ab (fun a b c d=>![a,b,d,c]) _ rfl fun a b c d i =>
  (congrFun (bT ![a,b,c,d]).2.2.2.1 i).symm
 let o:ℂ:=(Real.sqrt 2:ℂ)⁻¹
 have q:o*o=1/2:=by simpa only[o,sq] using eo
 have hj:=H ci am
  (fun a b c d=>![o*(a+c),o*(b+d),o*(a-c),o*(b-d)]) _ rfl
  fun a b c d i=>(congrFun ((bT ![a,b,c,d]).2.2.2.2.1 o) i).symm
 have J:∀ a b c d,eval ![a,b,-c,d] P=eval ![a,b,c,d] P :=
  fun a b c d=>(N a b (-c) d).symm.trans ((ht a b d c).trans (N a b c d))
 have vB:∀ a b c d,eval ![a,-b,c,d] P=eval ![a,b,c,d] P :=
  fun a b c d=>(M a (-b) c d).symm.trans ((J a c b d).trans (M a b c d))
 have v:∀ a b c d,eval ![c,b,a,d] P=eval ![a,b,c,d] P:=fun a b c d=>by
  have hz:(![c,b,a,d]:Fin 4->ℂ) =
    ![o*(o*(a+c) + -(o*(a-c))),o*(o*(b+d)+o*(b-d)),o*(o*(a+c) - -(o*(a-c))),o*(o*(b+d)-o*(b-d))] :=
   have e4:∀ (u0 u1 u2 u3 w0 w1 w2 w3:ℂ),u0=w0->u1=w1->u2=w2->u3=w3 ->
      (![u0,u1,u2,u3]:Fin 4->ℂ)=![w0,w1,w2,w3] :=
    fun _ _ _ _ _ _ _ _ e0 e1 e2 e3=>by rw[e0,e1,e2,e3]
   e4 _ _ _ _ _ _ _ _ (by linear_combination 2*c*q.symm)
    (by linear_combination 2*b*q.symm) (by linear_combination 2*a*q.symm)
    (by linear_combination 2*d*q.symm)
  rw[hz,hj];exact (J _ _ _ _).trans (hj a b c d)
 have vA:∀ a b c d,eval ![-a,b,c,d] P=eval ![a,b,c,d] P :=
  fun a b c d=>(v (-a) b c d).symm.trans ((J c b a d).trans (v a b c d))
 exact⟨fun i=>gP i (fun x=>(vA _ _ _ _).trans (r x)) (fun x=>(vB _ _ _ _).trans (r x))
   (fun x=>(J _ _ _ _).trans (r x)) (fun x=>(ht _ _ _ _).trans (r x)),
  gO (fun x=>(M _ _ _ _).trans (r x)) (fun x=>(N _ _ _ _).trans (r x))
   (fun x=>(v _ _ _ _).trans (r x))⟩
private lemma gb {P : U} (c : dN P) : (∀ i:Fin 4,
    aG (Function.update X i (-X i)) P=P) ∧
  (∀ σ : Perm (Fin 4),rename σ P=P) ∧
  ca P=P := by
 rcases gQ c with⟨sG,pM⟩;refine⟨sG,pM,bz fun x => ?_⟩;rcases c with⟨_,_,H,_,J⟩
 let l:ℂ:=(Real.sqrt 2:ℂ)⁻¹
 have o:l*l=1/2:=by simpa only[l,sq] using eo
 have q:∀ u:Fin 4->ℂ,eval ![u 0,u 2,u 1,u 3] P=eval u P:=fun u=>by
  have h:=Y (eval u) H;rw[cL,bx] at h;exact (Y (fun f=>eval f P) (bT u).2.2.1.symm).trans h
 have M:∀ u:Fin 4->ℂ,eval ![l*(u 0+u 2),l*(u 1+u 3),
     l*(u 0-u 2),l*(u 1-u 3)] P=eval u P:=fun u=>by
  have h:=Y (eval u) J;rw[ci,bx] at h;exact (Y (fun f=>eval f P) ((bT u).2.2.2.2.1 l).symm).trans h
 rw[ca,bx]
 let y:Fin 4->ℂ:=![l*(x 0+x 1),l*(x 2+x 3),l*(x 0-x 1),l*(x 2-x 3)]
 have N:(fun i:Fin 4=>eval x (![C (1/2:ℂ)*(X 0+X 1+X 2+X 3),
  C (1/2:ℂ)*(X 0+X 1-X 2-X 3),C (1/2:ℂ)*(X 0-X 1+X 2-X 3),
  C (1/2:ℂ)*(X 0-X 1-X 2+X 3)] i)) =
    ![l*(y 0+y 1),l*(y 0-y 1),l*(y 2+y 3),l*(y 2-y 3)]:=by
  ext i;have Q:y 0=l*(x 0+x 1):=rfl;have r:y 1=l*(x 2+x 3):=rfl
  have v:y 2=l*(x 0-x 1):=rfl;have A:y 3=l*(x 2-x 3):=rfl
  fin_cases i<;>simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,
    aB,aH,Matrix.cons_val,ar,aO,a_,
    be,aA,Q,r,v,A]
  · linear_combination (x 0+x 1+x 2+x 3)*o.symm
  · linear_combination (x 0+x 1-x 2-x 3)*o.symm
  · linear_combination (x 0-x 1+x 2-x 3)*o.symm
  · linear_combination (x 0-x 1-x 2+x 3)*o.symm
 exact (Y (fun f=>eval f P) N).trans
  ((q ![l*(y 0+y 1),l*(y 2+y 3),l*(y 0-y 1),l*(y 2-y 3)]).trans
    ((M ![y 0,y 2,y 1,y 3]).trans ((q y).trans ((M ![x 0,x 2,x 1,x 3]).trans (q x)))))
private noncomputable def ap (k : ℕ) : U:=aG (fun i=>X i^2) (esymm (Fin 4) ℂ k)
private noncomputable def ac : U:=ap 1
private noncomputable def aF : U:=ap 1^2-C 4*ap 2
private noncomputable def al : U:=ap 1^3-C 8*ap 1*ap 2+C 48*ap 3
private noncomputable def bE : U:=aF^2+C 192*ap 4
private noncomputable def an : U:=C (1/2:ℂ)*ac^4+bE -
  C (1/2:ℂ)*ac*al
private noncomputable def az : U:=aF*(aF^2-C 576*ap 4) +
  C (1/16:ℂ)*ac^6 -
  C (3/4:ℂ)*ac^2*bE -
  C (9/8:ℂ)*ac^3*al -
  C (3/16:ℂ)*al^2
private noncomputable def aK : Fin 4->U:=![ac,al,an,az]
private lemma bU {c : ℂ} {d : ℕ} {p : U} (h : p.IsHomogeneous d) :
  (C c * p).IsHomogeneous d := by
 simpa only[zero_add] using (isHomogeneous_C (Fin 4) c).mul h
private lemma cW :
  (∀ x : Fin 4 -> ℂ, eval x (ap 1) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) ∧
  (∀ x : Fin 4 -> ℂ, eval x (ap 2) = x 0 ^ 2 * x 1 ^ 2 + x 0 ^ 2 * x 2 ^ 2 + x 0 ^ 2 * x 3 ^ 2 +
    x 1 ^ 2 * x 2 ^ 2 + x 1 ^ 2 * x 3 ^ 2 + x 2 ^ 2 * x 3 ^ 2) ∧
  (∀ x : Fin 4 -> ℂ, eval x (ap 3) = x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 + x 0 ^ 2 * x 1 ^ 2 * x 3 ^ 2 +
    x 0 ^ 2 * x 2 ^ 2 * x 3 ^ 2 + x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2) ∧
  (∀ x : Fin 4 -> ℂ, eval x (ap 4) = x 0 ^ 2 * x 1 ^ 2 * x 2 ^ 2 * x 3 ^ 2) := by
 have q (x:Fin 4->ℂ) (k:ℕ) :
    eval x (ap k)=∑ s∈(univ:Finset (Fin 4)).powersetCard k,∏ i∈s,x i^2:=by
  simp only[ap,aG,esymm_eq_sum_monomial,map_sum,aeval_monomial,map_one,one_mul,Finsupp.prod_pow,
   map_prod,map_pow,eval_X]
  refine ag rfl fun s _=>(prod_subset (subset_univ s) fun i _ hi => ?_).symm.trans
    (prod_congr rfl fun i hi => ?_)
  · simp only[Finsupp.finsetSum_apply,sum_eq_zero fun j hj =>
     Finsupp.single_eq_of_ne' (fun e:j=i=>hi (e▸hj)),pow_zero]
  · rw[Finsupp.finsetSum_apply,sum_eq_single i (fun j _ hj=>Finsupp.single_eq_of_ne' hj)
     (fun h=>absurd hi h),Finsupp.single_eq_same,pow_one]
 have c (x:Fin 4->ℂ) (k:ℕ) (hk:k ≤ 4):eval x (ap k) =
    ((aX+aV (x 0^2))*(aX+aV (x 1^2))*(aX+aV (x 2^2)) *
     (aX+aV (x 3^2))).coeff (4-k):=by
  have o:=Y (fun p:Polynomial ℂ=>p.coeff (4-k))
    (Finset.prod_add (fun _:Fin 4=>aX) (fun i=>aV (x i^2)) univ)
  rw[Fin.prod_univ_four] at o
  have r (t:Finset (Fin 4)):((∏ _ ∈ t,aX)*∏ i∈univ \ t,aV (x i^2)).coeff (4-k) =
     if t.card=4-k then ∏ i∈univ \ t,x i^2 else 0:=by
    simp only[prod_const,<-map_prod,mul_comm (aX^_),Polynomial.coeff_C_mul,
     Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero,eq_comm (a:=4-k)]
  simp only[o,Polynomial.finsetSum_coeff,r,<-sum_filter,
    show univ.powerset.filter (fun t:Finset (Fin 4)=>t.card=4-k) =
     powersetCard (4-k) univ from ext fun _=>by
      simp only[mem_filter,mem_powerset,mem_powersetCard],q]
  exact sum_bij (fun s _=>univ \ s)
    (fun s v=>mem_powersetCard.mpr ⟨subset_univ _,by
     rw[card_sdiff_of_subset (subset_univ _),card_univ,c9,(mem_powersetCard.mp v).2]⟩)
    (fun a _ b _ e=>by
     rw[<-Finset.sdiff_sdiff_eq_self (subset_univ a),e,Finset.sdiff_sdiff_eq_self (subset_univ b)])
    (fun t A=>⟨univ \ t,mem_powersetCard.mpr ⟨subset_univ _,by
     rw[card_sdiff_of_subset (subset_univ _),card_univ,c9,(mem_powersetCard.mp A).2]
     omega⟩,Finset.sdiff_sdiff_eq_self (subset_univ t)⟩)
    fun s _=>prod_congr (Finset.sdiff_sdiff_eq_self (subset_univ s)).symm fun _ _=>rfl
 have l (a b d e:ℂ) (m:ℕ) :
    ((aX+aV a)*(aX+aV b)*(aX+aV d)*(aX+aV e)).coeff m =
    (if m=4 then 1 else 0)+(if m=3 then a+b+d+e else 0) +
     (if m=2 then a*b+a*d+a*e+b*d+b*e+d*e else 0) +
     (if m=1 then a*b*d+a*b*e+a*d*e+b*d*e else 0) +
     (if m=0 then a*b*d*e else 0):=by
  rw[show (aX+aV a)*(aX+aV b)*(aX+aV d)*(aX+aV e) =
    aV 1*aX^4+aV (a+b+d+e)*aX^3 +aV (a*b+a*d+a*e+b*d+b*e+d*e)*aX^2 +
     aV (a*b*d+a*b*e+a*d*e+b*d*e)*aX^1 +
     aV (a*b*d*e)*aX^0 by simp only[map_one,map_add,map_mul];ring1]
  simp only[Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,mul_one,
   mul_zero]
 exact⟨fun x=>by rw[c x 1 (by omega),l];norm_num1;simp only[↓reduceIte,add_zero,zero_add],
  fun x=>by rw[c x 2 (by omega),l];norm_num1;simp only[↓reduceIte,add_zero,zero_add],
  fun x=>by rw[c x 3 (by omega),l];norm_num1;simp only[↓reduceIte,add_zero,zero_add],
  fun x=>by rw[c x 4 (by omega),l];norm_num1;simp only[↓reduceIte,zero_add]⟩
private lemma dn {ι : Type} {d : ℕ} (s : Finset ι) (f : ι -> U)
   (c : ∀ i ∈ s, (f i).IsHomogeneous d) : (∑ i∈s,f i).IsHomogeneous d := by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using isHomogeneous_zero (Fin 4) ℂ d
 | insert a t hat ih =>
   rw[sum_insert hat]
   exact (c a (Finset.mem_insert_self a t)).add fun m h =>
    ih (fun i l=>c i (Finset.mem_insert_of_mem l)) h
private lemma gR : (ap 1).IsHomogeneous 2∧(ap 2).IsHomogeneous 4 ∧
  (ap 3).IsHomogeneous 6∧(ap 4).IsHomogeneous 8 := by
 rcases cW with⟨r,v,A,H⟩
 have c:∀ i:Fin 4,((X i:U)^2).IsHomogeneous 2:=fun i=>(isHomogeneous_X ℂ i).pow 2
 have h:ap 1=X 0^2+X 1^2+X 2^2+X 3^2:=bz fun x=>by simp[r]
 have l:ap 2=X 0^2*X 1^2+X 0^2*X 2^2+X 0^2*X 3^2 +X 1^2*X 2^2+X 1^2*X 3^2+X 2^2*X 3^2 :=
  bz fun x=>by simp[v]
 have o:ap 3=X 0^2*X 1^2*X 2^2+X 0^2*X 1^2*X 3^2 +X 0^2*X 2^2*X 3^2+X 1^2*X 2^2*X 3^2 :=
  bz fun x=>by simp[A]
 have q:ap 4=X 0^2*X 1^2*X 2^2*X 3^2:=bz fun x=>by simp[H]
 refine⟨h▸(((c 0).add (c 1)).add (c 2)).add (c 3),
  l▸((((((c 0).mul (c 1)).add ((c 0).mul (c 2))).add ((c 0).mul (c 3))).add
   ((c 1).mul (c 2))).add ((c 1).mul (c 3))).add ((c 2).mul (c 3)),
  o▸(((((c 0).mul (c 1)).mul (c 2)).add (((c 0).mul (c 1)).mul (c 3))).add
   (((c 0).mul (c 2)).mul (c 3))).add (((c 1).mul (c 2)).mul (c 3)),
  q▸(((c 0).mul (c 1)).mul (c 2)).mul (c 3)⟩
private lemma cM : ac.IsHomogeneous 2∧al.IsHomogeneous 6 ∧
  an.IsHomogeneous 8∧az.IsHomogeneous 12 := by
 rcases gR with⟨c,q,J,r⟩;have v:aF.IsHomogeneous 4:=(c.pow 2).sub (bU q)
 have h:al.IsHomogeneous 6 :=((c.pow 3).sub ((bU c).mul q)).add (bU J)
 have l:bE.IsHomogeneous 8:=(v.pow 2).add (bU r)
 have A:an.IsHomogeneous 8 :=((bU (c.pow 4)).add l).sub ((bU c).mul h)
 have o:(aF*(aF^2-C 576*ap 4)).IsHomogeneous 12 :=v.mul ((v.pow 2).sub (bU r))
 have H:az.IsHomogeneous 12 :=
  (((o.add (bU (c.pow 6))).sub ((bU (c.pow 2)).mul l)).sub
   ((bU (c.pow 3)).mul h)).sub (bU (h.pow 2))
 exact⟨c,h,A,H⟩
private lemma d6 (x : Fin 4 -> ℂ) (E1 E2 E3 E4 : ℂ)
  (c : eval x (ap 1) = E1) (h : eval x (ap 2) = E2)
  (o : eval x (ap 3) = E3) (l : eval x (ap 4) = E4) :
  let u := E1 ^ 2 - 4 * E2; let w6 := E1 ^ 3 - 8 * E1 * E2 + 48 * E3
  let w8 := u ^ 2 + 192 * E4
  eval x ac = E1 ∧ eval x al = w6 ∧
  eval x an = (1 / 2 : ℂ) * E1 ^ 4 + w8 - (1 / 2 : ℂ) * E1 * w6 ∧
  eval x az = u * (u ^ 2 - 576 * E4) + (1 / 16 : ℂ) * E1 ^ 6 - (3 / 4 : ℂ) * E1 ^ 2 * w8 -
    (9 / 8 : ℂ) * E1 ^ 3 * w6 - (3 / 16 : ℂ) * w6 ^ 2 := by
 have v:eval x aF=E1^2-4*E2:=by simp only[aF,a_,ar,aP,aA,c,h]
 have q:eval x al=E1^3-8*E1*E2+48*E3:=by simp only[al,aO,a_,ar,aP,aA,c,h,o]
 have r:eval x bE=(E1^2-4*E2)^2+192*E4:=by simp only[bE,aO,ar,aP,aA,v,l]
 exact⟨c,q,
  by simp only[an,ac,aO,a_,ar,aP,aA,c,r,q],
  by simp only[az,ac,aO,a_,ar,aP,aA,v,c,r,q,l]⟩
private lemma gc (x : Fin 4 -> ℂ) :
  let s0 := x 0 ^ 2; let s1 := x 1 ^ 2; let s2 := x 2 ^ 2; let s3 := x 3 ^ 2
  let E1 := s0 + s1 + s2 + s3
  let E2 := s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3
  let E3 := s0 * s1 * s2 + s0 * s1 * s3 + s0 * s2 * s3 + s1 * s2 * s3
  let E4 := s0 * s1 * s2 * s3
  let u := E1 ^ 2 - 4 * E2; let w6 := E1 ^ 3 - 8 * E1 * E2 + 48 * E3
  let w8 := u ^ 2 + 192 * E4
  eval x ac = E1 ∧ eval x al = w6 ∧
  eval x an = (1 / 2 : ℂ) * E1 ^ 4 + w8 - (1 / 2 : ℂ) * E1 * w6 ∧
  eval x az = u * (u ^ 2 - 576 * E4) + (1 / 16 : ℂ) * E1 ^ 6 - (3 / 4 : ℂ) * E1 ^ 2 * w8 -
   (9 / 8 : ℂ) * E1 ^ 3 * w6 - (3 / 16 : ℂ) * w6 ^ 2 := by
 rcases cW with⟨c,h,l,o⟩;exact d6 x _ _ _ _ (c x) (h x) (l x) (o x)
private lemma fF (p q r s : ℂ) :
  let u1 := (p - q) ^ 2 - r - s; let u2 := r + s - 2 * p * q
  let W := p ^ 3 - 5 * p ^ 2 * q - 5 * p * q ^ 2 + q ^ 3 +
   (10 * q - 2 * p) * r + (10 * p - 2 * q) * s
  let e4a := r * s / 16; let e4b := (p ^ 2 - r) * (q ^ 2 - s) / 16
  let w8a := u1 ^ 2 + 192 * e4a; let w8b := u2 ^ 2 + 192 * e4b
  (1 / 2 : ℂ) * (p + q) ^ 4 + w8a - (1 / 2 : ℂ) * (p + q) * W =
   (1 / 2 : ℂ) * (p + q) ^ 4 + w8b - (1 / 2 : ℂ) * (p + q) * (-W) ∧
  u1 * (u1 ^ 2 - 576 * e4a) + (1 / 16 : ℂ) * (p + q) ^ 6 - (3 / 4 : ℂ) * (p + q) ^ 2 * w8a -
   (9 / 8 : ℂ) * (p + q) ^ 3 * W - (3 / 16 : ℂ) * W ^ 2 =
  -(u2 * (u2 ^ 2 - 576 * e4b) + (1 / 16 : ℂ) * (p + q) ^ 6 - (3 / 4 : ℂ) * (p + q) ^ 2 * w8b -
   (9 / 8 : ℂ) * (p + q) ^ 3 * (-W) - (3 / 16 : ℂ) * (-W) ^ 2) := by
 refine⟨by ring1,?_⟩
 have c:((p-q)^2-r-s)^2+192*(r*s/16) =(r+s-2*p*q)^2+192*((p^2-r)*(q^2-s)/16) +
   (p+q)*(p^3-5*p^2*q-5*p*q^2+q^3 +
    (10*q-2*p)*r+(10*p-2*q)*s):=by ring1
 rw[c];ring1
private lemma gS (p q r s : ℂ) :
    let h (Q : ℂ) :=
      let e1 := p + Q; let e2 := r + s + p * Q; let e3 := s * p + r * Q
      let u := e1 ^ 2 - 4 * e2; let w6 := e1 ^ 3 - 8 * e1 * e2 + 48 * e3
      let w8 := u ^ 2 + 192 * (r * s)
      ((1 / 2 : ℂ) * e1 ^ 4 + w8 - (1 / 2 : ℂ) * e1 * w6,
       u * (u ^ 2 - 576 * (r * s)) + (1 / 16 : ℂ) * e1 ^ 6 - (3 / 4 : ℂ) * e1 ^ 2 * w8 -
         (9 / 8 : ℂ) * e1 ^ 3 * w6 - (3 / 16 : ℂ) * w6 ^ 2)
    (h (-q)).1 = (h q).1 ∧ (h (-q)).2 = (h q).2 := ⟨by ring1, by ring1⟩
private lemma dp (z : Fin 4 -> ℂ) :
  eval z (ap 1) = z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ∧
  eval z (ap 2) = (z 0 ^ 2 + z 1 ^ 2) * (z 2 ^ 2 + z 3 ^ 2) +
   z 0 ^ 2 * z 1 ^ 2 + z 2 ^ 2 * z 3 ^ 2 ∧
  eval z (ap 3) = (z 0 ^ 2 + z 1 ^ 2) * (z 2 ^ 2 * z 3 ^ 2) +
   (z 2 ^ 2 + z 3 ^ 2) * (z 0 ^ 2 * z 1 ^ 2) ∧
  eval z (ap 4) = (z 0 * z 1 * z 2 * z 3) ^ 2 := by
 rcases cW with⟨c,h,l,o⟩;exact⟨c z,by rw[h];ring1,by rw[l];ring1,by rw[o];ring1⟩
private lemma dP {v : Fin 4 -> U} {y : (Fin 4 -> ℂ) -> Fin 4 -> ℂ}
  (hy : ∀ x, (fun i => eval x (v i)) = y x) (P : U)
  (h : ∀ x, eval (y x) P = eval x P) : aG v P=P :=
 bz fun x=>by rw[bx,hy x,h x]
private lemma gd {v : Fin 4 -> U} {y : (Fin 4 -> ℂ) -> Fin 4 -> ℂ}
  (hy : ∀ x, (fun i => eval x (v i)) = y x) (P : U)
  (h : ∀ x, eval (y x) P = -eval x P) : aG v P = -P :=
 bz fun x=>by rw[bx,hy x,h x,map_neg]
private lemma gT : ca ac=ac∧ca al=al ∧
  ca an=an∧ca az=az := by
 have N (z:Fin 4->ℂ):=(dp z).1;have M (z:Fin 4->ℂ):=(dp z).2.1
 have Q (z:Fin 4->ℂ):=(dp z).2.2.1;have l (z:Fin 4->ℂ):=(dp z).2.2.2
 obtain⟨yH,J⟩:∃ y:(Fin 4->ℂ)->Fin 4->ℂ,∀ x,y x =
   ![(1/2:ℂ)*(x 0+x 1+x 2+x 3),(1/2:ℂ)*(x 0+x 1-x 2-x 3),
    (1/2:ℂ)*(x 0-x 1+x 2-x 3),(1/2:ℂ)*(x 0-x 1-x 2+x 3)] :=
  ⟨_,fun _=>rfl⟩
 have q (x:Fin 4->ℂ):(fun i:Fin 4=>eval x (![C (1/2:ℂ)*(X 0+X 1+X 2 +
  X 3),C (1/2:ℂ)*(X 0+X 1-X 2-X 3),C (1/2:ℂ)*(X 0-X 1+X 2-X 3),
  C (1/2:ℂ)*(X 0-X 1-X 2+X 3)] i))=yH x :=
  funext fun i=>by simpa only[ca,aG,aeval_X] using congrFun ((bT x).2.2.2.2.2.trans (J x).symm) i
 have P (x:Fin 4->ℂ) :
   let a:=x 0+x 1;let b:=x 2+x 3;let c:=x 0-x 1;let d:=x 2-x 3
   yH x 0^2+yH x 1^2=(a^2+b^2)/2 ∧
   yH x 2^2+yH x 3^2=(c^2+d^2)/2 ∧
   yH x 0*yH x 1=(a^2-b^2)/4∧yH x 2*yH x 3=(c^2-d^2)/4 ∧
   x 0^2+x 1^2=(a^2+c^2)/2∧x 2^2+x 3^2=(b^2+d^2)/2 ∧
   x 0*x 1=(a^2-c^2)/4∧x 2*x 3=(b^2-d^2)/4:=by
  rw[J];dsimp only[aB,aH,Matrix.cons_val]
  exact⟨by ring1,by ring1,by ring1,by ring1,by ring1,by ring1,by ring1,by ring1⟩
 have h (x:Fin 4->ℂ) :
   eval (yH x) ac=eval x ac ∧
   eval (yH x) aF = -(1/2:ℂ)*eval x aF+12*(x 0*x 1*x 2*x 3) ∧
   yH x 0*yH x 1*yH x 2*yH x 3 =(1/16:ℂ)*eval x aF+(1/2:ℂ)*(x 0*x 1*x 2*x 3) ∧
   eval (yH x) al=eval x al:=by
  rcases P x with⟨s1,s2,p1,p2,t1,t2,q1,q2⟩
  have w1:eval (yH x) (ap 1)=(yH x 0^2+yH x 1^2)+(yH x 2^2+yH x 3^2):=by rw[N];ring1
  have r:eval x (ap 1)=(x 0^2+x 1^2)+(x 2^2+x 3^2):=by rw[N];ring1
  have mp (u v:ℂ):u^2*v^2=(u*v)^2:=(mul_pow u v 2).symm
  have k1:eval (yH x) ac=eval x ac:=by rw[ac,w1,r,s1,s2,t1,t2];ring1
  have ku:eval (yH x) aF = -(1/2:ℂ)*eval x aF+12*((x 0*x 1)*(x 2*x 3)):=by
   simp only[aF,a_,ar,aP,aA,w1,r,M,mp,s1,s2,p1,p2,t1,t2,q1,q2]
   generalize (x 0+x 1)^2=A,(x 2+x 3)^2=zB,(x 0-x 1)^2=D,(x 2-x 3)^2=E;ring1
  have kp:(yH x 0*yH x 1)*(yH x 2*yH x 3) =
    (1/16:ℂ)*eval x aF+(1/2:ℂ)*((x 0*x 1)*(x 2*x 3)):=by
   simp only[aF,a_,ar,aP,aA,r,M,mp,p1,p2,t1,t2,q1,q2]
   generalize (x 0+x 1)^2=A,(x 2+x 3)^2=zB,(x 0-x 1)^2=D,(x 2-x 3)^2=E;ring1
  have k6:eval (yH x) al=eval x al:=by
   simp only[al,aO,a_,ar,aP,aA,w1,r,M,Q,mp,s1,s2,p1,p2,t1,t2,q1,q2]
   generalize (x 0+x 1)^2=A,(x 2+x 3)^2=zB,(x 0-x 1)^2=D,(x 2-x 3)^2=E;ring1
  exact⟨k1,by simpa only[mul_assoc] using ku,by simpa only[mul_assoc] using kp,k6⟩
 have o (x:Fin 4->ℂ):eval (yH x) bE=eval x bE:=by
  rcases h x with⟨_,hu,hp,_⟩;simp only[bE,aO,ar,aP,aA,hu,l,hp]
  have k:=(fun {R:Type} [CommRing R] (u p:R)=>show
   (-u+24*p)^2+3*(u+8*p)^2=4*(u^2+192*p^2) by ring1)
   (eval x aF) (x 0*x 1*x 2*x 3)
  generalize eval x aF=u,x 0*x 1*x 2*x 3=p at k ⊢; linear_combination k/4
 have H (x:Fin 4->ℂ):eval (yH x) aF*(eval (yH x) aF^2-576 *
   eval (yH x) (ap 4))=eval x aF*(eval x aF^2-576*eval x (ap 4)):=by
  rcases h x with⟨_,hu,hp,_⟩;rw[hu,l (yH x),hp,l x]
  have k:=(fun {R:Type} [CommRing R] (u p:R)=>show
   (-u+24*p)*((-u+24*p)^2-9*(u+8*p)^2) =
   8*(u*(u^2-576*p^2)) by ring1) (eval x aF) (x 0*x 1*x 2*x 3)
  generalize eval x aF=u,x 0*x 1*x 2*x 3=p at k ⊢; linear_combination k/8
 exact⟨dP q ac fun x=>(h x).1,dP q al fun x=>(h x).2.2.2,
  dP q an fun x=>by simp only[an,aO,a_,ar,aP,aA,(h x).1,o,(h x).2.2.2],
  dP q az fun x=>by
   simp only[az,aO,a_,ar,aP,aA,H,(h x).1,o,(h x).2.2.2]⟩
private lemma gU : ci ac=ac∧ci al = -al ∧
  ci an=an∧ci az = -az := by
 rcases cW with⟨M,N,ab,am⟩;have a1 z:=(dp z).2.1;have a2 z:=(dp z).2.2.1;have a0 z:=(dp z).2.2.2
 obtain⟨yJ,o⟩:∃ y:(Fin 4->ℂ)->Fin 4->ℂ,∀ x,y x =
   ![(Real.sqrt 2:ℂ)⁻¹*(x 0+x 2),(Real.sqrt 2:ℂ)⁻¹*(x 1+x 3),
    (Real.sqrt 2:ℂ)⁻¹*(x 0-x 2),(Real.sqrt 2:ℂ)⁻¹*(x 1-x 3)] :=
  ⟨_,fun _=>rfl⟩
 have A (x:Fin 4->ℂ):=((bT x).2.2.2.2.1 (Real.sqrt 2:ℂ)⁻¹).trans (o x).symm
 have c (x:Fin 4->ℂ) :
   eval (yJ x) ac=eval x ac∧eval (yJ x) al = -eval x al ∧
   eval (yJ x) an=eval x an∧eval (yJ x) az = -eval x az:=by
  let p:=x 0^2+x 2^2;let q:=x 1^2+x 3^2
  let r:=(x 0^2-x 2^2)^2;let s:=(x 1^2-x 3^2)^2
  have qJ (u v:ℂ) :
    ((Real.sqrt 2:ℂ)⁻¹*(u+v))^2+((Real.sqrt 2:ℂ)⁻¹*(u-v))^2=u^2+v^2 ∧
    ((Real.sqrt 2:ℂ)⁻¹*(u+v))^2*((Real.sqrt 2:ℂ)⁻¹*(u-v))^2 =
     (u^2-v^2)^2/4:=by
   simp only[mul_pow,eo];exact⟨by ring1,by ring1⟩
  have h:yJ x 0^2+yJ x 2^2=p∧yJ x 0^2*yJ x 2^2=r/4:=by rw[o];exact qJ (x 0) (x 2)
  have l:yJ x 1^2+yJ x 3^2=q∧yJ x 1^2*yJ x 3^2=s/4:=by rw[o];exact qJ (x 1) (x 3)
  have H:x 0^2*x 2^2=(p^2-r)/4:=by dsimp only[p,r];ring1
  have J:x 1^2*x 3^2=(q^2-s)/4:=by dsimp only[q,s];ring1
  have g1:eval (yJ x) (ap 1)=p+q:=by rw[M,<-h.1,<-l.1];ring1
  have g2:eval (yJ x) (ap 2)=(r+s)/4+p*q:=by
   rw[N];linear_combination
    h.2+l.2+(yJ x 1^2+yJ x 3^2)*h.1+p*l.1
  have g3:eval (yJ x) (ap 3)=(r*q+s*p)/4:=by
   rw[ab];linear_combination (yJ x 1^2+yJ x 3^2)*h.2+(r/4)*l.1 +(yJ x 0^2+yJ x 2^2)*l.2+(s/4)*h.1
  have g4:eval (yJ x) (ap 4)=r*s/16:=by rw[am];linear_combination (yJ x 1^2*yJ x 3^2)*h.2+(r/4)*l.2
  have f1:eval x (ap 1)=p+q:=by rw[M];dsimp only[p,q];ring1
  have f2:eval x (ap 2)=p*q+(p^2-r+q^2-s)/4:=by rw[N];dsimp only[p,q];linear_combination H+J
  have f3:eval x (ap 3)=(p*(q^2-s)+q*(p^2-r))/4:=by
   rw[ab];dsimp only[p,q];linear_combination q*H+p*J
  have f4:eval x (ap 4)=(p^2-r)*(q^2-s)/16:=by rw[am];linear_combination x 1^2*x 3^2*H+((p^2-r)/4)*J
  generalize p=P,q=Q,r=R,s=S at g1 g2 g3 g4 f1 f2 f3 f4
  rcases d6 (yJ x) _ _ _ _ g1 g2 g3 g4 with⟨p1,p2,p3,p4⟩
  rcases d6 x _ _ _ _ f1 f2 f3 f4 with⟨q1,q2,q3,q4⟩
  have u1:(P+Q)^2-4*((R+S)/4+P*Q)=(P-Q)^2-R-S:=by ring1
  have u2:(P+Q)^2-4*(P*Q+(P^2-R+Q^2-S)/4)=R+S-2*P*Q:=by ring1
  have w1:(P+Q)^3-8*(P+Q)*((R+S)/4+P*Q)+48*((R*Q+S*P)/4) =
    P^3-5*P^2*Q-5*P*Q^2+Q^3+(10*Q-2*P)*R +
     (10*P-2*Q)*S:=by ring1
  have w2:(P+Q)^3-8*(P+Q)*(P*Q+(P^2-R+Q^2-S)/4) +48*((P*(Q^2-S)+Q*(P^2-R))/4) =
    -(P^3-5*P^2*Q-5*P*Q^2+Q^3+(10*Q-2*P)*R +
     (10*P-2*Q)*S):=by ring1
  rw[p1,q1,p2,q2,p3,q3,p4,q4,u1,u2,w1,w2]
  rcases fF P Q R S with⟨e3,e4⟩;exact⟨rfl,(neg_neg _).symm,e3,e4⟩
 exact⟨dP A _ fun x=>(c x).1,gd A _ fun x=>(c x).2.1,
  dP A _ fun x=>(c x).2.2.1,gd A _ fun x=>(c x).2.2.2⟩
private lemma eQ : ca ac=ac∧ca al=al ∧
  ca an=an∧ca az=az ∧
  ci ac=ac∧ci al = -al ∧
  ci an=an∧ci az = -az ∧
  b_ an=an∧b_ az=az := by
 rcases cW with⟨M,ab,am,N⟩;have v z:=(dp z).2.1;have A z:=(dp z).2.2.1;have H z:=(dp z).2.2.2
 obtain⟨yT,o⟩:∃ y:(Fin 4->ℂ)->Fin 4->ℂ,∀ x,y x =![x 0,x 1,I*x 2,I*x 3]:=⟨_,fun _=>rfl⟩
 have J (x:Fin 4->ℂ):=(bT x).1.trans (o x).symm
 have l (x:Fin 4->ℂ) :
   eval (yT x) an=eval x an∧eval (yT x) az=eval x az:=by
  let p:=x 0^2+x 1^2;let q:=x 2^2+x 3^2
  let r:=x 0^2*x 1^2;let s:=x 2^2*x 3^2
  have c:yT x 2^2 = -(x 2^2)∧yT x 3^2 = -(x 3^2):=by
   rw[o];dsimp only[aB,aH,Matrix.cons_val];simp only[mul_pow,I_sq,neg_one_mul,and_self]
  have h:yT x 0=x 0∧yT x 1=x 1:=by rw[o];exact⟨rfl,rfl⟩
  have g1:eval (yT x) (ap 1)=p + -q:=by rw[M,h.1,h.2,c.1,c.2];dsimp only[p,q];ring1
  have g2:eval (yT x) (ap 2)=r+s+p * -q:=by rw[v,h.1,h.2,c.1,c.2];dsimp only[p,q,r,s];ring1
  have g3:eval (yT x) (ap 3)=s*p+r * -q:=by rw[A,h.1,h.2,c.1,c.2];dsimp only[p,q,r,s];ring1
  have g4:eval (yT x) (ap 4)=r*s:=by rw[N,h.1,h.2,c.1,c.2];dsimp only[r,s];ring1
  have f1:eval x (ap 1)=p+q:=by rw[M];dsimp only[p,q];ring1
  have f2:eval x (ap 2)=r+s+p*q:=by rw[v];dsimp only[p,q,r,s];ring1
  have f3:eval x (ap 3)=s*p+r*q:=by rw[A];dsimp only[p,q,r,s];ring1
  have f4:eval x (ap 4)=r*s:=by rw[H];dsimp only[r,s];ring1
  generalize p=P,q=Q,r=R,s=S at g1 g2 g3 g4 f1 f2 f3 f4
  rcases d6 (yT x) _ _ _ _ g1 g2 g3 g4 with⟨_,_,p3,p4⟩
  rcases d6 x _ _ _ _ f1 f2 f3 f4 with⟨_,_,q3,q4⟩;rw[p3,p4,q3,q4];exact gS P Q R S
 rcases gT with⟨h1,h2,h3,h4⟩;rcases gU with⟨j1,j2,j3,j4⟩
 exact⟨h1,h2,h3,h4,j1,j2,j3,j4,dP J _ fun x=>(l x).1,dP J _ fun x=>(l x).2⟩
private lemma d7 (k : ℕ) : db (ap k)=ap k∧ch (ap k)=ap k ∧
  cL (ap k)=ap k∧dK (ap k)=ap k := by
 have c:∀ (L:U →ₐ[ℂ] U) (σ : Perm (Fin 4)),(∀ i:Fin 4,
  L (X i)^2=X (σ i)^2)->L (ap k)=ap k:=fun L σ hL=>by
  have h:L.comp (aG fun i=>X i^2)=(aG fun i=>X i^2).comp (rename σ) :=
   MvPolynomial.algHom_ext fun i=>by simp only[AlgHom.comp_apply,aG,aeval_X,rename_X,map_pow,hL i]
  have l:=AlgHom.congr_fun h (esymm (Fin 4) ℂ k)
  simpa only[ap,AlgHom.comp_apply,esymm_isSymmetric (Fin 4) ℂ k σ] using l
 exact⟨c db (Equiv.refl _) fun
   | 0=>by rw[db,aG,aeval_X];rfl | 1=>by rw[db,aG,aeval_X];rfl
   | 2=>by rw[db,aG,aeval_X];exact neg_sq _
   | 3=>by rw[db,aG,aeval_X];exact neg_sq _,
  c ch (Equiv.refl _) fun
   | 0=>by rw[ch,aG,aeval_X];rfl | 1=>by rw[ch,aG,aeval_X];rfl
   | 2=>by rw[ch,aG,aeval_X];rfl
   | 3=>by rw[ch,aG,aeval_X];exact neg_sq _,
  c cL (swap 1 2) fun | 0 | 1 | 2 | 3=>by rw[cL,aG,aeval_X];rfl,
  c dK (swap 2 3) fun | 0 | 1 | 2 | 3=>by rw[dK,aG,aeval_X];rfl⟩
private lemma bF (i : Fin 4) : db (aK i)=aK i∧ch (aK i)=aK i ∧
  cL (aK i)=aK i∧dK (aK i)=aK i := by
 have h:∀ g:U →ₐ[ℂ] U,(∀ k,g (ap k)=ap k)->g (aK i)=aK i :=
  fun g c=>by
   match i with
   | 0=>exact c 1
   | 1 =>
     change g al=al;simp only[al,map_add,map_sub,map_mul,map_pow,algHom_C,algebraMap_eq,c]
   | 2 =>
     change g an=an
     simp only[an,bE,aF,al,ac,map_add,map_sub,map_mul,map_pow,algHom_C,algebraMap_eq,c]
   | 3 =>
     change g az=az
     simp only[az,bE,aF,al,ac,map_add,map_sub,map_mul,map_pow,algHom_C,algebraMap_eq,c]
 exact⟨h _ fun k=>(d7 k).1,h _ fun k=>(d7 k).2.1,h _ fun k=>(d7 k).2.2.1,h _ fun k=>(d7 k).2.2.2⟩
private lemma gf (f : Fin 4 -> U) (p : Fin 4 -> ℂ)
  (dT : (Matrix.of (fun i j : Fin 4 => eval p (pderiv j (f i)))).det ≠ 0) :
  Function.Injective (aeval f : U →ₐ[ℂ] U) := by
 rw[injective_iff_map_eq_zero];intro R hR;by_contra hne
 let S:Set ℕ := {d | ∃ Q:U,Q≠0∧aeval f Q=0∧Q.totalDegree=d}
 have sN:S.Nonempty:=⟨R.totalDegree,R,hne,hR,rfl⟩
 classical
 rcases Nat.find_spec sN with⟨Q,a9,ab,bd⟩
 have mN:∀ Q':U,aeval f Q'=0->Q'.totalDegree < Q.totalDegree->Q'=0:=by
  intro Q' h1 h2;by_contra h3;exact Nat.find_min sN (bd▸h2) ⟨Q',h3,h1,rfl⟩
 have A:∀ (P:U) (j:Fin 4),pderiv j (aeval f P) =
      ∑ i:Fin 4,aeval f (pderiv i P)*pderiv j (f i):=by
  intro P j
  induction P using induction_on with
  | C c=>simp
  | add a b ha hb =>
    rw[map_add,map_add,ha,hb,<-sum_add_distrib];exact ag rfl fun _ _=>by simp only[map_add,add_mul]
  | mul_X a k ha =>
    rw[map_mul,aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ha,mul_sum]
    have rH:(∑ i:Fin 4,aeval f (pderiv i (a*X k))
       * pderiv j (f i)) =
       (∑ i:Fin 4,aeval f (pderiv i a)*pderiv j (f i)
        * f k)+aeval f a*pderiv j (f k):=by
      have am:∀ i:Fin 4,aeval f (pderiv i (a*X k))
        * pderiv j (f i) =
        aeval f (pderiv i a)*pderiv j (f i)*f k +
        (if k=i then aeval f a*pderiv j (f i) else 0) :=
       fun i=>by
        rw[Derivation.leibniz,smul_eq_mul,smul_eq_mul,pderiv_X,Pi.single_apply,map_add,map_mul,
         map_mul,aeval_X]
        by_cases h:k=i
        · rw[if_pos h,if_pos h,map_one,mul_one,add_mul,add_comm,mul_comm (f k),mul_right_comm]
        · rw[if_neg h,if_neg h,map_zero,mul_zero,zero_add,add_zero,mul_comm (f k),mul_right_comm]
      simp_rw[am,sum_add_distrib];simp only[sum_ite_eq,mem_univ,↓reduceIte]
    simp_rw[rH,mul_comm (f k) (_*_)];exact add_comm _ _
 let v:Fin 4->ℂ:=fun i=>eval p (aeval f (pderiv i Q))
 let M:Matrix (Fin 4) (Fin 4) ℂ:=Matrix.of (fun i j:Fin 4=>eval p (pderiv j (f i)))
 have a1:M.transpose.mulVec v=0:=by
  ext j;have h0:=Y (fun T=>eval p (pderiv j T)) ab;simp only[map_zero,A,map_sum,map_mul] at h0
  rw[Pi.zero_apply,<-h0];simp only[mulVec,dotProduct,transpose_apply,M,v,
    of_apply];exact ag rfl fun i _=>mul_comm _ _
 have a4:v=0:=Matrix.eq_zero_of_mulVec_eq_zero (by rwa [det_transpose]) a1
 have l:∃ i:Fin 4,pderiv i Q≠0:=by
  by_contra hall;have a0:∀ i:Fin 4,pderiv i Q=0:=fun i=>Classical.not_not.mp fun h=>hall ⟨i,h⟩
  have H:Q=C (Q.coeff 0):=by
    ext m;rw[MvPolynomial.coeff_C]
    by_cases hm:m=0
    · subst hm;simp
    · have ⟨i,hi⟩:∃ i:Fin 4,m i≠0:=by
       by_contra h;apply hm;ext j;exact Classical.not_not.mp fun hj=>h ⟨j,hj⟩
      have a2:=Y (fun T:U=>T.coeff (m-Finsupp.single i 1)) (a0 i)
      rw[MvPolynomial.coeff_pderiv,coeff_zero,
       tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))] at a2
      rw[ad (Ne.symm hm)];refine (mul_eq_zero.mp a2).resolve_right ?_
      have a3:0 < (((m-Finsupp.single i 1:Fin 4 →₀ ℕ) i):ℕ)+1:=Nat.succ_pos _
      exact_mod_cast a3.ne'
  rw[H,aeval_C,algebraMap_eq,C_eq_zero] at ab;exact a9 (H.trans (by simp[ab]))
 have o:∀ i:Fin 4,pderiv i Q≠0->(pderiv i Q).totalDegree < Q.totalDegree:=by
  intro i hpi;rw[totalDegree]
  refine (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr fun h0 => ?_)).mpr fun m hm => ?_
  · have:Q.totalDegree=0:=h0;rw[MvPolynomial.totalDegree_eq_zero_iff_eq_C] at this
    rw[this,pderiv_C] at hpi;exact hpi rfl
  · rw[mem_support_iff,MvPolynomial.coeff_pderiv] at hm
    have a5:Q.coeff (m+Finsupp.single i 1)≠0:=fun h=>by simp[h] at hm
    have b0:(m+Finsupp.single i 1).sum (fun _ e=>e) ≤ Q.totalDegree :=
      MvPolynomial.le_totalDegree (mem_support_iff.mpr a5)
    have sM:(m+Finsupp.single i 1).sum (fun _ e=>e)=m.sum (fun _ e=>e)+1:=by
      rw[Finsupp.sum_add_index' (fun _=>rfl) (fun _ _ _=>rfl),Finsupp.sum_single_index rfl]
    omega
 have:∃ i:Fin 4,aeval f (pderiv i Q)≠0:=by
  rcases l with⟨i,hi⟩;exact⟨i,fun h0=>hi (mN _ h0 (o i hi))⟩
 clear this a4 a1 v M
 have J:∀ q:Fin 4->ℂ,(Matrix.of (fun i j:Fin 4=>eval q (pderiv j (f i)))).det≠0 ->
    ∀ i:Fin 4,eval q (aeval f (pderiv i Q))=0:=by
  intro q hdq
  let vq:Fin 4->ℂ:=fun i=>eval q (aeval f (pderiv i Q))
  let Mq:Matrix (Fin 4) (Fin 4) ℂ:=Matrix.of (fun i j:Fin 4=>eval q (pderiv j (f i)))
  have a6:Mq.transpose.mulVec vq=0:=by
    ext j;have h0:=Y (fun T=>eval q (pderiv j T)) ab
    simp only[map_zero,A,map_sum,map_mul] at h0;rw[Pi.zero_apply,<-h0]
    simp only[mulVec,dotProduct,transpose_apply,Mq,vq,of_apply];exact ag rfl fun i _=>mul_comm _ _
  have a7:=Matrix.eq_zero_of_mulVec_eq_zero (by rwa [det_transpose]) a6;exact fun i=>congrFun a7 i
 let D:U:=(Matrix.of (fun i j:Fin 4=>pderiv j (f i))).det
 have r:∀ q:Fin 4->ℂ,eval q D =
    (Matrix.of (fun i j:Fin 4=>eval q (pderiv j (f i)))).det:=by
  intro q;exact RingHom.map_det (eval q) (Matrix.of (fun i j:Fin 4=>pderiv j (f i)))
 have a8:D≠0:=fun h=>dT (by rw[<-r p,h,dO]);rcases l with⟨i,hi⟩
 have N:D*aeval f (pderiv i Q)=0:=by
  apply bz;intro q;rw[map_mul,map_zero]
  by_cases hq:eval q D=0
  · rw[hq,zero_mul]
  · rw[J q (r q▸hq) i,mul_zero]
 exact hi (mN _ ((mul_eq_zero.mp N).resolve_left a8) (o i hi))
private lemma ff : Function.Injective (aeval aK:U →ₐ[ℂ] U) := by
 have Q:Function.Injective (aG fun i:Fin 4=>(X i:U)^2) :=
  fun a b h=>bz fun x=>by
    have hx:=Y (eval fun i=>x i^(1/2:ℂ)) h
    have hs:∀ i,(x i^(1/2:ℂ))^2=x i:=fun i=>by rw[<-cpow_nat_mul];norm_num1;exact cpow_one _
    simpa only[bx,eval_pow,eval_X,hs] using hx
 have ab:Function.Injective (aeval (fun k:Fin 4=>ap (k.1+1)):U →ₐ[ℂ] U) :=
  fun a b a0=>esymmAlgHom_fin_injective ℂ (le_rfl:4 ≤ 4) (Subtype.ext (Q (by
    have hc:∀ q,aG (fun i=>X i^2) (esymmAlgHom (Fin 4) ℂ 4 q).val =
        aeval (fun k:Fin 4=>ap (k.1+1)) q:=fun q=>by
      rw[esymmAlgHom_apply];induction q using induction_on with
      | C c=>simp[aG]
      | add p r hp hr=>simp only[map_add,hp,hr]
      | mul_X p k hp=>simp only[map_mul,hp,aeval_X];rfl
    rw[hc,hc,a0])))
 let u:U:=X 0^2-C 4*X 1
 let l:U:=X 0^3-C 8*X 0*X 1+C 48*X 2
 let o:U:=u^2+C 192*X 3
 let g:Fin 4->U:=![X 0,l,C (1/2)*X 0^4+o-C (1/2)*X 0*l,
  u*(u^2-C 576*X 3)+C (1/16)*X 0^6-C (3/4)*X 0^2*o -
    C (9/8)*X 0^3*l-C (3/16)*l^2]
 rw[show (aeval aK:U →ₐ[ℂ] U)=(aeval fun k:Fin 4=>ap (k.1 +1)).comp (aeval g) from
  MvPolynomial.algHom_ext fun i=>by
    let J:U →ₐ[ℂ] U:=aeval fun k:Fin 4=>ap (k.1+1)
    have N (k:Fin 4):J (X k)=ap (k.1+1):=aeval_X _ k;rw[AlgHom.comp_apply,aeval_X,aeval_X]
    have eu:J u=aF:=by simp only[u,map_sub,map_mul,map_pow,N,algHom_C,algebraMap_eq];rfl
    have ew:J l=al:=by simp only[l,map_add,map_sub,map_mul,map_pow,N,algHom_C,algebraMap_eq];rfl
    have e8:J o=bE:=by
      simp only[o,bE,map_add,map_mul,map_pow,eu,N,algHom_C,algebraMap_eq]
      rfl
    match i with
    | 0=>exact (N 0).symm
    | 1=>exact ew.symm
    | 2 =>
      change an=J (C (1/2)*X 0^4+o-C (1/2)*X 0*l)
      simp only[an,map_add,map_sub,map_mul,map_pow,ew,e8,N,algHom_C,algebraMap_eq];rfl
    | 3 =>
      change az=J (u*(u^2-C 576*X 3)+C (1/16)*X 0^6 -
        C (3/4)*X 0^2*o-C (9/8)*X 0^3*l-C (3/16)*l^2)
      simp only[az,map_add,map_sub,map_mul,map_pow,eu,ew,e8,N,algHom_C,algebraMap_eq];rfl,
  AlgHom.coe_comp]
 refine ab.comp (gf g ![0,1,0,0] ?_)
 let M:=Matrix.of fun i j:Fin 4=>eval (![0,1,0,0]:Fin 4->ℂ) (pderiv j (g i))
 have r0 (j:Fin 4):M 0 j=if j=0 then 1 else 0:=by
  change eval _ (pderiv j (X 0))=_;rw[pderiv_X,Pi.single_apply]
  by_cases h:j=0
  · rw[ai h.symm,ai h];exact map_one _
  · rw[ad (Ne.symm h),ad h];exact map_zero _
 have v:eval (![0,1,0,0]:Fin 4->ℂ) (X 0)=0:=eval_X 0
 have A:eval (![0,1,0,0]:Fin 4->ℂ) (X 1)=1:=eval_X 1
 have H:eval (![0,1,0,0]:Fin 4->ℂ) (X 2)=0:=eval_X 2
 have P:eval (![0,1,0,0]:Fin 4->ℂ) (X 3)=0:=eval_X 3
 have r1:M 1 1=0∧M 1 2=48∧M 1 3=0:=by
  refine⟨?_,?_,?_⟩
  · rcases d5 ![0,1,0,0] 1 with⟨pa,ps,pm,pp,pc,px⟩;change eval _ (pderiv 1 l)=_
    simp only[l,pa,ps,pm,pp,pc,px,ar,aA,v,A,H,Fin.isValue,Fin.reduceEq,↓reduceIte];norm_num1
  · rcases d5 ![0,1,0,0] 2 with⟨pa,ps,pm,pp,pc,px⟩;change eval _ (pderiv 2 l)=_
    simp only[l,pa,ps,pm,pp,pc,px,ar,aA,v,A,H,Fin.isValue,Fin.reduceEq,↓reduceIte];norm_num1
  · rcases d5 ![0,1,0,0] 3 with⟨pa,ps,pm,pp,pc,px⟩;change eval _ (pderiv 3 l)=_
    simp only[l,pa,ps,pm,pp,pc,px,ar,aA,v,A,H,Fin.isValue,Fin.reduceEq,↓reduceIte];norm_num1
 have am:M 2 1=32∧M 2 3=192∧M 3 1 = -192∧M 3 3=2304:=by
  rcases d5 ![0,1,0,0] 1 with⟨a1,s1,m1,p1,c1,q1⟩;rcases d5 ![0,1,0,0] 3 with⟨a3,s3,m3,p3,c3,q3⟩
  refine⟨?_,?_,?_,?_⟩
  · change eval _ (pderiv 1 (C (1/2)*X 0^4+o-C (1/2)*X 0*l))=_
    simp only[u,l,o,a1,s1,m1,p1,c1,q1,aO,a_,ar,aP,aA,v,A,H,P,Fin.isValue,Fin.reduceEq,
     ↓reduceIte];norm_num1
  · change eval _ (pderiv 3 (C (1/2)*X 0^4+o-C (1/2)*X 0*l))=_
    simp only[u,l,o,a3,s3,m3,p3,c3,q3,aO,a_,ar,aP,aA,v,A,H,P,Fin.isValue,Fin.reduceEq,
     ↓reduceIte];norm_num1
  · change eval _ (pderiv 1 (u*(u^2-C 576*X 3)+C (1/16)*X 0^6 -
        C (3/4)*X 0^2*o-C (9/8)*X 0^3*l-C (3/16)*l^2))=_
    simp only[u,l,o,a1,s1,m1,p1,c1,q1,aO,a_,ar,aP,aA,v,A,H,P,Fin.isValue,Fin.reduceEq,
     ↓reduceIte];norm_num1
  · change eval _ (pderiv 3 (u*(u^2-C 576*X 3)+C (1/16)*X 0^6 -
        C (3/4)*X 0^2*o-C (9/8)*X 0^3*l-C (3/16)*l^2))=_
    simp only[u,l,o,a3,s3,m3,p3,c3,q3,aO,a_,ar,aP,aA,v,A,H,P,Fin.isValue,Fin.reduceEq,
     ↓reduceIte];norm_num1
 change M.det≠0;rw[M.det_succ_row_zero,Fin.sum_univ_four]
 simp[r0,r1,am,det_fin_three,submatrix,Fin.succAbove];norm_num
private lemma cu {a b : U} (h : ∀ x, eval x a = eval x b) : a=b:=bz h
private lemma gV {P : U} (c : dN P) :
  ∃ E : U,P=aeval (fun k:Fin 4=>ap (k.1+1)) E := by
 rcases gb c with⟨sG,pM,_⟩
 have o:∀ m∈P.support,∀ i:Fin 4,Even (m i):=fun m hm i=>by
  have r:∀ d:Fin 4 →₀ ℕ,aG (Function.update X i (-X i)) (monomial d (P.coeff d)) =
    monomial d ((-1:ℂ)^d i*P.coeff d):=fun d=>by
   rw[aG,aeval_monomial,algebraMap_eq,monomial_eq,Finsupp.prod_pow,Finsupp.prod_pow]
   have v:∀ j:Fin 4,Function.update (X:Fin 4->U) i
      (-X i) j^d j=(if j=i then C ((-1:ℂ)^d i) else 1) *
      (X j:U)^d j:=fun j=>by
    by_cases hj:j=i
    · subst hj;rw[Function.update_self,ai rfl,
       show -(X j:U)=C (-1)*X j by rw[map_neg,map_one,neg_one_mul],
       mul_pow,map_pow]
    · rw[Function.update_of_ne hj,ad hj,one_mul]
   simp_rw[v,prod_mul_distrib];simp only[Finset.prod_ite_eq',mem_univ,↓reduceIte];rw[map_mul];ring1
  have q:=Y (fun T:U=>T.coeff m) (sG i)
  conv_lhs at q=>rw[P.as_sum]
  simp only[map_sum,r,MvPolynomial.coeff_sum,coeff_monomial] at q
  rw[sum_eq_single m (fun d _ M=>ad M) (fun h=>absurd hm h),ai rfl] at q
  by_contra ho;rw[(Nat.not_even_iff_odd.mp ho).neg_one_pow,neg_one_mul] at q
  exact mem_support_iff.mp hm (by linear_combination -q/2)
 let Ph:U:=∑ m∈P.support,monomial (m.mapRange (· / 2) (Nat.zero_div 2)) (P.coeff m)
 have l:P=aG (fun i=>X i^2) Ph:=by
  conv_lhs=>rw[P.as_sum]
  simp only[Ph,map_sum];refine ag rfl fun m hm => ?_
  rw[aG,aeval_monomial,algebraMap_eq,monomial_eq,Finsupp.prod_mapRange_index fun _=>pow_zero _]
  congr 1;refine Finsupp.prod_congr fun i _ => ?_
  rcases o m hm i with⟨k,N⟩;rw[<-pow_mul,show 2*(m i/2)=m i by omega]
 have A:Ph.IsSymmetric:=fun σ => bz fun x=>by
  let y:Fin 4->ℂ:=fun i=>x i^(1/2:ℂ)
  have H:(fun i=>y i^2)=x:=funext fun i=>by rw[<-cpow_nat_mul];norm_num1;exact cpow_one _
  have h:=Y (eval y) (pM σ);rw[l,eval_rename,bx,bx] at h
  simpa only[eval_rename,eval_pow,eval_X,Function.comp_def,fun i=>congrFun H i] using h
 obtain⟨E,J⟩:=(esymmAlgHom_fin_bijective ℂ 4).2 ⟨Ph,A⟩;refine⟨E,?_⟩
 rw[l,show Ph=(esymmAlgHom (Fin 4) ℂ 4 E).val from Y Subtype.val J.symm,esymmAlgHom_apply]
 exact DFunLike.congr_fun (show (aG fun i:Fin 4=>X i^2).comp
  (aeval fun i:Fin 4=>esymm (Fin 4) ℂ (i.1+1)) =
  aeval (fun k:Fin 4=>ap (k.1+1)) from MvPolynomial.algHom_ext fun k=>by
   rw[AlgHom.comp_apply,aeval_X,aeval_X];rfl) E
private lemma gW {P : U} (l : dN P) : ∃ Q:U,P=aeval aK Q := by
 rcases gb l with⟨_,_,cd⟩;rcases gV l with⟨E,a5⟩
 let S:Subalgebra ℂ U:=(aeval aK).range
 have v:∀ r:ℂ,(C r:U)∈S:=fun r=>⟨C r,aeval_C aK r⟩;have o:ac∈S:=⟨X 0,aeval_X aK 0⟩
 have A:al∈S:=⟨X 1,aeval_X aK 1⟩;have b4:an∈S:=⟨X 2,aeval_X aK 2⟩;have b5:az∈S:=⟨X 3,aeval_X aK 3⟩
 have M:bE∈S:=by
  rw[show bE=an-C (1/2)*ac^4 +
    C (1/2)*(ac*al) from cu fun x=>by
     simp only[an,aO,a_,ar,aA];ring1]
  exact S.add_mem (S.sub_mem b4 (S.mul_mem (v _) (S.pow_mem o 4)))
    (S.mul_mem (v _) (S.mul_mem o A))
 have ab:aF*(aF^2-C 576*ap 4)∈S:=by
  rw[show aF*(aF^2-C 576*ap 4)=az-C (1/16)*ac^6 +C (3/4)*ac^2*bE+C (9/8)*ac^3*al +
    C (3/16)*al^2 from cu fun x=>by
     simp only[az,aO,a_,ar,aA];ring1]
  exact S.add_mem (S.add_mem (S.add_mem (S.sub_mem b5 (S.mul_mem (v _) (S.pow_mem o 6)))
    (S.mul_mem (S.mul_mem (v _) (S.pow_mem o 2)) M))
    (S.mul_mem (S.mul_mem (v _) (S.pow_mem o 3)) A)) (S.mul_mem (v _) (S.pow_mem A 2))
 let Sp:Set U := {T | ∃ a0 a1 a2,a0∈S∧a1∈S∧a2∈S ∧T=a0+a1*aF+a2*aF^2}
 have mU:∀ {T},T∈Sp->T*aF∈Sp:=by
  rintro T ⟨a0,a1,a2,h0,h1,h2,rfl⟩
  refine⟨C (1/4)*(aF*(aF^2-C 576*ap 4))*a2,a0+C (3/4)*bE*a2,a1,S.mul_mem (S.mul_mem (v _) ab) h2,
    S.add_mem h0 (S.mul_mem (S.mul_mem (v _) M) h2),h1,cu fun x=>by
     simp only[bE,aO,a_,ar,aP,aA];ring1⟩
 have aD:∀ {X zY},X∈Sp->zY∈Sp->X+zY∈Sp:=by
  rintro X zY ⟨x0,x1,x2,a,b,c,rfl⟩ ⟨y0,y1,y2,d,e,f,rfl⟩
  exact⟨x0+y0,x1+y1,x2+y2,S.add_mem a d,S.add_mem b e,S.add_mem c f,
    cu fun x=>by simp only[map_add,map_mul];ring1⟩
 have N:∀ {T} s,s∈S->T∈Sp->s*T∈Sp:=by
  rintro T s hs ⟨c0,c1,c2,a,b,c,rfl⟩
  exact⟨s*c0,s*c1,s*c2,S.mul_mem hs a,S.mul_mem hs b,S.mul_mem hs c,
    cu fun x=>by simp only[map_add,map_mul];ring1⟩
 have pS:P∈Sp:=by
  rw[a5];clear a5;induction E using induction_on with
  | C c=>exact⟨C c,0,0,v c,S.zero_mem,S.zero_mem,
     by simp only[aeval_C,algebraMap_eq,zero_mul,add_zero]⟩
  | add a b ha hb=>rw[map_add];exact aD ha hb
  | mul_X a k ha =>
    rw[map_mul,aeval_X]
    have hk:ap (k.1+1)∈Sp:=by
     fin_cases k<;>dsimp only
     · exact⟨ac,0,0,o,S.zero_mem,S.zero_mem,by simp only[zero_mul,add_zero];rfl⟩
     · exact⟨C (1/4)*ac^2,C (-1/4),0,
        S.mul_mem (v _) (S.pow_mem o 2),v _,S.zero_mem,cu fun x=>by
         simp only[aF,ac,aO,a_,ar,aA,dO];ring1⟩
     · exact⟨C (1/48)*(al+ac^3),C (-1/24)*ac,0,
        S.mul_mem (v _) (S.add_mem A (S.pow_mem o 3)),S.mul_mem (v _) o,S.zero_mem,
        cu fun x=>by
         simp only[al,aF,ac,aO,a_,ar,aP,aA,dO];ring1⟩
     · exact⟨C (1/192)*bE,0,C (-1/192),
        S.mul_mem (v _) M,S.zero_mem,v _,cu fun x=>by
         simp only[bE,aO,ar,aA,dO];ring1⟩
    rcases hk with⟨b0,b1,b2,d,e,f,h⟩
    rw[h,show aeval (fun k:Fin 4=>ap (k.1+1)) a*(b0+b1*aF+b2*aF^2) =
     b0*aeval (fun k:Fin 4=>ap (k.1+1)) a +b1*(aeval (fun k:Fin 4=>ap (k.1+1)) a*aF) +
       b2*(aeval (fun k:Fin 4=>ap (k.1+1)) a*aF*aF) by ring1]
    exact aD (aD (N b0 d ha) (N b1 e (mU ha))) (N b2 f (mU (mU ha)))
 rcases pS with⟨a0,a1,a2,a6,a7,a8,pE⟩
 have sF:∀ (L:U →ₐ[ℂ] U),(∀ i,L (aK i)=aK i)->∀ {s},s∈S->L s=s :=
  fun L hL {s} hs=>by
    rcases hs with⟨q,rfl⟩
    exact DFunLike.congr_fun (show L.comp (aeval aK) =aeval aK from
     MvPolynomial.algHom_ext fun i=>by rw[AlgHom.comp_apply,aeval_X,hL i]) q
 have sH:∀ {s},s∈S->ca s=s:=sF ca fun i=>by
  rcases eQ with⟨f0,f1,f2,f3,_⟩;exact match i with | 0=>f0 | 1=>f1 | 2=>f2 | 3=>f3
 have sT:∀ {s},s∈S->ch s=s:=sF ch fun i=>(bF i).2.1
 obtain⟨pV,H⟩:∃ Q:U,Q=C 8*X 0*X 1*X 2*X 3:=⟨_,rfl⟩;rcases cW with⟨a9,bd,_,b3⟩
 have b6:ca aF=C (-1/2)*aF+C (3/2)*pV:=bz fun x=>by
    have he:(fun i:Fin 4=>eval x (ca (X i)))=![(1/2:ℂ)*(x 0+x 1+x 2+x 3),
     (1/2)*(x 0+x 1-x 2-x 3),(1/2)*(x 0-x 1+x 2-x 3),
     (1/2)*(x 0-x 1-x 2+x 3)] :=
     (bT x).2.2.2.2.2
    rw[ca,bx];simp only[ca,aG,aeval_X] at he;rw[he]
    simp only[aF,H,aO,a_,ar,aP,aA,be,a9,bd,aB,aH,Matrix.cons_val];ring1
 have b7:pV^2=C 64*ap 4:=bz fun x=>by simp only[H,ar,aP,aA,be,b3];ring1
 have b8:ch aF=aF:=by simp[aF,(d7 1).2.1,(d7 2).2.1]
 have b9:ch pV = -pV:=bz fun x=>by simp[ch,H,bx]
 have hH:a0+a1*(C (-1/2)*aF+C (3/2)*pV) +
  a2*(C (1/4)*aF^2-C (3/2)*aF*pV +
     C 144*ap 4)=a0+a1*aF+a2*aF^2:=by
  refine Eq.trans ?_ (pE▸cd);simp only[map_add,map_mul,map_pow,sH a6,sH a7,sH a8,b6]
  exact cu fun x=>by
    have hv:=Y (eval x) b7;simp only[aO,a_,ar,aP,
     aA] at hv ⊢; linear_combination -(9/4:ℂ)*eval x a2*hv
 have am:pV*(a1-a2*aF)=0:=by
  have hd:C 3*(pV*(a1-a2*aF))=0:=by
    have ht:=Y ch hH
    simp only[map_add,map_sub,map_mul,map_pow,algHom_C,algebraMap_eq,sT a6,
     sT a7,sT a8,b8,b9,(d7 4).2.1] at ht
    exact cu fun x=>by
     have e1:=Y (eval x) hH;have e2:=Y (eval x) ht;simp only[aO,a_,ar,aP,eO,dO,aA] at e1 e2 ⊢
     linear_combination e1-e2
  exact (mul_eq_zero.mp hd).resolve_left (by simp)
 have cb:pV≠0:=fun h=>by have:=Y (eval fun _=>(1:ℂ)) h;simp[H] at this
 have J:a1=a2*aF:=sub_eq_zero.mp ((mul_eq_zero.mp am).resolve_left cb)
 have a3:a2=0:=by
  by_contra hne
  have hc:a2*(C 4*aF^2-bE)=0:=cu fun x=>by
    have e1:=Y (eval x) hH;simp only[J,bE,aO,a_,ar,aP,dO,aA] at e1 ⊢
    linear_combination -(4/3:ℂ)*e1
  have a4:=Y (eval ![1,0,0,0]) ((mul_eq_zero.mp hc).resolve_left hne)
  simp[bE,aF,a9,bd,b3] at a4;norm_num at a4
 have:P∈S:=by rwa [pE,J,a3,zero_mul,zero_mul,zero_mul,add_zero,add_zero]
 rcases this with⟨Q,hQ⟩;exact⟨Q,hQ.symm⟩
private def dQ (m : Fin 4 →₀ ℕ) : ℕ:=2*m 0+6*m 1+8*m 2+12*m 3
private lemma gX (m : Fin 4 →₀ ℕ) : (aeval aK (monomial m (1:ℂ))).IsHomogeneous (dQ m) := by
 rcases cM with⟨c,h,l,o⟩
 rw[aeval_monomial,map_one,one_mul,
  Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _=>pow_zero _),
  Fin.prod_univ_four,dQ]
 simpa only[aK,aB,aH,Matrix.cons_val] using
  (((c.pow (m 0)).mul (h.pow (m 1))).mul (l.pow (m 2))).mul (o.pow (m 3))
private lemma fg (d : ℕ) (P : U) : P∈bf d↔∃ Q:U,P=aeval aK Q ∧
     ∀ m∈Q.support,dQ m=d∧Even (m 1+m 3) := by
 rcases eQ with⟨_,_,_,_,M,N,ab,am,_,_⟩
 have l:∀ (m:Fin 4 →₀ ℕ) (c:ℂ),ci (aeval aK (monomial m c))
     = aeval aK (monomial m ((-1)^(m 1+m 3)*c)):=fun m c=>by
   rw[aeval_monomial,aeval_monomial,algebraMap_eq,Finsupp.prod_pow,Fin.prod_univ_four]
   simp only[aK,aB,aH,Matrix.cons_val,map_mul,map_pow,algHom_C,algebraMap_eq,M,N,ab,am]
   rw[show (-al)^m 1=C ((-1:ℂ)^m 1)*al^m 1 by
      rw[show -al=C (-1)*al by simp,mul_pow,<-C_pow],
     show (-az)^m 3=C ((-1:ℂ)^m 3)*az^m 3 by rw[show -az=C (-1)*az by simp,mul_pow,<-C_pow],
     show C (-1:ℂ)^(m 1+m 3)=C ((-1:ℂ)^m 1)*C ((-1:ℂ)^m 3) by
        rw[pow_add,<-C_pow,<-C_pow]];ring1
 have o:∀ b (c:ℂ),(aeval aK (monomial b c)).IsHomogeneous (dQ b):=fun b c=>by
     rw[show monomial b c=C c*monomial b 1 by
      rw[MvPolynomial.C_mul_monomial,mul_one],map_mul,aeval_C,
      algebraMap_eq];exact bU (gX b)
 constructor
 · rintro ⟨hPh,hPi⟩;obtain⟨Q,rfl⟩:=gW hPi
   refine⟨Q,rfl,fun m hm=>⟨?_,?_⟩⟩
   · have q:∀ k:Fin 4 →₀ ℕ,k.degree=Finsupp.weight 1 k:=fun k=>by
      change (∑ i∈k.support,k i)=_;simp[Finsupp.weight,Finsupp.linearCombination_apply,Finsupp.sum]
     have v:∀ {r} {R:U},R.IsHomogeneous r->homogeneousComponent d R =
        if r=d then R else 0:=fun {r R} hR=>MvPolynomial.ext _ _ fun k=>by
      by_cases h:r=d
      · rw[ai h,MvPolynomial.coeff_homogeneousComponent];split_ifs with hk
        · rfl
        · symm;by_contra z;exact hk ((q k).trans (h▸hR z))
      · rw[ad h,MvPolynomial.coeff_homogeneousComponent,coeff_zero]
        split_ifs with hk
        · by_contra z;exact h ((hR z).symm.trans ((q k).symm.trans hk))
        · rfl
     have heq:aeval aK Q=aeval aK
        (∑ b∈Q.support.filter (dQ · = d),monomial b (Q.coeff b)):=by
      have J:=(ai (rfl:d=d)▸v hPh).symm
      conv_rhs at J=>rw[Q.as_sum]
      simp only[map_sum,fun b=>v (o b (Q.coeff b)),sum_filter] at J ⊢
      exact J.trans (ag rfl fun b _=>by split_ifs<;>[rfl;exact (aeval aK).map_zero.symm])
     have hc:=Y (fun T:U=>T.coeff m) (ff heq)
     by_contra hne;simp only[MvPolynomial.coeff_sum,sum_filter] at hc
     exact mem_support_iff.mp hm (hc.trans (sum_eq_zero fun x _=>by
      split_ifs with hx
      · rw[coeff_monomial,ad (by rintro rfl;exact hne hx)]
      · exact coeff_zero m))
   · have A:=hPi.2.2.2.2;conv_lhs at A=>rw[Q.as_sum]
     simp only[map_sum,l] at A;rw[<-map_sum] at A;have hc:=Y (fun T:U=>T.coeff m) (ff A)
     simp only[MvPolynomial.coeff_sum,coeff_monomial,
      sum_eq_single m (fun b _ hb=>ad hb) fun h=>absurd hm h,↓reduceIte] at hc
     by_contra ho;rw[(Nat.not_even_iff_odd.mp ho).neg_one_pow,neg_one_mul] at hc
     exact mem_support_iff.mp hm (by linear_combination -hc/2)
 · rintro ⟨Q,rfl,hQ⟩
   have H:∀ L:U →ₐ[ℂ] U,(∀ i,L (aK i)=aK i)->L (aeval aK Q)=aeval aK Q:=fun L hL =>
     DFunLike.congr_fun (show L.comp (aeval aK)=aeval aK from
      MvPolynomial.algHom_ext fun i=>by simp[hL i]) Q
   refine⟨by rw[Q.as_sum,map_sum];exact dn _ _ fun m hm=>(hQ m hm).1▸o m _,
     H _ fun i=>(bF i).1,H _ fun i=>(bF i).2.1,
     H _ fun i=>(bF i).2.2.1,H _ fun i=>(bF i).2.2.2,?_⟩
   conv_lhs=>rw[Q.as_sum];simp only[map_sum,l]
   conv_rhs=>rw[Q.as_sum];rw[map_sum]
   exact ag rfl fun m hm=>by rw[(hQ m hm).2.neg_one_pow,one_mul]
private noncomputable def gg (m : ℕ) : Finset (Fin 4 →₀ ℕ):=Finset.image
  (fun t:ℕ × ℕ × ℕ × ℕ=>Finsupp.equivFunOnFinite.symm
    ![m-(9*t.1+4*t.2.1+6*t.2.2.1+12*t.2.2.2),
     2*t.2.2.1+t.1,t.2.1,2*t.2.2.2+t.1])
  (br (2*m))
private lemma gh (m : ℕ) : FiniteDimensional ℂ (bf (2*m)) ∧
  Module.finrank ℂ (bf (2*m))=poincareSeq (2*m) := by
 let o:=gg m
 have l:∀ e:Fin 4 →₀ ℕ,e∈o↔dQ e=2*m∧Even (e 1+e 3):=by
  intro e;simp only[o,gg,mem_image];constructor
  · rintro ⟨t,H,rfl⟩;rw[bm] at H
    change 2*(m-_)+6*(2*t.2.2.1+t.1)+8*t.2.1+12*(2*t.2.2.2+t.1) =
     2*m∧Even ((2*t.2.2.1+t.1)+(2*t.2.2.2+t.1))
    exact⟨by omega,⟨t.2.2.1+t.2.2.2+t.1,by omega⟩⟩
  · rintro ⟨hwt,hev⟩;simp only[dQ] at hwt;let ε := e 1 % 2
    refine⟨(ε,e 2,e 1/2,e 3/2),
     bm.mpr (by dsimp only;rcases hev with⟨k,hk⟩;omega),?_⟩
    rcases hev with⟨k,hk⟩;ext i;change (![_,_,_,_]:Fin 4->ℕ) i=e i
    fin_cases i<;>simp only[Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Fin.isValue,
     aB,aH,Matrix.cons_val]<;>dsimp only[ε]<;>omega
 have r:o.card=poincareSeq (2*m):=by
  rw[dt];refine Finset.card_image_of_injOn fun s hs t H h => ?_
  rw[Finset.mem_coe] at hs H;rw[bm] at hs H;have J:∀ i:Fin 4,_=_:=fun i=>Y (fun f:Fin 4 →₀ ℕ=>f i) h
  have h1:=J 1;have h2:=J 2;have h3:=J 3
  change 2*s.2.2.1+s.1=2*t.2.2.1+t.1 at h1;change s.2.1=t.2.1 at h2
  change 2*s.2.2.2+s.1=2*t.2.2.2+t.1 at h3
  exact Prod.ext (by omega) (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
 let q:o->bf (2*m):=fun e=>⟨aeval aK (monomial e.1 1),
  (fg (2*m) _).mpr ⟨monomial e.1 1,rfl,fun b hb=>by
     have M:b=e.1:=by rw[support_monomial,ad one_ne_zero,mem_singleton] at hb;exact hb
     exact M▸(l e.1).mp e.2⟩⟩
 have N:LinearIndependent ℂ q:=by
  rw[Fintype.linearIndependent_iff];intro c hc
  have h0:aeval aK (∑ e:o,monomial e.1 (c e))=0:=by
    have hv:=Y Subtype.val hc
    simp only[Submodule.coe_sum,Submodule.coe_smul_of_tower,ZeroMemClass.coe_zero,q] at hv
    rw[map_sum];refine (ag rfl fun e _ => ?_).trans hv
    rw[show monomial e.1 (c e)=c e•monomial e.1 (1:ℂ) by
      rw[MvPolynomial.smul_monomial,smul_eq_mul,mul_one],
     AlgHom.map_smul_of_tower]
  have sM:=ff (h0.trans (map_zero _).symm);intro e;have A:=Y (fun T:U=>T.coeff e.1) sM
  simp only[MvPolynomial.coeff_sum,coeff_monomial,coeff_zero] at A
  rwa [sum_eq_single e (fun b _ hb=>ad (Subtype.coe_ne_coe.mpr hb))
    (fun h=>absurd (mem_univ e) h),ai rfl] at A
 have v:span ℂ (Set.range q) = ⊤ := by
  rw[eq_top_iff];rintro ⟨P,hP⟩ _;obtain⟨Q,rfl,hQ⟩:=(fg (2*m) P).mp hP
  have sB:Q.support⊆o:=fun b hb=>(l b).mpr (hQ b hb)
  have sM:(⟨aeval aK Q,hP⟩:bf (2*m))=∑ e:o,Q.coeff e.1•q e:=by
    apply Subtype.ext;simp only[Submodule.coe_sum,Submodule.coe_smul_of_tower,q]
    conv_lhs=>rw[Q.as_sum]
    rw[map_sum,sum_subset sB (fun b _ hb=>by
     rw[MvPolynomial.notMem_support_iff.mp hb,map_zero,map_zero])]
    rw[<-Finset.sum_coe_sort o];refine ag rfl fun e _ => ?_
    rw[show monomial e.1 (Q.coeff e.1)=Q.coeff e.1•monomial e.1 (1:ℂ) by
      rw[MvPolynomial.smul_monomial,smul_eq_mul,mul_one],
     AlgHom.map_smul_of_tower]
  rw[sM];exact Submodule.sum_mem _ fun e _=>smul_mem _ _ (subset_span ⟨e,rfl⟩)
 let zB:Module.Basis o ℂ (bf (2*m)):=Module.Basis.mk N v.ge
 exact⟨Module.Finite.of_basis zB,by rw[Module.finrank_eq_card_basis zB,Fintype.card_coe,r]⟩
private lemma gY :
  Irreducible (aV (X 0 : MvPolynomial (Fin 3) ℂ) * aX + aV (X 1 * X 2)) := by
 let q:Polynomial (MvPolynomial (Fin 3) ℂ):=aV (X 0)*aX+aV (X 1*X 2)
 have l:(X 0:MvPolynomial (Fin 3) ℂ)≠0:=MvPolynomial.X_ne_zero 0
 have v (p:Polynomial (MvPolynomial (Fin 3) ℂ)) (hp:q=p):p.coeff 1=X 0:=by
  simpa only[q,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_one,
   Polynomial.coeff_C_succ,mul_one,add_zero] using Y (fun r=>r.coeff 1) hp.symm
 have Q:q.natDegree=1:=Polynomial.natDegree_linear l
 exact irreducible_iff.mpr
  ⟨fun hu=>absurd (Polynomial.natDegree_eq_zero_of_isUnit hu) (by rw[Q];norm_num1),fun f g c=>by
   have A:f≠0:=fun h =>
    l (by simpa only[h,zero_mul,Polynomial.coeff_zero] using (v _ c).symm)
   have H:g≠0:=fun h =>
    l (by simpa only[h,mul_zero,Polynomial.coeff_zero] using (v _ c).symm)
   have ab:f.natDegree+g.natDegree=1:=by rw[<-Polynomial.natDegree_mul A H,<-c,Q]
   have o (a b:Polynomial (MvPolynomial (Fin 3) ℂ)) (hab:q=a*b)
      (ha:a.natDegree=0):IsUnit a:=by
    rw[Polynomial.eq_C_of_natDegree_eq_zero ha] at hab ⊢
    have h1:a.coeff 0*b.coeff 1=X 0:=by simpa only[Polynomial.coeff_C_mul] using v _ hab
    have J:a.coeff 0*b.coeff 0=X 1*X 2:=by
      simpa only[q,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_zero,
       Polynomial.coeff_C_zero,mul_zero,zero_add] using Y (fun r=>r.coeff 0) hab.symm
    let ψ := finSuccEquiv ℂ 2
    have hψ : ψ (a.coeff 0) * ψ (b.coeff 1)=aX:=by
      simpa only[ψ,map_mul,finSuccEquiv_apply,eval₂Hom_X',Fin.cases_zero]
       using Y ψ h1
    have M : ψ (a.coeff 0)≠0 :=left_ne_zero_of_mul (fun e=>Polynomial.X_ne_zero (hψ.symm.trans e))
    have N : ψ (b.coeff 1)≠0 :=right_ne_zero_of_mul (fun e=>Polynomial.X_ne_zero (hψ.symm.trans e))
    have am:(ψ (a.coeff 0)).natDegree+(ψ (b.coeff 1)).natDegree=1:=by
      rw[<-Polynomial.natDegree_mul M N,hψ,Polynomial.natDegree_X]
    have uc (p r:Polynomial (MvPolynomial (Fin 2) ℂ)) (hpr:p*r=aX)
       (hp:p.natDegree=0):IsUnit p:=by
      rw[Polynomial.eq_C_of_natDegree_eq_zero hp] at hpr ⊢
      exact (IsUnit.of_mul_eq_one _ (by
       simpa only[Polynomial.coeff_C_mul,Polynomial.coeff_X_one] using
        Y (fun t=>t.coeff 1) hpr)).map aV
    rcases (show (ψ (a.coeff 0)).natDegree=0∨(ψ (b.coeff 1)).natDegree=0 by omega) with
      h | h
    · exact ((MulEquiv.isUnit_map ψ.toMulEquiv).mp (uc _ _ hψ h)).map aV
    · rcases (MulEquiv.isUnit_map ψ.toMulEquiv).mp
        (uc _ _ ((mul_comm _ _).trans hψ) h) with⟨w,hw⟩
      have P:eval ![0,1,1] (a.coeff 0)=0:=by
       have:=Y (fun p=>eval ![0,1,1] (p * ↑w⁻¹)) h1
       simp only[mul_assoc,<-hw,Units.mul_inv,mul_one,map_mul,eval_X,aB,zero_mul] at this;exact this
      have he:=Y (eval ![0,1,1]) J
      simp only[map_mul,eval_X,aH,Matrix.cons_val,P,mul_one,zero_mul,zero_ne_one] at he
   exact (show f.natDegree=0∨g.natDegree=0 by omega).imp (o f g c)
    (o g f (c.trans (mul_comm f g)))⟩
private lemma fG : Prime ac := by
 rw[<-UniqueFactorizationMonoid.irreducible_iff_prime]
 let u:Fin 4->U:=![X 0+X 1,C I*(X 0-X 1),X 2+X 3,C I*(X 2-X 3)]
 let v:Fin 4->U:=![C 2⁻¹*(X 0-C I*X 1),C 2⁻¹*(X 0+C I*X 1),C 2⁻¹*(X 2-C I*X 3),C 2⁻¹*(X 2+C I*X 3)]
 have h:(aG u).comp (aG v)=AlgHom.id ℂ U:=MvPolynomial.algHom_ext fun i =>
  bz fun x=>by
   rw[AlgHom.comp_apply,AlgHom.id_apply,bx,show aG v (X i)=v i from aeval_X v i]
   match i with
   | 0 =>
     simp only[u,v,aB,aH,ar,aO,a_,aA,be]
     linear_combination (2⁻¹ : ℂ)*(x 1-x 0)*I_sq
   | 1 =>
     simp only[u,v,aB,aH,ar,aO,a_,aA,be]
     linear_combination (2⁻¹ : ℂ)*(x 0-x 1)*I_sq
   | 2 =>
     simp only[u,v,Matrix.cons_val,ar,aO,a_,aA,be]
     linear_combination (2⁻¹ : ℂ)*(x 3-x 2)*I_sq
   | 3 =>
     simp only[u,v,Matrix.cons_val,ar,aO,a_,aA,be]
     linear_combination (2⁻¹ : ℂ)*(x 2-x 3)*I_sq
 have l:(aG v).comp (aG u)=AlgHom.id ℂ U:=MvPolynomial.algHom_ext fun i =>
  bz fun x=>by
   rw[AlgHom.comp_apply,AlgHom.id_apply,bx,show aG u (X i)=u i from aeval_X u i]
   match i with
   | 0 =>
     simp only[u,v,aB,aH,ar,aO,a_,aA,be];ring1
   | 1 =>
     simp only[u,v,aB,aH,ar,aO,a_,aA,be]
     linear_combination -x 1*I_sq
   | 2 =>
     simp only[u,v,Matrix.cons_val,ar,aO,a_,aA,be];ring1
   | 3 =>
     simp only[u,v,Matrix.cons_val,ar,aO,a_,aA,be]
     linear_combination -x 3*I_sq
 let φ : U ≃ₐ[ℂ] Polynomial (MvPolynomial (Fin 3) ℂ) :=
  (AlgEquiv.ofAlgHom (aG u) (aG v) h l).trans (finSuccEquiv ℂ 3)
 let q:Polynomial (MvPolynomial (Fin 3) ℂ):=aV (X 0)*aX+aV (X 1*X 2)
 have o : φ (C 4⁻¹*ac)=q:=by
  have r:aG u (C 4⁻¹*ac)=X 0*X 1+X 2*X 3:=bz fun x=>by
   rw[bx];simp only[u,map_mul,map_add,map_sub,eval_C,eval_X,ac,cW.1,aB,aH,Matrix.cons_val]
   linear_combination (4⁻¹ : ℂ)*((x 0-x 1)^2+(x 2-x 3)^2)*I_sq
  rw[AlgEquiv.trans_apply,AlgEquiv.ofAlgHom_apply,r]
  have s (j:Fin 3):finSuccEquiv ℂ 3 (X j.succ)=aV (X j):=finSuccEquiv_X_succ (j:=j)
  rw[map_add,map_mul,map_mul,finSuccEquiv_X_zero,
   show (1:Fin 4)=Fin.succ 0 from rfl,show (2:Fin 4)=Fin.succ 1 from rfl,
   show (3:Fin 4)=Fin.succ 2 from rfl,s 0,s 1,s 2,<-Polynomial.C_mul,mul_comm aX]
 have c:IsUnit (C (4:ℂ):U):=(Ne.isUnit (by norm_num1:(4:ℂ)≠0)).map C
 have A:C (4:ℂ)*(C 4⁻¹*ac)=ac:=by rw[<-mul_assoc,<-C_mul];norm_num1;exact one_mul _
 rw[<-A]
 exact (associated_unit_mul_left _ _ c).irreducible_iff.mpr
  ((MulEquiv.irreducible_iff φ.toMulEquiv).mp (o.symm▸gY))
private def fh (a : Fin 2 × Fin 2) : Fin 4:=⟨2*a.1.1+a.2.1,by omega⟩
private def eT (a c : Fin 2 × Fin 2) : Fin 2 × Fin 2 :=
 (⟨(a.1.1+c.1.1) % 2,Nat.mod_lt _ (by omega)⟩,⟨(a.2.1+c.2.1) % 2,Nat.mod_lt _ (by omega)⟩)
private def er (ab : (Fin 2 × Fin 2) × (Fin 2 × Fin 2)) : Bool :=
 (ab.1.1.1*ab.2.1.1+ab.1.2.1*ab.2.2.1) % 2 == 0
private def bn : Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) :=
 filter (fun ab=>er ab=true) univ
private noncomputable def au (a b : Fin 2 × Fin 2) : U:=∑ c:Fin 2 × Fin 2,
  C ((-1:ℂ)^(b.1.1*c.1.1+b.2.1*c.2.1))*X (fh (eT a c))*X (fh c)
private noncomputable def dv (k : ℕ) : U :=
 C (1/4:ℂ)*∑ ab∈bn,au ab.1 ab.2^k
private noncomputable def bN : U:=dv 6
private noncomputable def bs : U:=dv 12
private noncomputable def cv : U:=∏ ab∈bn,au ab.1 ab.2
private lemma fH : bn = {((0,0),(0,0)),((0,0),(0,1)),((0,0),(1,0)),
   ((0,0),(1,1)),((0,1),(0,0)),((0,1),(1,0)),((1,0),(0,0)),((1,0),(0,1)),
   ((1,1),(0,0)),((1,1),(1,1))} := by
 ext x;constructor<;>intro h
 · rcases x with⟨⟨a,b⟩,⟨c,d⟩⟩;have l:=(mem_filter.mp h).2
   rcases bD a with rfl | rfl<;>rcases bD b with rfl | rfl <;>
    rcases bD c with rfl | rfl<;>rcases bD d with rfl | rfl <;>
    first | exact absurd l Bool.false_ne_true |
     simp only[mem_insert,mem_singleton,or_true,true_or]
 · simp only[mem_insert,mem_singleton] at h
   rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
private lemma dc (x : Fin 4 -> ℂ) :
  (∀ f : U -> ℂ, (∑ ab ∈ bn, f (au ab.1 ab.2)) = f (au (0, 0) (0,
   0)) + f (au (0, 0) (0, 1)) + f (au (0, 0) (1, 0)) + f (au (0,
   0) (1, 1)) + f (au (0, 1) (0, 0)) + f (au (0, 1) (1,
   0)) + f (au (1, 0) (0, 0)) + f (au (1, 0) (0, 1)) + f (au (1,
   1) (0, 0)) + f (au (1, 1) (1, 1))) ∧
  eval x (au (0, 0) (0, 0)) = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 ∧
  eval x (au (0, 0) (0, 1)) = x 0 ^ 2 - x 1 ^ 2 + x 2 ^ 2 - x 3 ^ 2 ∧
  eval x (au (0, 0) (1, 0)) = x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2 ∧
  eval x (au (0, 0) (1, 1)) = x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 + x 3 ^ 2 ∧
  eval x (au (0, 1) (0, 0)) = 2 * (x 0 * x 1 + x 2 * x 3) ∧
  eval x (au (0, 1) (1, 0)) = 2 * (x 0 * x 1 - x 2 * x 3) ∧
  eval x (au (1, 0) (0, 0)) = 2 * (x 0 * x 2 + x 1 * x 3) ∧
  eval x (au (1, 0) (0, 1)) = 2 * (x 0 * x 2 - x 1 * x 3) ∧
  eval x (au (1, 1) (0, 0)) = 2 * (x 0 * x 3 + x 1 * x 2) ∧
  eval x (au (1, 1) (1, 1)) = 2 * (x 0 * x 3 - x 1 * x 2) := by
 have c:(⟨2,by omega⟩:Fin 4)=2:=rfl;have h:(⟨3,by omega⟩:Fin 4)=3:=rfl
 refine⟨fun f=>by
   rw[fH];simp only[sum_insert,sum_singleton,mem_insert,mem_singleton,cn,
    Fin.zero_ne_one,one_ne_zero,and_false,false_and,or_self,not_false_eq_true];ring1,
  ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 all_goals
  rw[au,eP,Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only[ar,aA,be,eT,fh,bw,aZ,Fin.zero_eta,Fin.mk_one,Nat.reduceMul,Nat.reduceAdd,Nat.reduceMod,
   pow_zero,pow_one,even_two.neg_one_pow,c,h];ring1
private lemma gZ {R : Type*} [CommRing R] (z0 z1 z2 E P2 P3 : R)
  (c : z0 + z1 + z2 = E) (h : z0 * z1 + z0 * z2 + z1 * z2 = P2) (l : z0 * z1 * z2 = P3)
  (m : ℕ) : z0^(m+3)+z1^(m+3)+z2^(m+3)=E*(z0^(m+2)+z1^(m+2) +
   z2^(m+2))-P2*(z0^(m+1)+z1^(m+1)+z2^(m+1)) +
   P3*(z0^m+z1^m+z2^m) := by
 have o:z0^3-E*z0^2+P2*z0-P3=0:=by rw[<-c,<-h,<-l];ring1
 have q:z1^3-E*z1^2+P2*z1-P3=0:=by rw[<-c,<-h,<-l];ring1
 have r:z2^3-E*z2^2+P2*z2-P3=0:=by rw[<-c,<-h,<-l];ring1
 rw[pow_add z0 m 3,pow_add z1 m 3,pow_add z2 m 3,pow_add z0 m 2,pow_add z1 m 2,
  pow_add z2 m 2,pow_add z0 m 1,pow_add z1 m 1,pow_add z2 m 1,pow_one,pow_one,pow_one]
 linear_combination z0^m*o+z1^m*q+z2^m*r
private lemma g5 {R : Type*} [CommRing R] (z0 z1 z2 E P2 P3 : R)
  (c : z0 + z1 + z2 = E) (l : z0 * z1 + z0 * z2 + z1 * z2 = P2) (o : z0 * z1 * z2 = P3) :
  let s2 := E ^ 2 - 2 * P2
  let s3 := E ^ 3 - 3 * E * P2 + 3 * P3
  let s4 := E * s3 - P2 * s2 + P3 * E
  let s5 := E * s4 - P2 * s3 + P3 * s2
  let s6 := E * s5 - P2 * s4 + P3 * s3
  z0 ^ 2 + z1 ^ 2 + z2 ^ 2 = s2 ∧ z0 ^ 3 + z1 ^ 3 + z2 ^ 3 = s3 ∧
  z0 ^ 4 + z1 ^ 4 + z2 ^ 4 = s4 ∧ z0 ^ 5 + z1 ^ 5 + z2 ^ 5 = s5 ∧
  z0 ^ 6 + z1 ^ 6 + z2 ^ 6 = s6 := by
 have q:=gZ z0 z1 z2 E P2 P3 c l o;have r:z0^2+z1^2+z2^2=E^2-2*P2:=by rw[<-c,<-l];ring1
 have v:z0^3+z1^3+z2^3=E^3-3*E*P2+3*P3:=by
  have h:=q 0;simp only[zero_add,pow_one,pow_zero,r,c] at h;refine h.trans (by ring1)
 have A:=q 1;simp only[v,r,pow_one,c] at A
 have H:=q 2;simp only[A,v,r] at H;have J:=q 3;simp only[H,A,v] at J;exact⟨r,v,A,H,J⟩
private def cF {R : Type*} [CommRing R] (A E2 E3 F : R) : R :=
 let zU:=A^2-4*E2;let P2:=A*E3-4*F;let P3:=F*zU+E3^2
 let s2:=E2^2-2*P2;let s3:=E2^3-3*E2*P2+3*P3
 let s4:=E2*s3-P2*s2+P3*E2;let s5:=E2*s4-P2*s3+P3*s2
 let s6:=E2*s5-P2*s4+P3*s3
 A^12+(3*zU^6+24*zU^5*E2+240*zU^4*s2 +
  1280*zU^3*s3+3840*zU^2*s4+6144*zU*s5+4096*s6) +
  8192*(s6+60*F*s4+240*F^2*s2+192*F^3)
private lemma g6 {R : Type*} [CommRing R] (A E2 E3 F : R) :
  let zU := A ^ 2 - 4 * E2; let W := A ^ 3 - 8 * A * E2 + 48 * E3; let w8 := zU ^ 2 + 192 * F
  let p4 := A ^ 4 + 2 * w8 - A * W
  let p6 := 16 * zU * (zU ^ 2 - 576 * F) + A ^ 6 - 12 * A ^ 2 * w8 - 18 * A ^ 3 * W - 3 * W ^ 2
  288 * cF A E2 E3 F =
  891 * A ^ 12 - 1188 * A ^ 8 * p4 - 1782 * A ^ 6 * W ^ 2 +
   396 * A ^ 4 * p4 ^ 2 + 132 * A ^ 2 * p4 * W ^ 2 + 176 * p4 ^ 3 +
   11 * W ^ 4 - 88 * A ^ 3 * W * p6 - p6 ^ 2 := by
 intro zU W w8 p4 p6
 have c:cF A E2 E3 0=4*A^12-12*A^10*zU+30*A^8*zU^2 -
   40*A^6*zU^3+30*A^4*zU^4-12*A^2*zU^5+4*zU^6 +
   E3*(-288*A^9+672*A^7*zU-1248*A^5*zU^2+672*A^3*zU^3 -
   288*A*zU^4+E3*(8064*A^6-7680*A^4*zU+10368*A^2*zU^2 +
   768*zU^3+E3*(-61440*A^3+6144*A*zU+36864*E3))):=by
  dsimp only[cF,zU];ring1
 have h:cF A E2 E3 F-cF A E2 E3 0=F*(3072*A^8-9216*A^6*zU +
   14976*A^4*zU^2-6912*A^2*zU^3+3840*zU^4+E3*(-178176*A^5 +
   258048*A^3*zU-172032*A*zU^2+E3*(1916928*A^2-442368*zU)) +
   F*(724992*A^4-688128*A^2*zU+245760*zU^2-12976128*A*E3 +
   34603008*F)):=by dsimp only[cF,zU];ring1
 have l:A^3-8*A*E2+48*E3=2*A*zU-A^3+48*E3:=by dsimp only[zU];ring1
 have o:cF A E2 E3 F=cF A E2 E3 0+(cF A E2 E3 F-cF A E2 E3 0):=by ring1
 have q:288*cF A E2 E3 F=_:=Y (288 * ·) ((o.trans (Y (_ + ·) h)).trans
  (Y (· + _) c))
 rw[q];dsimp only[p4,p6,w8,W];rw[l];clear q;clear c h l o;clear_value zU;generalize zU=u;ring1
private lemma g7 (A E2 E3 F : ℂ) :
  let zU := A ^ 2 - 4 * E2; let W := A ^ 3 - 8 * A * E2 + 48 * E3; let w8 := zU ^ 2 + 192 * F
  let p4 := (1 / 2 : ℂ) * A ^ 4 + w8 - (1 / 2 : ℂ) * A * W
  let p6 := zU * (zU ^ 2 - 576 * F) + (1 / 16 : ℂ) * A ^ 6 -
    (3 / 4 : ℂ) * A ^ 2 * w8 - (9 / 8 : ℂ) * A ^ 3 * W - (3 / 16 : ℂ) * W ^ 2
  (1 / 4 : ℂ) * cF A E2 E3 F =
  99 / 128 * A ^ 12 + -33 / 16 * A ^ 8 * p4 + -99 / 64 * A ^ 6 * W ^ 2 +
    11 / 8 * A ^ 4 * p4 ^ 2 + 11 / 48 * A ^ 2 * p4 * W ^ 2 + 11 / 9 * p4 ^ 3 +
    11 / 1152 * W ^ 4 + -11 / 9 * A ^ 3 * W * p6 + -2 / 9 * p6 ^ 2 := by
 intro zU W w8 p4 p6
 have k (x a w p q r s:ℂ) (hp:q=2*p) (hr:s=16*r)
    (e:288*x=891*a^12-1188*a^8*q-1782*a^6*w^2 +396*a^4*q^2+132*a^2*q*w^2+176*q^3 +
     11*w^4-88*a^3*w*s-s^2) :
    (1/4:ℂ)*x=99/128*a^12 + -33/16*a^8*p + -99/64*a^6*w^2 +11/8*a^4*p^2+11/48*a^2*p*w^2+11/9*p^3 +
     11/1152*w^4 + -11/9*a^3*w*r + -2/9*r^2:=by
  have c:q^2=4*p^2:=by rw[hp];ring1
  have h:q^3=8*p^3:=by rw[hp];ring1
  have l:s^2=256*r^2:=by rw[hr];ring1
  rw[c,h,l,hp,hr] at e
  generalize a^12=b0,a^8=b1,a^6*w^2=b2,a^4=b3,a^2=b4,
    p^3=b5,w^4=b6,a^3*w=b7,r^2=b8,p^2=b9,w^2=d0 at e ⊢
  linear_combination e/1152
 exact k (cF A E2 E3 F) A W p4 (A^4+2*w8-A*W) p6
  (16*zU*(zU^2-576*F)+A^6-12*A^2*w8-18*A^3*W-3*W^2)
  (by dsimp only[p4];clear_value w8 W;ring1)
  (by dsimp only[p6];clear_value zU W w8;ring1) (g6 A E2 E3 F)
private lemma g8 {R : Type*} [CommRing R] (zU z0 z1 z2 : R) : (zU+4*z0)^6+(zU+4*z1)^6+(zU+4*z2)^6 =
  3*zU^6+24*zU^5*(z0+z1+z2)+240*zU^4*(z0^2+z1^2+z2^2) +
  1280*zU^3*(z0^3+z1^3+z2^3)+3840*zU^2*(z0^4+z1^4+z2^4) +
  6144*zU*(z0^5+z1^5+z2^5)+4096*(z0^6+z1^6+z2^6) := by
 have g (z:R):(zU+4*z)^6=zU^6+24*zU^5*z+240*zU^4*z^2 +
  1280*zU^3*z^3+3840*zU^2*z^4+6144*zU*z^5+4096*z^6:=by ring1
 linear_combination g z0+g z1+g z2
private lemma fI (f : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) -> ℂ) : ∏ ab∈bn,f ab =
  f ((0,0),(0,0))*(f ((0,0),(0,1))*(f ((0,0),(1,0))*(f ((0,0),(1,1)) *
   (f ((0,1),(0,0))*(f ((0,1),(1,0))*(f ((1,0),(0,0))*(f ((1,0),(0,1)) *
    (f ((1,1),(0,0))*f ((1,1),(1,1)))))))))) := by
 rw[fH];simp only[prod_insert,prod_singleton,mem_insert,mem_singleton,cn,
  Fin.zero_ne_one,one_ne_zero,and_false,false_and,or_self,not_false_eq_true]
private lemma g9 (E1 E2 E3 E4 : ℂ) :
  let u := E1 ^ 2 - 4 * E2; let w6 := E1 ^ 3 - 8 * E1 * E2 + 48 * E3
  let w8 := u ^ 2 + 192 * E4; let p4 := (1 / 2 : ℂ) * E1 ^ 4 + w8 - (1 / 2 : ℂ) * E1 * w6
  let p6 := u * (u ^ 2 - 576 * E4) + (1 / 16 : ℂ) * E1 ^ 6 - (3 / 4 : ℂ) * E1 ^ 2 * w8 -
    (9 / 8 : ℂ) * E1 ^ 3 * w6 - (3 / 16 : ℂ) * w6 ^ 2
  64 * E1 * (E1 ^ 3 - 4 * E1 * E2 + 8 * E3) * (E1 ^ 2 * E4 - E3 ^ 2) =
    -1 / 8 * E1 ^ 7 * w6 + 1 / 18 * E1 ^ 3 * p4 * w6 +
     -1 / 216 * E1 * w6 ^ 3 + -2 / 27 * E1 ^ 4 * p6 := by
 have h:∀ {R:Type} [CommRing R] (a b c d:R),let u:=a^2-4*b;let w:=a^3-8*a*b+48*c
    let v:=u^2+192*d;let q:=a^4+2*v-a*w
    let r:=16*u*(u^2-576*d)+a^6-12*a^2*v-18*a^3*w-3*w^2
    13824*a*(a^3-4*a*b+8*c)*(a^2*d-c^2) =
     -27*a^7*w+6*a^3*q*w-a*w^3-a^4*r:=fun a b c d=>by
  intro u w v q r;have l:a^3-8*a*b+48*c=2*a*u-a^3+48*c:=by dsimp only[u];ring1
  have o:a^3-4*a*b+8*c=a*u+8*c:=by dsimp only[u];ring1
  dsimp only[q,r,v,w];rw[o,l];clear l o;clear_value u;ring1
 intro u w6 w8 p4 p6
 have k (x y z a w p q r s:ℂ) (hp:q=2*p) (hr:s=16*r)
    (e:13824*x*y*z = -27*a^7*w+6*a^3*q*w-a*w^3-a^4*s) :
    64*x*y*z = -1/8*a^7*w+1/18*a^3*p*w + -1/216*a*w^3 +
     -2/27*a^4*r:=by rw[hp,hr] at e;linear_combination e/216
 exact k _ _ _ E1 w6 p4 (E1^4+2*w8-E1*w6) p6
  (16*u*(u^2-576*E4)+E1^6-12*E1^2*w8-18*E1^3*w6-3*w6^2)
  (by dsimp only[p4];clear_value w8 w6;ring1)
  (by dsimp only[p6];clear_value u w8 w6;ring1) (h E1 E2 E3 E4)
private def fi {R : Type*} [CommRing R] (a b c d : R) : R :=
 (a+b+c+d)^6+(a-b+c-d)^6+(a+b-c-d)^6+(a-b-c+d)^6 +
  128*((a*b+c*d)^3+12*(a*b+c*d)*(a*b*(c*d))) +
  128*((a*c+b*d)^3+12*(a*c+b*d)*(a*c*(b*d))) +
  128*((a*d+b*c)^3+12*(a*d+b*c)*(a*d*(b*c)))
private lemma gi {R : Type*} [CommRing R] (a b c d : R) :
  let s := a + b + c + d; let q := a * b + a * c + a * d + b * c + b * d + c * d
  let r := a * b * c + a * b * d + a * c * d + b * c * d; let g := a * b * c * d
  let u := a * b + c * d; let v := a * c + b * d; let t := a * d + b * c
  u * (v + t) + v * t = s * r - 4 * g ∧ u * v * t = r ^ 2 + g * (s ^ 2 - 4 * q) := by
 intro s q r g u v t;set x:=a+b;set y:=c+d;set m:=a*b;set n:=c*d
 have l:v*t=m*(y^2-2*n)+n*(x^2-2*m):=by dsimp only[v,t,x,y,m,n];ring1
 have h:v+t=x*y∧s=x+y∧q=m+n+x*y∧r=m*y+n*x∧g=m*n :=
  ⟨by ring1,by ring1,by ring1,by ring1,by ring1⟩
 rw[show u*v*t=u*(v*t) from mul_assoc u v t,l,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
  h.2.2.2.2];change (m+n)*_+_=_ ∧ (m+n)*_=_
 clear l h;clear_value x y m n;exact⟨by ring1,by ring1⟩
private lemma g_ {R : Type*} [CommRing R] (a b c d : R) :
  let s := a + b + c + d; let q := a * b + a * c + a * d + b * c + b * d + c * d
  let r := a * b * c + a * b * d + a * c * d + b * c * d
  let w := s ^ 3 - 8 * s * q + 48 * r
  4 * fi a b c d = -5 * s ^ 6 + 10 * s ^ 2 *
    (s ^ 4 + 2 * ((s ^ 2 - 4 * q) ^ 2 + 192 * (a * b * c * d)) - s * w) + w ^ 2 := by
 intro s q r w;dsimp only[fi]
 set u:=a*b+c*d;set v:=a*c+b*d;set t:=a*d+b*c;set g:=a*b*c*d
 have h:(a-b+c-d)^2=s^2-4*q+4*v ∧(a+b-c-d)^2=s^2-4*q+4*u ∧
    (a-b-c+d)^2=s^2-4*q+4*t:=⟨by ring1,by ring1,by ring1⟩
 have l:=gi a b c d;have o:u+v+t=q:=by ring1
 have A:u+v+t=q∧u^2+v^2+t^2=q^2-2*(s*r-4*g) ∧u^3+v^3+t^3=q^3-3*q*(s*r-4*g) +3*(r^2+g*(s^2-4*q)):=⟨o,
  by linear_combination (u+v+t+q)*o-2*l.1,
  by linear_combination ((u+v+t)^2+(u+v+t)*q+q^2 -
    3*(u*(v+t)+v*t))*o-3*q*l.1+3*l.2⟩
 have H:(a-b+c-d)^6+(a+b-c-d)^6+(a-b-c+d)^6 +128*(u^3+12*u*(a*b*(c*d)))+128*(v^3+12*v*(a*c*(b*d))) +
    128*(t^3+12*t*(a*d*(b*c)))=3*(s^2-4*q)^3 +
    12*(s^2-4*q)^2*(u+v+t)+48*(s^2-4*q)*(u^2+v^2+t^2) +
    192*(u^3+v^3+t^3)+1536*g*(u+v+t):=by
  rw[show (6:ℕ)=2*3 from rfl,pow_mul,pow_mul,pow_mul,h.1,h.2.1,h.2.2,
    show a*b*(c*d)=g by ring1,show a*c*(b*d)=g by ring1,
    show a*d*(b*c)=g by ring1]
  set z:=s^2-4*q;clear_value z u v t g;ring1
 rw[show (a+b+c+d)^6+(a-b+c-d)^6+(a+b-c-d)^6+(a-b-c+d)^6 +
    128*(u^3+12*u*(a*b*(c*d)))+128*(v^3+12*v*(a*c*(b*d))) +
    128*(t^3+12*t*(a*d*(b*c)))=s^6+(3*(s^2-4*q)^3 +
    12*(s^2-4*q)^2*(u+v+t)+48*(s^2-4*q)*(u^2+v^2+t^2) +
    192*(u^3+v^3+t^3)+1536*g*(u+v+t)) by rw[<-H];ring1,
  A.1,A.2.1,A.2.2,show w=s^3-8*s*q+48*r from rfl]
 clear_value s q r g;ring1
private lemma hO (s0 s1 s2 s3 : ℂ) :
  let e1 := s0 + s1 + s2 + s3
  let e2 := s0 * s1 + s0 * s2 + s0 * s3 + s1 * s2 + s1 * s3 + s2 * s3
  let e3 := s0 * s1 * s2 + s0 * s1 * s3 + s0 * s2 * s3 + s1 * s2 * s3
  let w6 := e1 ^ 3 - 8 * e1 * e2 + 48 * e3
  (1 / 4 : ℂ) * fi s0 s1 s2 s3 = -5 / 16 * e1 ^ 6 + 5 / 4 * e1 ^ 2 *
    ((1 / 2 : ℂ) * e1 ^ 4 + ((e1 ^ 2 - 4 * e2) ^ 2 + 192 * (s0 * s1 * s2 * s3)) -
     (1 / 2 : ℂ) * e1 * w6) + 1 / 16 * w6 ^ 2 := by
 intro e1 e2 e3 w6
 have k (x s p q w:ℂ) (hp:q=2*p) (e:4*x = -5*s^6+10*s^2*q+w^2) :
    (1/4:ℂ)*x = -5/16*s^6+5/4*s^2*p+1/16*w^2:=by
  rw[hp] at e;linear_combination e/16
 exact k (fi s0 s1 s2 s3) e1 _
  (e1^4+2*((e1^2-4*e2)^2+192*(s0*s1*s2*s3))-e1*w6) w6
  (by generalize s0*s1*s2*s3=e4;clear_value e1 e2 w6;ring1) (g_ s0 s1 s2 s3)
private lemma hU {R : Type*} [CommRing R] (b0 b1 b2 A E2 E3 F : R)
  (c : b0 + b1 + b2 = E2) (h : b0 * b1 + b0 * b2 + b1 * b2 = A * E3 - 4 * F)
  (l : b0 * b1 * b2 = F * (A ^ 2 - 4 * E2) + E3 ^ 2) :
  let u := A ^ 2 - 4 * E2
  A ^ 12 + ((u + 4 * b0) ^ 6 + (u + 4 * b1) ^ 6 + (u + 4 * b2) ^ 6) +
   8192 * ((b0 ^ 6 + b1 ^ 6 + b2 ^ 6) + 60 * F * (b0 ^ 4 + b1 ^ 4 + b2 ^ 4) +
    240 * F ^ 2 * (b0 ^ 2 + b1 ^ 2 + b2 ^ 2) + 192 * F ^ 3) = cF A E2 E3 F := by
 intro u;rcases g5 b0 b1 b2 E2 _ _ c h l with⟨s2,s3,s4,s5,s6⟩;rw[g8 u b0 b1 b2,c,s2,s3,s4,s5,s6];rfl
private lemma hV : cv=C (-1/8:ℂ)*ac^7*al +
  C (1/18:ℂ)*ac^3*an*al +
  C (-1/216:ℂ)*ac*al^3 +
  C (-2/27:ℂ)*ac^4*az:=bz fun x=>by
 rcases dc x with⟨_,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩
 rw[cv,map_prod,fI,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
 let s0:=x 0^2;let s1:=x 1^2;let s2:=x 2^2;let s3:=x 3^2
 let e1:=s0+s1+s2+s3
 let e2:=s0*s1+s0*s2+s0*s3+s1*s2+s1*s3+s2*s3
 let e3:=s0*s1*s2+s0*s1*s3+s0*s2*s3+s1*s2*s3
 let e4:=s0*s1*s2*s3
 have h123:(s0-s1+s2-s3)*(s0+s1-s2-s3)*(s0-s1-s2+s3) =
   e1^3-4*e1*e2+8*e3 :=
  (fun {R:Type} [CommRing R] (a b c d:R)=>show (a-b+c-d)*(a+b-c-d) *
   (a-b-c+d)=(a+b+c+d)^3-4*(a+b+c+d) *
   (a*b+a*c+a*d+b*c+b*d+c*d) +
   8*(a*b*c+a*b*d+a*c*d+b*c*d) by ring1) s0 s1 s2 s3
 have h456:(s0*s1-s2*s3)*(s0*s2-s1*s3)*(s0*s3-s1*s2) =
   e1^2*e4-e3^2 :=
  (fun {R:Type} [CommRing R] (a b c d:R)=>show (a*b-c*d)*(a*c-b*d) *
   (a*d-b*c)=(a+b+c+d)^2*(a*b*c*d) -
   (a*b*c+a*b*d+a*c*d+b*c*d)^2 by ring1) s0 s1 s2 s3
 have hpr:(s0+s1+s2+s3)*((s0-s1+s2-s3)*((s0+s1-s2-s3)*((s0-s1-s2 +
  s3)*(2*(x 0*x 1+x 2*x 3)*(2*(x 0*x 1-x 2*x 3)*(2*(x 0*x 2 +
  x 1*x 3)*(2*(x 0*x 2-x 1*x 3)*(2*(x 0*x 3 +
  x 1*x 2)*(2*(x 0*x 3-x 1*x 2)))))))))) =
   64*e1*(e1^3-4*e1*e2+8*e3)*(e1^2*e4-e3^2) := by
  have k:∀ {R:Type} [CommRing R] (a b c d:R),let h:=a^2;let l:=b^2;let o:=c^2;let q:=d^2
    (h+l+o+q)*((h-l+o-q)*((h+l-o-q) *((h-l-o+q)*(2*(a*b+c*d)*(2*(a*b-c*d) *
     (2*(a*c+b*d)*(2*(a*c-b*d)*(2*(a*d+b*c) *
     (2*(a*d-b*c)))))))))) =
    64*(h+l+o+q)*((h-l+o-q)*(h+l-o-q) *(h-l-o+q))*((h*l-o*q)*(h*o-l*q) *
     (h*q-l*o)):=fun {R} _ a b c d=>by
   intro h l o q;have g (u v r:R):2*(u+v)*(2*(u-v)*r)=4*(u^2-v^2)*r:=by ring1
   have N (u v:R):2*(u+v)*(2*(u-v))=4*(u^2-v^2):=by ring1
   rw[g,g,N];simp only[mul_pow];dsimp only[h,l,o,q]
   generalize a^2=z0,b^2=z1,c^2=z2,d^2=z3;ring1
  exact (k (x 0) (x 1) (x 2) (x 3)).trans (by rw[h123,h456])
 rcases cW with⟨A,H,J,M⟩
 rcases d6 x e1 e2 e3 e4 (A x) (H x) (J x) (M x) with⟨f1,f2,f3,f4⟩;refine hpr.trans ?_
 simp only[aO,ar,aP,aA,f1,f2,f3,f4]
 generalize (e1:ℂ)=E1,(e2:ℂ)=E2,(e3:ℂ)=E3,(e4:ℂ)=E4;exact g9 E1 E2 E3 E4
private lemma es : dv 4=an ∧
   bN=C (-5/16:ℂ)*ac^6+C (5/4:ℂ)*ac^2*an +
    C (1/16:ℂ)*al^2 ∧
   bs=C (99/128:ℂ)*ac^12+C (-33/16:ℂ)*ac^8*an +
    C (-99/64:ℂ)*ac^6*al^2+C (11/8:ℂ)*ac^4*an^2 +
    C (11/48:ℂ)*ac^2*an*al^2+C (11/9:ℂ)*an^3 +
    C (11/1152:ℂ)*al^4+C (-11/9:ℂ)*ac^3*al*az +
    C (-2/9:ℂ)*az^2 ∧
   cv=C (-1/8:ℂ)*ac^7*al+C (1/18:ℂ)*ac^3*an*al +
    C (-1/216:ℂ)*ac*al^3 +
    C (-2/27:ℂ)*ac^4*az := by
 refine⟨bz fun x => ?_,bz fun x => ?_,bz fun x => ?_,hV⟩
 · rcases dc x with⟨hs,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩
   rcases gc x with⟨_,_,f3,_⟩;rw[dv,map_mul,eval_C,map_sum];simp_rw[map_pow]
   rw[hs (fun p=>eval x p^4),t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,f3]
   have k:∀ {R:Type} [CommRing R] (a b c d:R),let J:=a^2;let o:=b^2;let q:=c^2;let A:=d^2
     let l:=J+o+q+A
     let H:=J*o+J*q+J*A+o*q+o*A+q*A
     let M:=J*o*q+J*o*A+J*q*A+o*q*A
     (J+o+q+A)^4+(J-o+q-A)^4+(J+o-q-A)^4 +(J-o-q+A)^4+(2*(a*b+c*d))^4+(2*(a*b-c*d))^4 +
      (2*(a*c+b*d))^4+(2*(a*c-b*d))^4 +
      (2*(a*d+b*c))^4+(2*(a*d-b*c))^4 =
     2*l^4+4*((l^2-4*H)^2+192*(J*o*q*A)) -
      2*l*(l^3-8*l*H+48*M):=fun {R} _ a b c d=>by
    intro J o q A l H M
    have g (u v r:R):(2*(u+v))^4+((2*(u-v))^4+r) =
      32*((u^2)^2+6*u^2*v^2+(v^2)^2)+r:=by ring1
    have g0 (u v:R):(2*(u+v))^4+(2*(u-v))^4 =
      32*((u^2)^2+6*u^2*v^2+(v^2)^2):=by ring1
    simp only[add_assoc];rw[g,g,g0];simp only[mul_pow];dsimp only[l,H,M,J,o,q,A]
    generalize a^2=z0,b^2=z1,c^2=z2,d^2=z3;ring1
   have k2 (z a b c:ℂ) (e:z=2*a^4+4*b-2*a*c) :
     (1/4:ℂ)*z=(1/2:ℂ)*a^4+b-(1/2:ℂ)*a*c:=by
    linear_combination e/4
   exact k2 _ _ _ _ (k (x 0) (x 1) (x 2) (x 3))
 · rcases dc x with⟨hs,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩
   rcases gc x with⟨f1,f2,f3,_⟩;rw[bN,dv,map_mul,eval_C,map_sum];simp_rw[map_pow]
   rw[hs (fun p=>eval x p^6),t0,t1,t2,t3,t4,t5,t6,t7,t8,t9]
   have hp {R:Type} [CommRing R] (a b:R):(2*(a+b))^6+(2*(a-b))^6 =
     128*((a^2+b^2)^3+12*(a^2+b^2)*(a^2*b^2)):=by ring1
   simp only[aO,ar,aP,aA,f1,f2,f3]
   have h1:=hp (x 0*x 1) (x 2*x 3);have h2:=hp (x 0*x 2) (x 1*x 3);have h3:=hp (x 0*x 3) (x 1*x 2)
   have hrw:∀ a0 a1 a2 a3 p1 o p2 q p3 A r1 r2 r3:ℂ,
    p1+o=r1->p2+q=r2->p3+A=r3->a0+a1+a2+a3+p1+o+p2+q+p3 +
    A=a0+a1+a2+a3+r1+r2+r3 :=
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ l H M=>by linear_combination l+H+M
   rw[hrw _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3];simp only[mul_pow]
   generalize x 0^2=s0,x 1^2=s1,x 2^2=s2,x 3^2=s3;exact hO s0 s1 s2 s3
 · rcases dc x with⟨hs,t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩
   rw[bs,dv,map_mul,eval_C,map_sum];simp_rw[map_pow];rw[hs (fun p=>eval x p^12)]
   set s0:=x 0^2;set s1:=x 1^2;set s2:=x 2^2;set s3:=x 3^2
   set l:=s0+s1+s2+s3;set H:=s0*s1+s0*s2+s0*s3+s1*s2+s1*s3+s2*s3
   set M:=s0*s1*s2+s0*s1*s3+s0*s2*s3+s1*s2*s3;set e4:=s0*s1*s2*s3
   set b0:=s0*s1+s2*s3;set b1:=s0*s2+s1*s3;set b2:=s0*s3+s1*s2
   set u:=l^2-4*H
   have pR {R:Type} [CommRing R] (a b:R):(2*(a+b))^12+(2*(a-b))^12 =
     8192*((a^2+b^2)^6+60*(a^2+b^2)^4*(a^2*b^2) +
      240*(a^2+b^2)^2*(a^2*b^2)^2+64*(a^2*b^2)^3):=by
    have g (s d:R):(s+d)^6+(s-d)^6 =
     2*(s^6+15*s^4*d^2+15*s^2*d^4+d^6):=by ring1
    have h:=g (a^2+b^2) (2*a*b)
    rw[show a^2+b^2+2*a*b=(a+b)^2 by ring1,
     show a^2+b^2-2*a*b=(a-b)^2 by ring1,
     show (2*a*b)^2=4*(a^2*b^2) by ring1,
     show (2*a*b)^4=16*(a^2*b^2)^2 by ring1,
     show (2*a*b)^6=64*(a^2*b^2)^3 by ring1] at h
    simp only[mul_pow,<-pow_mul] at h ⊢; linear_combination 4096*h
   have qC:∀ z:ℂ,z^12=(z^2)^6:=fun z=>by ring1
   have lH:(1/4:ℂ)*(eval x (au (0,0) (0,0))^12+eval x (au (0,
    0) (0,1))^12+eval x (au (0,0) (1,0))^12+eval x (au (0,0) (1,
    1))^12+eval x (au (0,1) (0,0))^12+eval x (au (0,1) (1,
    0))^12+eval x (au (1,0) (0,0))^12+eval x (au (1,0) (0,
    1))^12+eval x (au (1,1) (0,0))^12+eval x (au (1,1) (1,
    1))^12)=(1/4:ℂ)*(l^12+((u+4*b0)^6+(u+4*b1)^6+(u +
    4*b2)^6)+8192*((b0^6+b1^6+b2^6)+60*e4*(b0^4+b1^4+b2^4) +
       240*e4^2*(b0^2+b1^2+b2^2)+192*e4^3)):=by
    have P:=pR (x 0*x 1) (x 2*x 3);have Q:=pR (x 0*x 2) (x 1*x 3);have ab:=pR (x 0*x 3) (x 1*x 2)
    have am:(s0-s1+s2-s3)^2=u+4*b1:=by dsimp only[u,l,H,b1];ring1
    have a4:(s0+s1-s2-s3)^2=u+4*b0:=by dsimp only[u,l,H,b0];ring1
    have a5:(s0-s1-s2+s3)^2=u+4*b2:=by dsimp only[u,l,H,b2];ring1
    rw[t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,qC (s0-s1+s2-s3),am,qC (s0+s1-s2-s3),a4,qC (s0-s1-s2+s3),a5]
    have hrw:∀ a0 a1 a2 a3 p1 o p2 q p3 A r1 r2 r3:ℂ,
     p1+o=r1->p2+q=r2->p3+A=r3->a0+a1+a2+a3+p1+o+p2+q+p3 +
     A=a0+(a1+a2+a3)+(r1+r2+r3) :=
     fun _ _ _ _ _ _ _ _ _ _ _ _ _ l H M=>by linear_combination l+H+M
    change (1/4:ℂ)*_=(1/4:ℂ)*_;congr 1;have a6:∀ a b:ℂ,(a*b)^2=a^2*b^2:=fun a b=>mul_pow a b 2
    simp only[a6] at P Q ab;rw[hrw _ _ _ _ _ _ _ _ _ _ _ _ _ P Q ab]
    dsimp only[b0,b1,b2,e4,s0,s1,s2,s3]
    generalize x 0^2=z0,x 1^2=z1,x 2^2=z2,x 3^2=z3
    have lN:∀ {R:Type} [CommRing R] (u0 u1 u2 f:R),
     8192*(u0^6+60*u0^4*f+240*u0^2*f^2+64*f^3)+8192*(u1^6 +
     60*u1^4*f+240*u1^2*f^2+64*f^3)+8192*(u2^6+60*u2^4*f +
     240*u2^2*f^2+64*f^3)=8192*(u0^6+u1^6+u2^6+60*f*(u0^4 +
     u1^4+u2^4)+240*f^2*(u0^2+u1^2+u2^2)+192*f^3) :=
     fun _ _ _ _=>by ring1
    have m4 (a b c d:ℂ):a*c*(b*d)=a*b*c*d:=by
     rw[mul_assoc a c,mul_left_comm c b d,<-mul_assoc,<-mul_assoc]
    have N (a b c d:ℂ):a^2*b^2*(c^2*d^2)=(a*b*(c*d))^2:=by simp only[mul_pow]
    rw[<-mul_assoc (z0*z1) z2 z3,m4 z0 z1 z2 z3,m4 z0 z1 z3 z2,mul_right_comm (z0*z1) z3 z2,
     N z0 z1 z2 z3,N z0 z2 z1 z3,N z0 z3 z1 z2,<-mul_assoc (z0*z1) z2 z3,m4 z0 z1 z2 z3,
     m4 z0 z1 z3 z2,mul_right_comm (z0*z1) z3 z2,lN]
    congr 2;rw[add_comm ((u+4*(z0*z2+z1*z3))^6)]
   rw[lH];set p2:=l*M-4*e4;set p3:=e4*u+M^2;have a7:b0+b1+b2=H:=by dsimp only[b0,b1,b2,H];ring1
   have a8:b0*b1+b0*b2+b1*b2=p2:=by dsimp only[b0,b1,b2,p2,l,M,e4];ring1
   have a9:b0*b1*b2=p3:=(gi s0 s1 s2 s3).2.trans (add_comm _ _)
   rw[hU b0 b1 b2 l H M e4 a7 a8 a9];rcases cW with⟨bd,b3,b4,b5⟩
   rcases d6 x l H M e4 (bd x) (b3 x) (b4 x) (b5 x) with⟨f1,f2,f3,f4⟩
   simp only[aO,ar,aP,aA,f1,f2,f3,f4]
   generalize (l:ℂ)=E1,(H:ℂ)=E2,(M:ℂ)=E3,(e4:ℂ)=E4;exact g7 E1 E2 E3 E4
private noncomputable def cj : Fin 4->U:=![an,az,cv,bs]
private lemma h_ : Function.Injective (aeval cj:U →ₐ[ℂ] U) := by
 rcases es with⟨_,_,q,cH⟩
 let c:U:=let w2:U:=X 0
  let w6:U:=X 1;let p4:U:=X 2
  let p6:U:=X 3
  C (99/128:ℂ)*w2^12+C (-33/16:ℂ)*w2^8*p4 +C (-99/64:ℂ)*w2^6*w6^2+C (11/8:ℂ)*w2^4*p4^2 +
    C (11/48:ℂ)*w2^2*p4*w6^2+C (11/9:ℂ)*p4^3 +
    C (11/1152:ℂ)*w6^4+C (-11/9:ℂ)*w2^3*w6*p6+C (-2/9:ℂ)*p6^2
 let l:U:=let w2:U:=X 0
  let w6:U:=X 1;let p4:U:=X 2
  let p6:U:=X 3
  C (-1/8:ℂ)*w2^7*w6+C (1/18:ℂ)*w2^3*p4*w6 +C (-1/216:ℂ)*w2*w6^3+C (-2/27:ℂ)*w2^4*p6
 let g:Fin 4->U:=![X 2,X 3,l,c]
 have o:(aeval cj:U →ₐ[ℂ] U)=(aeval aK).comp (aeval g):=by
  apply MvPolynomial.algHom_ext;intro i
  have r (k:Fin 4):(aeval aK:U →ₐ[ℂ] U) (X k)=aK k:=aeval_X aK k
  rw[AlgHom.comp_apply,aeval_X,aeval_X]
  match i with
  | 0=>exact (r 2).symm
  | 1=>exact (r 3).symm
  | 2 =>
    change cv=aeval aK l;rw[cH];simp only[l,map_add,map_mul,map_pow,r,algHom_C,algebraMap_eq];rfl
  | 3 =>
    change bs=aeval aK c;rw[q];simp only[c,map_add,map_mul,map_pow,r,algHom_C,algebraMap_eq];rfl
 rw[o,AlgHom.coe_comp];refine ff.comp (gf g ![1,1,0,0] ?_)
 let M:=Matrix.of fun i j:Fin 4=>eval (![1,1,0,0]:Fin 4->ℂ) (pderiv j (g i))
 have r0 (j:Fin 4):M 0 j=if j=2 then 1 else 0:=by
  change eval _ (pderiv j (X 2))=_;rw[pderiv_X,Pi.single_apply]
  by_cases h:j=2
  · rw[ai h.symm,ai h];exact map_one _
  · rw[ad (Ne.symm h),ad h];exact map_zero _
 have r1 (j:Fin 4):M 1 j=if j=3 then 1 else 0:=by
  change eval _ (pderiv j (X 3))=_;rw[pderiv_X,Pi.single_apply]
  by_cases h:j=3
  · rw[ai h.symm,ai h];exact map_one _
  · rw[ad (Ne.symm h),ad h];exact map_zero _
 have v:eval (![1,1,0,0]:Fin 4->ℂ) (X 0)=1:=eval_X 0
 have A:eval (![1,1,0,0]:Fin 4->ℂ) (X 1)=1:=eval_X 1
 have H:eval (![1,1,0,0]:Fin 4->ℂ) (X 2)=0:=eval_X 2
 have J:eval (![1,1,0,0]:Fin 4->ℂ) (X 3)=0:=eval_X 3;rcases d5 ![1,1,0,0] 0 with⟨a0,_,m0,p0,c0,q0⟩
 rcases d5 ![1,1,0,0] 1 with⟨a1,_,m1,p1,c1,q1⟩
 have N:M 3 0=0:=by
  change eval _ (pderiv 0 c)=_
  simp only[c,a0,m0,p0,c0,q0,ar,aP,aA,v,A,H,J,Fin.isValue,Fin.reduceEq,↓reduceIte];norm_num1
 have P:M 2 0 = -190/216:=by
  change eval _ (pderiv 0 l)=_
  simp only[l,a0,m0,p0,c0,q0,ar,aP,aA,v,A,H,J,Fin.isValue,Fin.reduceEq,↓reduceIte];norm_num1
 have Q:M 3 1 = -55/18:=by
  change eval _ (pderiv 1 c)=_
  simp only[c,a1,m1,p1,c1,q1,ar,aP,aA,v,A,H,J,Fin.isValue,Fin.reduceEq,↓reduceIte];norm_num1
 change M.det≠0;rw[M.det_succ_row_zero,Fin.sum_univ_four]
 simp[r0,r1,N,P,Q,det_fin_three,submatrix,Fin.succAbove]
private lemma ia : b_ cv=cv∧b_ bs=bs := by
 have c:∀ x:Fin 4->ℂ,let y:Fin 4->ℂ:=![x 0,x 1,I*x 2,I*x 3]
   (fun i=>eval x (b_ (X i)))=y ∧
   eval y (au (0,0) (0,0))=eval x (au (0,0) (1,0)) ∧
   eval y (au (0,0) (0,1))=eval x (au (0,0) (1,1)) ∧
   eval y (au (0,0) (1,0))=eval x (au (0,0) (0,0)) ∧
   eval y (au (0,0) (1,1))=eval x (au (0,0) (0,1)) ∧
   eval y (au (0,1) (0,0))=eval x (au (0,1) (1,0)) ∧
   eval y (au (0,1) (1,0))=eval x (au (0,1) (0,0)) ∧
   eval y (au (1,0) (0,0))=I*eval x (au (1,0) (0,0)) ∧
   eval y (au (1,0) (0,1))=I*eval x (au (1,0) (0,1)) ∧
   eval y (au (1,1) (0,0))=I*eval x (au (1,1) (0,0)) ∧
   eval y (au (1,1) (1,1))=I*eval x (au (1,1) (1,1)) :=
  fun x=>by
   intro y;rcases dc x with⟨_,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩
   rcases dc y with⟨_,b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
   change (fun _=>_)=_ ∧ _
   rw[b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,show y 0=x 0 from rfl,
    show y 1=x 1 from rfl,show y 2=I*x 2 from rfl,show y 3=I*x 3 from rfl]
   have o (u v:ℂ):I*u*(I*v) = -(u*v):=by rw[mul_mul_mul_comm,I_mul_I,neg_one_mul]
   simp only[mul_pow,I_sq,o]
   refine⟨by simp only[b_,aG,aeval_X];exact (bT x).1,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>ring1
 have h:b_ cv=cv:=bz fun x=>by
  rcases c x with⟨hy,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩
  let y:Fin 4->ℂ:=![x 0,x 1,I*x 2,I*x 3]
  have hy':(fun i=>eval x (b_ (X i)))=y:=hy;simp only[b_,aG,aeval_X] at hy'
  rw[b_,bx,hy',cv,map_prod,map_prod,fI,fI,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  have hi:I^4=1:=by rw[show 4=2*2 from rfl,pow_mul,I_sq];norm_num1
  have q:∀ (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 I:ℂ),
   u2*(u3*(u0*(u1*(u5*(u4*((I*u6)*((I*u7)*((I*u8)*(I*u9))))))))) =
   I^4*(u0*(u1*(u2*(u3*(u4*(u5*(u6*(u7*(u8*u9))))))))) :=
   fun _ _ _ _ _ _ _ _ _ _ _=>by ring1
  refine (q (eval x (au (0,0) (0,0))) (eval x (au (0,0) (0,1)))
   (eval x (au (0,0) (1,0)))
   (eval x (au (0,0) (1,1)))
   (eval x (au (0,1) (0,0)))
   (eval x (au (0,1) (1,0)))
   (eval x (au (1,0) (0,0)))
   (eval x (au (1,0) (0,1)))
   (eval x (au (1,1) (0,0)))
   (eval x (au (1,1) (1,1))) I).trans ?_
  rw[hi,one_mul]
 have l:b_ bs=bs:=bz fun x=>by
  rcases c x with⟨hy,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩
  let y:Fin 4->ℂ:=![x 0,x 1,I*x 2,I*x 3]
  have hy':(fun i=>eval x (b_ (X i)))=y:=hy;simp only[b_,aG,aeval_X] at hy'
  rw[b_,bx,hy',bs,dv,map_mul,map_mul,eval_C,eval_C,map_sum,map_sum];simp_rw[map_pow]
  rw[(dc x).1 (fun p=>eval x p^12),(dc y).1 (fun p=>eval y p^12),e0,e1,e2,e3,e4,e5,e6,e7,e8,e9]
  have hi:I^12=1:=by rw[show 12=2*6 from rfl,pow_mul,I_sq];norm_num1
  have r:∀ u0 u1 u2 u3 u4 u5 u6 u7 u8 u9:ℂ,u2+u3+u0+u1+u5+u4+u6+u7+u8+u9 =
    u0+u1+u2+u3+u4+u5+u6+u7+u8+u9 :=
   fun _ _ _ _ _ _ _ _ _ _=>by ring1
  simp only[mul_pow,hi,one_mul];exact congrArg (_ * ·)<|r _ _ _ _ _ _ _ _ _ _
 exact⟨h,l⟩
private lemma eU : Function.Injective (aeval cj:U →ₐ[ℂ] U) ∧
   an.IsHomogeneous 8∧az.IsHomogeneous 12 ∧
   cv.IsHomogeneous 20∧bs.IsHomogeneous 24 ∧
   (∀ i:Fin 4,b_ (cj i)=cj i∧ch (cj i)=cj i ∧
     cL (cj i)=cj i∧dK (cj i)=cj i) ∧
   ci an=an∧ci az = -az ∧
   ci cv = -cv∧ci bs=bs := by
 rcases cM with⟨h2,h6,h8,M⟩;rcases eQ with⟨_,_,_,_,v,A,q,l,N,P⟩;rcases es with⟨_,_,o,cH⟩
 have r:∀ a b,(au a b).IsHomogeneous 2:=fun a b=>dn _ _ fun c _=>by
   simpa only[add_comm] using (bU (isHomogeneous_X ℂ _)).mul (isHomogeneous_X ℂ _)
 have J:cv.IsHomogeneous 20:=by
   have hp:∀ s:Finset ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)),
       (∏ ab∈s,au ab.1 ab.2).IsHomogeneous (2*s.card):=fun s=>by
     induction s using Finset.induction_on with
     | empty=>simpa using isHomogeneous_one (Fin 4) ℂ
     | insert a s ha ih =>
       rw[prod_insert ha,card_insert_of_notMem ha,mul_add,add_comm];exact (r a.1 a.2).mul ih
   have hc:bn.card=10:=by
     rw[fH];simp only[card_insert_of_notMem,card_singleton,mem_insert,mem_singleton,
       cn,Fin.zero_ne_one,one_ne_zero,and_false,false_and,or_self,
       not_false_eq_true]
   simpa[cv,hc] using hp bn
 rcases ia with⟨Q,am⟩
 have h:∀ L:U →ₐ[ℂ] U,(∀ j,L (aK j)=aK j)->L cv=cv∧L bs=bs:=fun L H =>
   by
     have l0:L ac=ac:=H 0;have l1:L al=al:=H 1;have l2:L an=an:=H 2;have l3:L az=az:=H 3
     exact⟨by rw[cH];simp only[map_add,map_mul,map_pow,algHom_C,algebraMap_eq,l0,l1,l2,l3],
       by rw[o];simp only[map_add,map_mul,map_pow,algHom_C,algebraMap_eq,l0,l1,l2,l3]⟩
 refine⟨h_,h8,M,J,bU (dn _ _ fun ab _ =>
     (r ab.1 ab.2).pow 12),fun i => ?_,q,l,
   by rw[cH];simp only[map_add,map_mul,map_pow,algHom_C,algebraMap_eq,v,A,q,l];ring1,
   by rw[o];simp only[map_add,map_mul,map_pow,algHom_C,algebraMap_eq,v,A,q,l];ring1⟩
 rcases i with⟨_|_|_|_|i,hi⟩;on_goal 5=>omega
 · exact⟨N,(bF 2).2.1,(bF 2).2.2.1,(bF 2).2.2.2⟩
 · exact⟨P,(bF 3).2.1,(bF 3).2.2.1,(bF 3).2.2.2⟩
 · exact⟨Q,(h _ fun j=>(bF j).2.1).1,(h _ fun j=>(bF j).2.2.1).1,(h _ fun j=>(bF j).2.2.2).1⟩
 · exact⟨am,(h _ fun j=>(bF j).2.1).2,(h _ fun j=>(bF j).2.2.1).2,(h _ fun j=>(bF j).2.2.2).2⟩
private lemma ib (g18 : U) (l : g18 ∈ bf 18)
  (gI : g18 ∉ span ℂ
    ({ac ^ 9, ac ^ 5 * an, ac ^ 3 * bN, ac * an ^ 2} :
      Set U))
  (m : ℕ) :
  span ℂ (Set.image (fun t : ℕ × ℕ × ℕ × ℕ =>
        ac ^ (m - (9 * t.1 + 4 * t.2.1 + 6 * t.2.2.1 + 12 * t.2.2.2)) *
        an ^ t.2.1 * bN ^ t.2.2.1 * g18 ^ t.1 * bs ^ t.2.2.2)
      (br (2 * m) : Set (ℕ × ℕ × ℕ × ℕ))) =
    bf (2 * m) := by
 let o:ℕ->ℕ × ℕ × ℕ × ℕ->U:=fun k t =>
  ac^(k-(9*t.1+4*t.2.1+6*t.2.2.1+12*t.2.2.2)) *
  an^t.2.1*bN^t.2.2.1*g18^t.1*bs^t.2.2.2
 let S:ℕ->Submodule ℂ U:=fun k=>span ℂ (Set.image (o k) (br (2*k)))
 have mM:∀ k t,t∈br (2*k)->o k t∈S k:=fun _ t ht=>subset_span ⟨t,ht,rfl⟩;rcases es with⟨_,ab,cd,_⟩
 have c0:S m ≤ bf (2*m):=by
  have hm:∀ {p q a b},p∈bf a->q∈bf b->p*q∈bf (a+b):=fun hp hq =>
    ⟨hp.1.mul hq.1,by rw[map_mul,hp.2.1,hq.2.1],by rw[map_mul,hp.2.2.1,hq.2.2.1],
      by rw[map_mul,hp.2.2.2.1,hq.2.2.2.1],by rw[map_mul,hp.2.2.2.2.1,hq.2.2.2.2.1],
      by simp only[map_mul,hp.2.2.2.2.2,hq.2.2.2.2.2]⟩
  have hp:∀ {p d} r,p∈bf d->p^r∈bf (d*r):=fun r h=>by
    induction r with
    | zero=>exact⟨isHomogeneous_one _ _,map_one _,map_one _,map_one _,map_one _,map_one _⟩
    | succ r ih=>rw[pow_succ,Nat.mul_succ];exact hm ih h
  have a6:∀ {p},b_ p=p->db p=p:=fun {p} h=>bz fun x=>by
    have hh:=Y (eval x) ((Y b_ h).trans h);rw[db,bx];rw[b_,bx,bx] at hh
    let v:Fin 4->U:=![X 0,X 1,C Complex.I*X 2,C Complex.I*X 3]
    let y:Fin 4->ℂ:=fun j=>eval x (v j)
    refine (Y (eval · p) (funext fun
      | 0=>(be (x:=y) (i:=0)).symm
      | 1=>(be (x:=y) (i:=1)).symm
      | 2=>by
        change eval x (-X 2)=eval y (C Complex.I*X 2)
        rw[eO,be,ar,aA,be];change -x 2=Complex.I*eval x (C Complex.I*X 2)
        rw[ar,aA,be];linear_combination -x 2*I_sq
      | 3=>by
        change eval x (-X 3)=eval y (C Complex.I*X 3)
        rw[eO,be,ar,aA,be];change -x 3=Complex.I*eval x (C Complex.I*X 3)
        rw[ar,aA,be];linear_combination -x 3*I_sq)).trans hh
  rcases eQ with⟨_,_,_,_,j0,j1,j2,_,t4,_⟩
  have a4:ac∈bf 2:=⟨cM.1,(bF 0).1,(bF 0).2.1,(bF 0).2.2.1,(bF 0).2.2.2,j0⟩
  have a7:an∈bf 8:=⟨cM.2.2.1,a6 t4,(bF 2).2.1,(bF 2).2.2.1,(bF 2).2.2.2,j2⟩
  have b1:db al=al∧ch al=al ∧cL al=al∧dK al=al:=bF 1
  have c1:al^2∈bf 12:=⟨cM.2.1.pow 2,
    by rw[eM,b1.1],by rw[eM,b1.2.1],by rw[eM,b1.2.2.1],
    by rw[eM,b1.2.2.2],by rw[eM,j1,neg_sq]⟩
  have a8:bN∈bf 12:=by
    simpa[ab,smul_eq_C_mul,mul_assoc] using (bf 12).add_mem
      ((bf 12).add_mem ((bf 12).smul_mem (-5/16:ℂ) (hp 6 a4))
        ((bf 12).smul_mem (5/4:ℂ) (hm (hp 2 a4) a7)))
      ((bf 12).smul_mem (1/16:ℂ) c1)
  rcases eU with⟨_,_,_,_,g24h,igB,_,_,_,g24J⟩
  have a9:bs∈bf 24 :=⟨g24h,a6 (igB 3).1,(igB 3).2.1,(igB 3).2.2.1,(igB 3).2.2.2,g24J⟩
  rw[span_le];rintro _ ⟨⟨e,b,c,d⟩,ht,rfl⟩;have hw:=(bm.mp ht).2;dsimp only at hw
  have h0:=hm (hm (hm (hm (hp (m-(9*e+4*b+6*c+12*d)) a4) (hp b a7))
    (hp c a8)) (hp e l)) (hp d a9)
  rwa [show 2*(m-(9*e+4*b+6*c+12*d))+8*b+12*c+18*e+24*d =
    2*m by omega] at h0
 have J:∀ p yD (sh:ℕ × ℕ × ℕ × ℕ->ℕ × ℕ × ℕ × ℕ),(∀ k t,
  t∈br (2*k)->sh t∈br (2*(k + yD))∧p*o k t=o (k +
  yD) (sh t))->∀ {k x},
  x∈S k->p*x∈S (k + yD):=fun p yD sh hsh {k x} hx=>span_induction
    (fun _ h=>by rcases h with⟨t,ht,rfl⟩;rw[(hsh k t ht).2];exact mM _ _ (hsh k t ht).1)
    (by rw[mul_zero];exact (S _).zero_mem)
    (fun _ _ _ _ u v=>by rw[mul_add];exact (S _).add_mem u v)
    (fun r u _ hu=>by rw[mul_smul_comm];exact (S _).smul_mem r hu) hx
 have a5 (a b c:U):b*(a*c)=a*(b*c):=mul_left_comm b a c
 have c2:∀ {k x},x∈S k->ac*x∈S (k+1) :=
  J _ 1 (fun t=>t) fun k ⟨e,b,c,d⟩ ht=>by
    rcases bm.mp ht with⟨he,hw⟩;refine⟨bm.mpr
      ⟨he,by dsimp only at hw ⊢; omega⟩,?_⟩
    dsimp only[o]
    rw[show k+1-(9*e+4*b+6*c+12*d) =
      k-(9*e+4*b+6*c+12*d)+1 by dsimp only at hw;omega,pow_succ']
    simp only[mul_assoc]
 have c3:∀ {k x},x∈S k->an*x∈S (k+4) :=
  J _ 4 (fun t=>(t.1,t.2.1+1,t.2.2.1,t.2.2.2)) fun k ⟨e,b,c,d⟩ ht=>by
    rcases bm.mp ht with⟨he,hw⟩;refine⟨bm.mpr
      ⟨he,by dsimp only at hw ⊢; omega⟩,?_⟩
    dsimp only[o]
    rw[show k+4-(9*e+4*(b+1)+6*c+12*d) =
      k-(9*e+4*b+6*c+12*d) by dsimp only at hw;omega,pow_succ']
    simp only[mul_assoc];rw[a5]
 have bd:∀ {k x},x∈S k->bN*x∈S (k+6) :=
  J _ 6 (fun t=>(t.1,t.2.1,t.2.2.1+1,t.2.2.2)) fun k ⟨e,b,c,d⟩ ht=>by
    rcases bm.mp ht with⟨he,hw⟩;refine⟨bm.mpr
      ⟨he,by dsimp only at hw ⊢; omega⟩,?_⟩
    dsimp only[o]
    rw[show k+6-(9*e+4*b+6*(c+1)+12*d) =
      k-(9*e+4*b+6*c+12*d) by dsimp only at hw;omega,pow_succ']
    simp only[mul_assoc];rw[a5,a5 (an^b)]
 have b0:∀ {k x},x∈S k->bs*x∈S (k+12) :=
  J _ 12 (fun t=>(t.1,t.2.1,t.2.2.1,t.2.2.2+1)) fun k ⟨e,b,c,d⟩ ht=>by
    rcases bm.mp ht with⟨he,hw⟩;refine⟨bm.mpr
      ⟨he,by dsimp only at hw ⊢; omega⟩,?_⟩
    dsimp only[o]
    rw[show k+12-(9*e+4*b+6*c+12*(d+1)) =
      k-(9*e+4*b+6*c+12*d) by dsimp only at hw;omega,pow_succ,mul_comm bs]
    simp only[mul_assoc]
 have b2:∀ a0 a2 {k x},x∈S k->ac^a0*an^a2*x∈S (k+4*a2+a0):=by
  intro a0 a2 k x hx
  have h1:an^a2*x∈S (k+4*a2):=by
    induction a2 with | zero=>rwa [pow_zero,one_mul] | succ r ih =>
      rw[pow_succ',mul_assoc,show k+4*(r+1)=k+4*r+4 by omega];exact c3 ih
  induction a0 with | zero=>rwa [pow_zero,one_mul] | succ r ih =>
    rw[pow_succ',mul_assoc,mul_assoc,<-mul_assoc (ac^r)];exact c2 ih
 have A:∀ {k} (r:ℂ) {x},x∈S k->C r*x∈S k:=fun {k} r {x} hx=>by
  rw[<-smul_eq_C_mul];exact (S k).smul_mem r hx
 have b3:al^2=C 16*bN+C 5*ac^6 +
    C (-20)*(ac^2*an):=cu fun x=>by
  have h:=Y (eval x) ab;simp only[aO,ar,aA] at h ⊢; linear_combination -16*h
 have c4:az^2=C (-9/2)*bs+C (891/256)*ac^12 +C (-297/32)*(ac^8*an)+C (-891/128)*(ac^6*al^2) +
  C (99/16)*(ac^4*an^2) +
  C (33/32)*(ac^2*an*al^2)+C (11/2)*an^3 +
  C (11/256)*al^4 +
    C (-11/2)*(ac^3*al*az):=cu fun x=>by
  have h:=Y (eval x) cd;simp only[aO,ar,aA] at h ⊢; linear_combination (9/2:ℂ)*h
 have mV:∀ b (c:ℂ),aeval aK (monomial b c)=C c*(ac^b 0*al^b 1*an^b 2*az^b 3) :=
  fun b c=>by rw[aeval_monomial,algebraMap_eq,Finsupp.prod_pow,
    Fin.prod_univ_four];simp only[aK,aB,aH];rfl
 have w9:al*az∈S 9:=by
  obtain⟨Q,el,hQ⟩:=(fg 18 g18).mp l
  let T4:=span ℂ
    ({ac^9,ac^5*an,ac^3*bN,ac*an^2} : Set U)
  have dm:T4 ≤ S 9:=span_le.mpr (by
    have h9 (b c:ℕ) (h:8*b+12*c ≤ 18) :
        ac^(9-(4*b+6*c))*an^b*bN^c∈S 9:=by
      simpa only[o,mul_zero,zero_add,add_zero,pow_zero,mul_one] using
        mM 9 (0,b,c,0) (bm.mpr ⟨zero_lt_two,by dsimp only;omega⟩)
    rintro _ (rfl | rfl | rfl | rfl)
    · have h:=h9 0 0 (by omega);simp only[pow_zero,mul_one] at h;exact h
    · have h:=h9 1 0 (by omega);simp only[pow_zero,pow_one,mul_one] at h;exact h
    · have h:=h9 0 1 (by omega);simp only[pow_zero,pow_one,mul_one] at h;exact h
    · have h:=h9 2 0 (by omega);change ac^1*_*1 ∈ _ at h
      rwa [pow_one,mul_one] at h)
  let H:Fin 4 →₀ ℕ:=Finsupp.equivFunOnFinite.symm ![0,1,0,1]
  have M:∀ (r:ℂ) {x},x∈T4->C r*x∈T4:=fun r {x} hx=>by rw[<-smul_eq_C_mul];exact T4.smul_mem r hx
  have b4:∀ b∈Q.support,b≠H ->
      aeval aK (monomial b (Q.coeff b))∈T4:=fun b hb en=>by
    have hw:2*b 0+6*b 1+8*b 2+12*b 3=18:=(hQ b hb).1;rcases (hQ b hb).2 with⟨qb,eu⟩
    have d8:¬ (b 0=0∧b 1=1∧b 2=0∧b 3=1):=fun⟨u0,u1,u2,u3⟩ =>
      en (Finsupp.ext fun | 0=>u0 | 1=>u1 | 2=>u2 | 3=>u3)
    rw[mV];refine M _ ?_
    have ea:(b 0=9∧b 1=0∧b 2=0∧b 3=0)∨(b 0=5∧b 1=0∧b 2=1 ∧
      b 3=0)∨(b 0=3∧b 1=2∧b 2=0∧b 3=0) ∨
        (b 0=1∧b 1=0∧b 2=2∧b 3=0):=by
      by_cases z3:b 3=0
      · by_cases z1:b 1=0
        · by_cases z2:b 2=0<;>[exact Or.inl (by omega);
            (by_cases z21:b 2=1<;>[exact Or.inr (Or.inl (by omega));
             exact Or.inr (Or.inr (Or.inr (by omega)))])]
        · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exfalso;exact d8 (by omega)
    rcases ea with⟨u0,u1,u2,u3⟩ | ⟨u0,u1,u2,u3⟩ | ⟨u0,u1,u2,u3⟩ | ⟨u0,u1,u2,u3⟩
    · simp only[u0,u1,u2,u3,pow_zero,mul_one];exact subset_span (Or.inl rfl)
    · simp only[u0,u1,u2,u3,pow_zero,pow_one,mul_one];exact subset_span (Or.inr (Or.inl rfl))
    · simp only[u0,u1,u2,u3,pow_zero,mul_one,b3]
      rw[show ac^3*_=C 16*(ac^3*bN) +
        C 5*ac^9+C (-20)*(ac^5*an) from cu fun x=>by
          simp only[aO,ar,aP,aA];ring1]
      exact T4.add_mem (T4.add_mem (M _ (subset_span (Or.inr (Or.inr (Or.inl rfl)))))
        (M _ (subset_span (Or.inl rfl))))
        (M _ (subset_span (Or.inr (Or.inl rfl))))
    · simp only[u0,u1,u2,u3,pow_zero,pow_one,mul_one]
      exact subset_span (Or.inr (Or.inr (Or.inr rfl)))
  have b5:g18=∑ b∈Q.support,aeval aK (monomial b (Q.coeff b))
      := by rw[el];conv_lhs=>rw[Q.as_sum];exact map_sum _ _ _
  have b6:Q.coeff H≠0:=fun h0=>gI (b5▸Submodule.sum_mem T4 fun b hb =>
    b4 b hb fun he=>mem_support_iff.mp hb (he▸h0))
  have eb:g18-C (Q.coeff H)*(al*az)∈S 9:=dm (by
    rw[b5,<-add_sum_erase _ _ (mem_support_iff.mpr b6),mV H]
    have:H 0=0∧H 1=1∧H 2=0∧H 3=1:=⟨rfl,rfl,rfl,rfl⟩
    simp only[this,pow_zero,pow_one,one_mul,mul_one,add_sub_cancel_left]
    exact Submodule.sum_mem T4 fun b hb=>b4 b (mem_of_mem_erase hb) (ne_of_mem_erase hb))
  have ec:g18∈S 9:=by
    have h:=mM 9 (1,0,0,0) (bm.mpr ⟨by norm_num1,by norm_num1⟩)
    simpa only[o,mul_zero,mul_one,add_zero,tsub_self,pow_zero,pow_one,one_mul] using h
  have ef:C (Q.coeff H)*(al*az)∈S 9:=by simpa only[sub_sub_cancel] using (S 9).sub_mem ec eb
  simpa[<-mul_assoc,<-C_mul,inv_mul_cancel₀ b6] using A (Q.coeff H)⁻¹ ef
 have b7 (a0 a1 a2 a3 d0 d1 d2 d3:ℕ) :
    ac^d0*al^d1*an^d2*az^d3 *(ac^a0*al^a1*an^a2*az^a3) =
    ac^(a0+d0)*al^(a1+d1)*an^(a2+d2)*az^(a3+d3) :=
  cu fun x=>by simp only[map_mul,map_pow,pow_add];ring1
 have mO:∀ N a0 a1 a2 a3 k,a1+3*a3=N->a0+3*a1+4*a2+6*a3=k ->
    Even (a1+a3)->ac^a0*al^a1*an^a2*az^a3∈S k:=by
  intro N;induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a0 a1 a2 a3 k hN hk hp
    by_cases h1:2 ≤ a1
    · obtain⟨r,rfl⟩:∃ r,a1=r+2:=⟨a1-2,by omega⟩
      have pe:Even (r+a3):=by rcases hp with⟨q,_⟩;exact⟨q-1,by omega⟩
      rw[show ac^a0*al^(r+2)*an^a2*az^a3 =C 16*(bN*(ac^a0*al^r*an^a2*az^a3)) +
        C 5*(ac^(a0+6)*al^r*an^a2*az^a3) +
        C (-20)*(ac^(a0+2)*al^r*an^(a2+1)*az^a3) from
        cu fun x=>by simp only[pow_add,b3,aO,ar,aP,aA];ring1]
      have h6:bN*(ac^a0*al^r*an^a2*az^a3)∈S k:=by
        have hm:=bd (ih _ (by omega) a0 r a2 a3 (k-6) rfl (by omega) pe)
        rwa [show k-6+6=k by omega] at hm
      exact (S k).add_mem ((S k).add_mem (A _ h6)
        (A _ (ih _ (by omega) _ r a2 a3 k rfl (by omega) pe)))
        (A _ (ih _ (by omega) _ r _ a3 k rfl (by omega) pe))
    by_cases h3:2 ≤ a3
    · obtain⟨r,rfl⟩:∃ r,a3=r+2:=⟨a3-2,by omega⟩
      rcases hp with⟨qp,ev⟩
      let u:=ac^a0*al^a1*an^a2*az^r
      have ht (c:ℂ) (d0 d1 d2 d3 qd:ℕ) (hlt:d1+3*d3 < 6)
          (hd:d0+3*d1+4*d2+6*d3=12) (he:d1+d3=qd+qd) :
          C c*(ac^d0*al^d1*an^d2*az^d3)*u∈S k:=by
        rw[mul_assoc,b7];exact A c (ih _ (by omega) _ _ _ _ k rfl (by omega) ⟨qp-1+qd,by omega⟩)
      have am {a b:U} (ha:a∈S k) (hb:b∈S k):a+b∈S k:=(S k).add_mem ha hb
      have h0:C (-9/2:ℂ)*bs*u∈S k:=by
        rw[mul_assoc];have b8:=b0 (ih _ (by omega) a0 a1 a2 r (k-12) rfl
          (by omega) ⟨qp-1,by omega⟩)
        rw[show k-12+12=k by omega] at b8;exact A _ b8
      have ep:az^2*u∈S k:=by
        rw[c4];simp only[add_mul];have h1:=ht (891/256) 12 0 0 0 0 (by omega) rfl rfl
        have h2:=ht (-297/32) 8 0 1 0 0 (by omega) rfl rfl
        have b9:=ht (-891/128) 6 2 0 0 1 (by omega) rfl rfl
        have h4:=ht (99/16) 4 0 2 0 0 (by omega) rfl rfl
        have h5:=ht (33/32) 2 2 1 0 1 (by omega) rfl rfl
        have h6:=ht (11/2) 0 0 3 0 0 (by omega) rfl rfl
        have h7:=ht (11/256) 0 4 0 0 2 (by omega) rfl rfl
        have h8:=ht (-11/2) 3 1 0 1 1 (by omega) rfl rfl
        simp only[pow_zero,pow_one,one_mul,mul_one] at h1 h2 b9 h4 h5 h6 h7 h8
        rw[mul_right_comm (ac^2)] at h5
        exact am (am (am (am (am (am (am (am h0 h1) h2) b9) h4) h5) h6) h7) h8
      have cb:=b7 a0 a1 a2 r 0 0 0 2;simp only[pow_zero,one_mul,add_zero] at cb;rwa [<-cb]
    rcases hp with⟨_,_⟩;rcases (by omega:(a1=0∧a3=0)∨(a1=1∧a3=1)) with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have eg:(1:U)∈S 0:=by
        have h:=mM 0 (0,0,0,0) (bm.mpr ⟨by norm_num1,by norm_num1⟩)
        simpa only[o,mul_zero,add_zero,tsub_self,pow_zero,mul_one] using h
      have h0:=b2 a0 a2 eg;rw[mul_one,show 0+4*a2+a0=k by omega] at h0
      simpa only[pow_zero,mul_one] using h0
    · have h0:=b2 a0 a2 w9;rw[show 9+4*a2+a0=k by omega] at h0
      simpa only[pow_one,show ac^a0*al*an^a2*az =
        ac^a0*an^a2*(al*az) from cu fun x=>by
          simp only[map_mul];ring1] using h0
 refine le_antisymm c0 fun P hP => ?_;obtain⟨Q,rfl,hQ⟩:=(fg (2*m) P).mp hP
 rw[show aeval aK Q=∑ b∈Q.support,aeval aK (monomial b (Q.coeff b)) by
    conv_lhs=>rw[Q.as_sum]
    exact map_sum _ _ _]
 refine Submodule.sum_mem _ fun b hb => ?_;have hw:=(hQ b hb).1;simp only[dQ] at hw
 rw[mV];exact A _ (mO _ _ _ _ _ m rfl (by omega) (hQ b hb).2)
private noncomputable def bC (t : ℂ) (P : U) : ℂ:=eval ![1,t,I,I*t] P
private lemma ic (t : ℂ) : bC t ac=0∧bC t al=0 ∧
  bC t bN=0 ∧
  bC t an=16*(1+14*t^4+t^8) ∧
  bC t bs =
   4096*((1+14*t^4+t^8)^3+24*t^4*(1-t^4)^4) := by
 rcases cW with⟨q,v,A,J⟩;rcases es with⟨_,M,N,_⟩;have c:I^2 = -1:=I_sq
 have P:∀ x:ℂ,(I*x)^2 = -(x^2):=fun x=>by rw[mul_pow,c,neg_one_mul]
 have h:bC t ac=0:=by
  rw[bC,ac,q]
  change (1:ℂ)^2+t^2+I^2+(I*t)^2=0;rw[P,c];ring1
 have l:bC t al=0:=by
  simp only[bC,al,map_add,map_sub,map_mul,map_pow,eval_C,q,v,A,aB,aH,Matrix.cons_val,c,P];ring1
 have o:bC t bN=0:=by simp only[bC] at h l ⊢;rw[M];simp only[aO,ar,aP,aA,h,l];ring1
 have r:bC t an=16*(1+14*t^4+t^8):=by
  simp only[bC,an,bE,aF,al,ac,map_add,map_sub,map_mul,map_pow,eval_C,q,v,A,J,aB,aH,
   Matrix.cons_val,c,P];ring1
 have H:bC t az=64*(1+t^4)*(1-34*t^4+t^8):=by
  simp only[bC,az,bE,aF,al,ac,map_add,map_sub,map_mul,map_pow,eval_C,q,v,A,J,aB,aH,
   Matrix.cons_val,c,P];ring1
 refine⟨h,l,o,r,?_⟩;simp only[bC] at h l r H ⊢; rw[N]
 simp only[aO,ar,aP,aA,h,l,r,H,
  show t^8=(t^4)^2 by ring1];generalize t^4=u;ring1
private lemma ie (n : ℕ) : LinearIndependent ℂ (fun bd:cs n =>
    fun t:ℂ=>bC t (an^bd.1.1*bs^bd.1.2)) := by
 rw[Fintype.linearIndependent_iff];intro c hc
 let l:Polynomial ℂ:=1+aV 14*aX+aX^2
 let v:Polynomial ℂ:=l^3+aV 24*aX*(1-aX)^4
 have Q:(∑ bd:cs n,aV (c bd*16^bd.1.1*4096^bd.1.2)*(l^bd.1.1*v^bd.1.2)) =
  0:=Polynomial.funext fun s=>by
    let t:ℂ:=s^(1/4:ℂ)
    have ht:t^4=s:=by simp only[t,<-cpow_nat_mul];norm_num
    have A:=congrFun hc t
    simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,bC,map_mul,map_pow] at A
    rcases ic t with⟨_,_,_,P,q⟩;simp only[bC] at P q
    simp only[Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_pow,
     Polynomial.eval_C,Polynomial.eval_zero,l,v,Polynomial.eval_add,Polynomial.eval_sub,
     Polynomial.eval_one,Polynomial.eval_X,<-ht]
    exact (ag rfl fun bd _=>by rw[P,q,mul_pow,mul_pow];ring1).trans A
 let r:ℂ:=-7+4*(Real.sqrt 3:ℂ)
 have o:Polynomial.eval r l=0:=by
  have h3:(Real.sqrt 3:ℂ)^2=3:=by rw[<-ofReal_pow,Real.sq_sqrt (by norm_num1),ofReal_ofNat]
  simp only[l,r,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
   Polynomial.eval_one,Polynomial.eval_C];linear_combination 16*h3
 have ab:Polynomial.eval r v≠0:=fun h=>by
  simp only[v,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,
   Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C,o] at h
  norm_num at h;rcases h with h | h<;>[simp[l,h] at o;
    (rw[show r=1 from (sub_eq_zero.mp h).symm] at o;simp[l] at o;norm_num at o)]
 have H:∀ (M:ℕ) (b:cs n),b.1.1 < M->c b=0:=fun M=>by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    intro b hbM;by_contra hcb
    have J:l^(b.1.1+1) ∣
       aV (c b*16^b.1.1*4096^b.1.2)*(l^b.1.1*v^b.1.2):=by
     rw[eq_neg_of_add_eq_zero_right ((Finset.sum_erase_add _ _ (mem_univ b)).trans Q)]
     refine (Finset.dvd_sum fun d hd => ?_).neg_right
     have am:d.1.1≠b.1.1:=fun h=>ne_of_mem_erase hd (Subtype.ext (by
       have:=du.mp d.2;have:=du.mp b.2;ext<;>omega))
     by_cases hl:d.1.1 < b.1.1
     · simp[ih (d.1.1+1) (by omega) d (by omega)]
     · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow l (by omega)) _) _
    have N:l^b.1.1≠0:=pow_ne_zero _ fun h=>by simpa[l] using Y (Polynomial.eval 0) h
    have h2:l∣aV (c b*16^b.1.1*4096^b.1.2)*v^b.1.2 :=
     (mul_dvd_mul_iff_left N).mp (by
       simpa only[pow_succ,mul_left_comm,mul_assoc] using J)
    have he:=Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero h2 o
    simp only[Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,mul_eq_zero,
     pow_eq_zero_iff',ab,false_and,or_false] at he
    norm_num[hcb] at he
 exact fun b=>H (b.1.1+1) b (Nat.lt_succ_self _)
end
section
open Finset Matrix
private def bV (k : ℕ) : Matrix (Fin (2*k)) (Fin (2*k)) ℤ:=fun i j =>
 if i.1=0∧j.1=0 then 4
 else if i.1+1=2*k∧j.1+1=2*k then (k/2:ℕ)
 else if i.1+1=2*k∨j.1+1=2*k then 1
 else if i.1=0∨j.1=0∨i=j then 2
 else 1
private noncomputable def bG (k : ℕ) : Matrix (Fin (2*k)) (Fin (2*k)) ℝ:=fun i j =>
 if i.1=0 then (if j.1=0 then 2 else 0)
 else if i.1+1=2*k then (1/2:ℝ)
 else if j.1=0∨j=i then 1
 else 0
private lemma gj (k : ℕ) (l : 2 ≤ k) (c : Even k) :
   bG k * (bG k).transpose = (bV k).map (Int.cast : ℤ -> ℝ) := by
 let v:Fin (2*k):=⟨0,by omega⟩
 have o:v.1=0:=rfl;have H {x:Fin (2*k)} (h:x.1=0):¬(x.1+1=2*k):=by omega
 have M {x:Fin (2*k)} (h:¬x.1=0):¬(v=x):=fun e=>h (e▸o)
 have A (i:Fin (2*k)) (g:Fin (2*k)->ℝ):(∑ r,bG k i r*g r) =
     if i.1=0 then 2*g v else if i.1+1=2*k then (1/2:ℝ)*∑ r,g r
     else g v+g i:=by
   by_cases h0:i.1=0
   · rw[ai h0,sum_eq_single v (fun r _ h=>by
       simp only[bG,h0,show r.1≠0 from fun e=>h (Fin.ext e),↓reduceIte,zero_mul])
       fun h=>(h (mem_univ _)).elim]
     simp only[bG,h0,o,↓reduceIte]
   · by_cases hn:i.1+1=2*k
     · simp only[bG,h0,hn,↓reduceIte,<-mul_sum]
     · simp only[bG,h0,hn,↓reduceIte]
       rw[<-sum_subset (subset_univ {v,i}) (fun r _ h=>by
         simp only[mem_insert,mem_singleton,not_or] at h
         simp only[show r.1≠0 from fun e=>h.1 (Fin.ext e),h.2,or_self,↓reduceIte,zero_mul]),
         sum_pair (M h0)]
       simp only[o,true_or,or_true,↓reduceIte,one_mul]
 have N (j:Fin (2*k)):(∑ r,bG k j r) =
     if j.1=0 then (2:ℝ) else if j.1+1=2*k then (k:ℝ) else 2:=by
   rw[show (∑ r,bG k j r)=∑ r,bG k j r*1 by simp only[mul_one],A j]
   by_cases h0:j.1=0
   · simp only[h0,↓reduceIte];norm_num1
   · by_cases hn:j.1+1=2*k
     · simp only[h0,hn,↓reduceIte,sum_const,card_univ,c9,nsmul_eq_mul,Nat.cast_mul,
        Nat.cast_ofNat];ring1
     · simp only[h0,hn,↓reduceIte];norm_num1
 refine Matrix.ext fun i j => ?_;rw[mul_apply,map_apply];change (∑ r,bG k i r*bG k j r)=_;rw[A]
 by_cases hi0:i.1=0
 · rw[ai hi0];dsimp only[bG,bV]
   by_cases hj0:j.1=0
   · rw[ai hj0,ai o,ai ⟨hi0,hj0⟩];norm_num1
   · rw[ad hj0,ad (show ¬(i.1=0∧j.1=0) from fun h=>hj0 h.2),
      ad (show ¬(i.1+1=2*k∧j.1+1=2*k) from fun h=>H hi0 h.1)]
     by_cases hjn:j.1+1=2*k
     · rw[ai hjn,ai (Or.inr hjn)];norm_num1
     · rw[ad hjn,ad (show ¬(i.1+1=2*k∨j.1+1=2*k) by omega),ai (Or.inl o),ai (Or.inl hi0)];norm_num1
 · rw[ad hi0]
   have J:¬(i.1=0∧j.1=0):=fun h=>hi0 h.1
   by_cases hin:i.1+1=2*k
   · rw[ai hin,N j];dsimp only[bV];rw[ad J]
     by_cases hj0:j.1=0
     · rw[ai hj0,ad (fun h:_ ∧ _=>H hj0 h.2),ai (Or.inl hin)];norm_num1
     · rw[ad hj0];by_cases hjn:j.1+1=2*k
       · rw[ai hjn,ai ⟨hin,hjn⟩];rcases c with⟨q,rfl⟩
         rw[show (q+q)/2=q by omega,Int.cast_natCast,Nat.cast_add];ring1
       · rw[ad hjn,ad (fun h:_ ∧ _=>hjn h.2),ai (Or.inl hin)];norm_num1
   · rw[ad hin];dsimp only[bG,bV]
     rw[ad J,ad (fun h:_ ∧ _=>hin h.1)]
     by_cases hj0:j.1=0
     · rw[ai hj0,ai o,ai hj0,ad hi0,ad (not_or.mpr ⟨hin,H hj0⟩),ai (Or.inr (Or.inl hj0))];norm_num1
     · rw[ad hj0,ad hj0];by_cases hjn:j.1+1=2*k
       · rw[ai hjn,ai hjn,ai (Or.inr hjn)];norm_num1
       · rw[ad hjn,ad hjn,ad (not_or.mpr ⟨hin,hjn⟩),ai (Or.inl o)]
         by_cases hij:i=j
         · rw[ai (Or.inr hij),ai (Or.inr (Or.inr hij))];norm_num1
         · rw[ad (not_or.mpr ⟨hi0,hij⟩),ad (not_or.mpr ⟨hi0,not_or.mpr ⟨hj0,hij⟩⟩)];norm_num1
private lemma ik (k : ℕ) (c : 2 ≤ k) : (bG k).det=1 := by
 have Q:(bG k).BlockTriangular OrderDual.toDual:=fun i j N=>by
  have ab:i.1 < j.1:=OrderDual.ofDual_lt_ofDual.mp N;simp only[bG];have q:j.1≠0:=by omega
  by_cases l:i.1=0
  · rw[ai l,ad q]
  · have hin:¬ i.1+1=2*k:=by omega
    have J:j≠i:=fun h=>by subst h;omega
    rw[ad l,ad hin,ad (fun h=>h.elim q J)]
 rw[Matrix.det_of_isLowerTriangular (bG k) Q]
 let H:Fin (2*k):=⟨0,by omega⟩
 let o:Fin (2*k):=⟨2*k-1,by omega⟩
 have M:H≠o:=fun h=>by have:=Y Fin.val h;dsimp only[H,o] at this;omega
 rw[<-Finset.prod_subset (Finset.subset_univ ({H,o} : Finset (Fin (2*k)))) (fun i _ P=>by
    simp only[mem_insert,mem_singleton,not_or] at P;have l:i.1≠0:=fun h=>P.1 (Fin.ext h)
    have hin:i.1+1≠2*k:=fun h=>P.2 (Fin.ext (by dsimp only[o];omega))
    simp[bG,l,hin]),
  Finset.prod_pair M]
 have r:H.1=0:=rfl;have v:o.1≠0:=by dsimp only[o];omega
 have A:o.1+1=2*k:=by dsimp only[o];omega
 simp only[bG,r,↓reduceIte,v,A];norm_num1
private lemma gl {m n : ℕ} (c : Matrix (Fin m) (Fin n) ℝ)
  (h : ∀ v : Fin m -> ℝ, c.vecMul v = 0 -> v = 0) : (c*c.transpose).PosDef := by
 refine⟨by simp[Matrix.IsHermitian,transpose_mul],fun x r => ?_⟩
 have heq:(x.sum fun i xi=>x.sum fun j xj=>star xi*(c*c.transpose) i j*xj) =
   ∑ k:Fin n,(c.vecMul x k)^2:=by
  rw[Finsupp.sum_fintype _ _ (fun i=>by simp)]
  have l:∀ i:Fin m,(x.sum fun j xj=>star (x i)*(c*c.transpose) i j*xj) =
    ∑ j:Fin m,x i*(c*c.transpose) i j*x j:=fun i=>by
   rw[Finsupp.sum_fintype _ _ (fun j=>by simp)];simp only[star_trivial]
  simp_rw[l]
  have o:(∑ i:Fin m,∑ j:Fin m,x i*(c*c.transpose) i j*x j)=∑ i:Fin m,
   ∑ k:Fin n,∑ j:Fin m,(x i*c i k)*(x j*c j k):=ag rfl fun i _=>by
    simp_rw[mul_apply,transpose_apply,mul_sum,sum_mul];rw[sum_comm]
    exact ag rfl fun k _=>ag rfl fun j _=>by ring1
  rw[o,sum_comm];refine ag rfl fun k _ => ?_;simp only[vecMul,dotProduct,sq,sum_mul,mul_sum]
  exact ag rfl fun i _=>ag rfl fun j _=>by ring1
 rw[heq];by_contra hle
 have q:∀ k,c.vecMul x k=0:=fun k=>eq_zero_of_pow_eq_zero (le_antisymm
   ((single_le_sum (fun j _=>sq_nonneg (c.vecMul x j)) (mem_univ k)).trans
    (not_lt.mp hle)) (sq_nonneg _))
 exact r (Finsupp.ext fun i=>congrFun (h x (funext q)) i)
private lemma fJ (k : ℕ) (c : 2 ≤ k) (h : Even k) : aR (bV k) := by
 have A:(bV k).IsSymm:=by
  ext i j;simp only[transpose_apply,bV];have H:(j.1=0∧i.1=0)↔(i.1=0∧j.1=0):=and_comm
  have J:(j.1+1=2*k∧i.1+1=2*k)↔(i.1+1=2*k∧j.1+1=2*k):=and_comm
  have M:(j.1+1=2*k∨i.1+1=2*k)↔(i.1+1=2*k∨j.1+1=2*k):=or_comm
  have N:(j.1=0∨i.1=0∨j=i)↔(i.1=0∨j.1=0∨i=j):=by rw[eq_comm (a:=j),or_left_comm]
  simp only[H,J,M,N]
 have o:=gj k c h;have l:=ik k c
 have dR:((bV k).map (Int.cast:ℤ->ℝ)).det=1:=by rw[<-o,det_mul,det_transpose,l,one_mul]
 have P:(bV k).det=1:=by
  have Q:((bV k).det:ℝ)=1:=by
   have r:=(Int.castRingHom ℝ).map_det (bV k)
   simp only[RingHom.mapMatrix_apply,eq_intCast] at r;rwa [r]
  exact_mod_cast Q
 have q:((bV k).map (Int.cast:ℤ->ℝ)).PosDef:=by
  rw[<-o];refine gl (bG k) ?_
  intro v hv;exact Matrix.eq_zero_of_vecMul_eq_zero (by rw[l];exact one_ne_zero) hv
 exact⟨A,q,P⟩
private lemma fK {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
  (sY : G.IsSymm) (dI : ∀ i : Fin n, Even (G i i)) (v : Fin n -> ℤ) :
  Even (dotProduct v (G.mulVec v)) := by
 have l:dotProduct v (G.mulVec v)=(∑ i:Fin n,v i^2*G i i) +
   2*∑ i:Fin n,∑ j∈filter (fun j=>i < j) univ,v i*v j*G i j:=by
  simp only[dotProduct,mulVec,mul_sum]
  have o:∀ i:Fin n,(∑ j:Fin n,v i*(G i j*v j))=v i^2*G i i +
     (∑ j∈filter (fun j=>i < j) univ,v i*v j*G i j) +
     (∑ j∈filter (fun j=>j < i) univ,v i*v j*G i j):=fun i=>by
   have q:(univ:Finset (Fin n))=insert i (filter (fun j=>i < j) univ ∪
        filter (fun j=>j < i) univ):=by
     ext j;simp only[mem_univ,mem_insert,mem_union,mem_filter,true_and,true_iff]
     rcases lt_trichotomy i j with h | h | h
     · exact Or.inr (Or.inl h)
     · exact Or.inl h.symm
     · exact Or.inr (Or.inr h)
   conv_lhs=>rw[q]
   rw[sum_insert (by simp),sum_union (disjoint_left.mpr fun j h1 h2=>by
       simp only[mem_filter] at h1 h2;exact lt_asymm h1.2 h2.2)]
   have h1:v i*(G i i*v i)=v i^2*G i i:=by ring1
   have h2:∀ j:Fin n,v i*(G i j*v j)=v i*v j*G i j:=fun _=>by ring1
   simp_rw[h1,h2];ring1
  simp only[o,sum_add_distrib]
  have c:(∑ i:Fin n,∑ j∈filter (fun j=>j < i) univ,v i*v j*G i j) =
     ∑ i:Fin n,∑ j∈filter (fun j=>i < j) univ,v i*v j*G i j:=by
   simp only[sum_filter];rw[sum_comm];refine ag rfl fun i _=>ag rfl fun j _ => ?_
   split_ifs with h
   · have r:G j i=G i j:=by
       have:=Y (fun M:Matrix (Fin n) (Fin n) ℤ=>M i j) sY;simpa[transpose_apply] using this
     rw[r];ring1
   · rfl
  rw[c,add_assoc,<-two_mul];simp only[mul_sum]
 rw[l];refine Even.add (even_sum _ fun i _=>(dI i).mul_left _) ⟨_,two_mul _⟩
private lemma gm : gramE8=bV 4 := by
 ext i j;simp only[gramE8,bV]
 have:i.1+1=8↔i.1=7:=by omega
 have:j.1+1=8↔j.1=7:=by omega
 simp only[‹i.1+1=8↔i.1=7›,‹j.1+1=8↔j.1=7›];norm_num
private lemma gn : gramD12Plus=bV 6 := by
 ext i j;simp only[gramD12Plus,bV];have c:i.1+1=12↔i.1=11:=by omega
 have h:j.1+1=12↔j.1=11:=by omega
 simp only[c,h];norm_num
private lemma go : gramD24Plus=bV 12 := by
 ext i j;simp only[gramD24Plus,bV];have c:i.1+1=24↔i.1=23:=by omega
 have h:j.1+1=24↔j.1=23:=by omega
 simp only[c,h];norm_num
private noncomputable def aY : Matrix (Fin 18) (Fin 20) ℝ:=fun i k=>if i.1=0 then
  if k.1 < 15 then (1/6:ℝ)
  else if k.1 < 18 then (-5/6:ℝ)
  else if k.1=18 then (1/2:ℝ)
  else (-1/2:ℝ)
 else if i.1 < 17 then
  if k.1=i.1 then 1 else if k.1=i.1+1 then -1 else 0
 else
  if k.1=18 then 1 else if k.1=19 then -1 else 0
private lemma fj :
   aY * aY.transpose = gramA17A1.map (Int.cast : ℤ -> ℝ) := by
 have c:((18:Fin 20):ℕ)=18:=rfl;have l:((19:Fin 20):ℕ)=19:=rfl
 have r (i:Fin 18) (hi:0 < i.1) (f:Fin 20->ℝ) :
     ∑ k:Fin 20,f k*aY i k =
       if h:i.1 < 17 then f ⟨i.1,by omega⟩-f ⟨i.1+1,by omega⟩ else f 18-f 19:=by
   have h0:i.1≠0:=by omega
   split_ifs with h
   · let a:Fin 20:=⟨i.1,by omega⟩;let b:Fin 20:=⟨i.1+1,by omega⟩
     rw[<-sum_subset (subset_univ {a,b}) fun k _ hk=>by
       have h':k.1≠i.1∧k.1≠i.1+1:=by simpa only[mem_insert,mem_singleton,not_or,bS,a,b] using hk
       simp only[aY,ad h0,ai h,ad h'.1,ad h'.2,mul_zero],
       sum_pair (by simp only[ne_eq,bS,a,b];omega)]
     simp only[aY,ad h0,ai h,a,b,↓reduceIte,
       show ¬i.1+1=i.1 by omega];ring1
   · rw[<-sum_subset (subset_univ {(18:Fin 20),19}) fun k _ hk=>by
       have h':k.1≠18∧k.1≠19:=by simpa only[mem_insert,mem_singleton,not_or,bS,c,l] using hk
       simp only[aY,ad h0,ad h,ad h'.1,ad h'.2,mul_zero],
       sum_pair (fun e=>by have:=Y Fin.val e;rw[c,l] at this;omega)]
     simp only[aY,ad h0,ad h,c,l,↓reduceIte,
       show (19:ℕ)≠18 by omega];ring1
 have o (i j:Fin 18) (hi:0 < i.1) :
     (aY*aY.transpose) i j=(gramA17A1.map (Int.cast:ℤ->ℝ)) i j:=by
   have h0:i.1≠0:=by omega
   rw[mul_apply,show (∑ k:Fin 20,aY i k*aY.transpose k j) = ∑ k:Fin 20,
    aY j k*aY i k from ag rfl fun _ _=>mul_comm _ _,r i hi fun k=>aY j k,map_apply]
   by_cases hj:j.1=0
   · split_ifs with h<;>simp only[aY,gramA17A1,hj,h0,↓reduceIte,true_and,false_and,false_or]
     · by_cases h14:i.1=14
       · simp only[h14,true_or,Nat.reduceAdd,Nat.reduceLT,↓reduceIte,Int.cast_one];norm_num1
       · by_cases h15:i.1 < 14
         · simp only[show i.1 < 15 by omega,show i.1+1 < 15 by omega,h14,
             show i.1≠17 by omega,or_self,↓reduceIte,Int.cast_zero];norm_num1
         · simp only[show ¬i.1 < 15 by omega,show ¬i.1+1 < 15 by omega,
             show i.1 < 18 by omega,show i.1+1 < 18 by omega,h14,show i.1≠17 by omega,
             or_self,↓reduceIte,Int.cast_zero];norm_num1
     · simp only[c,l,show i.1=17 by omega,or_true,Nat.reduceLT,Nat.reduceEqDiff,
         ↓reduceIte,Int.cast_one];norm_num1
   · split_ifs with h<;>simp only[aY,gramA17A1,h0,hj,h,false_and,or_self,↓reduceIte,bS] <;>
     by_cases hj17:j.1 < 17<;>simp only[hj17,↓reduceIte]
     · by_cases e1:i.1=j.1
       · simp only[e1,show ¬j.1+1=j.1 by omega,↓reduceIte,Int.cast_ofNat];norm_num1
       · by_cases e2:i.1+1=j.1
         · simp only[<-e2,show ¬i.1=i.1+1 by omega,show ¬i.1=i.1+1+1 by omega,
             true_and,true_or,↓reduceIte,Int.cast_neg,Int.cast_one];norm_num1
         · by_cases e3:j.1+1=i.1
           · simp only[<-e3,show ¬j.1+1=j.1 by omega,show ¬j.1+1+1=j.1 by omega,
              show ¬j.1+1+1=j.1+1 by omega,true_and,
              or_true,↓reduceIte,Int.cast_neg,Int.cast_one];norm_num1
           · simp only[e1,e2,e3,show ¬i.1=j.1+1 by omega,show ¬i.1+1=j.1+1 by omega,
              false_and,or_self,↓reduceIte,Int.cast_zero];norm_num1
     · simp only[show i.1≠18 by omega,show i.1≠19 by omega,show i.1+1≠18 by omega,
         show i.1+1≠19 by omega,show i.1≠j.1 by omega,show j.1+1≠i.1 by omega,
         and_false,false_and,or_self,↓reduceIte,Int.cast_zero];norm_num1
     · simp only[c,l,show 18≠j.1 by omega,show 18≠j.1+1 by omega,
         show 19≠j.1 by omega,show 19≠j.1+1 by omega,show i.1≠j.1 by omega,
         show i.1+1≠j.1 by omega,and_false,false_and,or_self,↓reduceIte,
         Int.cast_zero];norm_num1
     · simp only[c,l,show i.1=j.1 by omega,show (19:ℕ)≠18 by omega,↓reduceIte,
         Int.cast_ofNat];norm_num1
 ext i j
 by_cases hi:0 < i.1
 · exact o i j hi
 · by_cases hj:0 < j.1
   · rw[mul_apply,show (∑ k:Fin 20,
      aY i k*aY.transpose k j) = (aY*aY.transpose) j i from ag rfl fun _ _=>mul_comm _ _,o j i hj,
      map_apply,map_apply]
     refine Y Int.cast ?_;dsimp only[gramA17A1]
     simp_rw[and_comm (a:=j.1=0) (b:=i.1=0),or_comm (a:=j.1=0 ∧ _),
       or_comm (a:=j.1=0),eq_comm (a:=j),or_comm (a:=j.1+1=i.1 ∧ _)]
   · have q:i.1=0:=by omega
     have v:j.1=0:=by omega
     let g (m:ℕ):ℝ:=(if m < 15 then 1/6 else if m < 18 then -5/6
       else if m=18 then 1/2 else -1/2)^2
     have fF:∑ m∈range 18,g m=15*(1/6)^2+3*(-5/6)^2:=by
       rw[show (18:ℕ)=15+3 from rfl,sum_range_add,
         ag rfl fun m hm=>show g m=(1/6)^2 by simp only[g,mem_range.mp hm,↓reduceIte],
         ag rfl fun m hm=>show g (15+m)=(-5/6)^2 by
           have:=mem_range.mp hm
           simp only[g,show ¬15+m < 15 by omega,show 15+m < 18 by omega,↓reduceIte]]
       simp only[sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
     rw[mul_apply,map_apply,show (∑ k:Fin 20,aY i k*aY.transpose k j) =
         ∑ k:Fin 20,g k.1 from ag rfl fun _ _=>by
       simp only[aY,transpose_apply,q,v,↓reduceIte,g,sq],
       Fin.sum_univ_eq_sum_range g 20,sum_range_succ,sum_range_succ,fF]
     simp only[g,gramA17A1,q,v,and_self,Nat.reduceLT,Nat.reduceEqDiff,↓reduceIte,
      Int.cast_ofNat];norm_num1
private def cc (m : ℕ) : Matrix (Fin m) (Fin m) ℝ:=fun i j =>
 if i=j then 2 else if i.1+1=j.1∨j.1+1=i.1 then -1 else 0
private lemma fl : ∀ m:ℕ,(cc m).det=m+1
 | 0=>by simp only[det_fin_zero,Nat.cast_zero,zero_add]
 | 1=>by simp only[det_fin_one,cc,↓reduceIte,Nat.cast_one];norm_num1
 | m+2=>by
   rw[det_succ_row_zero,Fin.sum_univ_succ,Fin.sum_univ_succ,
    sum_eq_zero fun x _=>by simp only[cc,bS,Fin.val_zero,Fin.val_succ,zero_add,
     Nat.add_one_ne_zero,Nat.zero_ne_add_one,Nat.succ.injEq,or_self,↓reduceIte,
     mul_zero,zero_mul],add_zero,
    show (cc (m+2)).submatrix Fin.succ (Fin.succAbove 0)=cc (m+1) from
     Matrix.ext fun i j=>by simp only[submatrix_apply,Fin.succAbove_zero,cc,
      Fin.succ_inj,Fin.val_succ,Nat.add_right_cancel_iff]]
   have h1:((cc (m+2)).submatrix Fin.succ (Fin.succAbove (1:Fin (m+2)))).det =
     -(cc m).det := by
    rw[Matrix.det_succ_column_zero,Fin.sum_univ_succ,sum_eq_zero fun i _=>by
     change _*cc (m+2) i.succ.succ 0*_=0
     simp only[cc,bS,Fin.val_succ,Fin.val_zero,zero_add,Nat.add_one_ne_zero,
      Nat.zero_ne_add_one,Nat.succ.injEq,or_self,↓reduceIte,mul_zero,zero_mul],
     add_zero,
     show ((cc (m+2)).submatrix Fin.succ (Fin.succAbove 1)).submatrix
      (Fin.succAbove 0) Fin.succ=cc m from Matrix.ext fun i j=>by
      have c:∀ r:Fin m,Fin.succAbove (1:Fin (m+2)) r.succ=r.succ.succ:=fun r =>
       Fin.succAbove_of_le_castSucc _ _ (by simp only[Fin.le_iff_val_le_val,Fin.val_castSucc,
        Fin.val_succ,              Fin.val_one,              le_add_iff_nonneg_left,zero_le])
      simp[c,cc,Fin.succ_inj]]
    change (-1:ℝ)^(0:ℕ)*cc (m+2) 1 0*_=_
    simp only[pow_zero,one_mul,cc,Fin.val_one,Fin.val_zero,one_ne_zero,zero_add,
     or_true,↓reduceIte,neg_one_mul]
   rw[show (Fin.succ (0:Fin (m+1)):Fin (m+2))=1 from rfl,h1,fl (m+1),fl m]
   simp only[Fin.val_zero,Fin.val_one,pow_zero,pow_one,cc,zero_ne_one,
    zero_add,true_or,↓reduceIte,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat];ring1
private lemma gp : c8 gramA17A1 := by
 have sY:gramA17A1.IsSymm:=Matrix.ext fun i j=>by
  dsimp only[transpose_apply,gramA17A1]
  simp_rw[and_comm (a:=j.1=0) (b:=i.1=0),or_comm (a:=j.1=0 ∧ _),
    or_comm (a:=j.1=0),eq_comm (a:=j),or_comm (a:=j.1+1=i.1 ∧ _)]
 let R:Matrix (Fin 18) (Fin 20) ℝ:=fun i k =>
  if i.1 < 17 then if k.1=i.1 then 1 else if k.1=i.1+1 then -1 else 0
  else if k.1=18 then 1 else if k.1=19 then -1 else 0
 let c (j:ℕ):ℝ:=if j < 15 then (j+1)/6 else if j=15 then 10/6
  else if j=16 then 5/6 else if j=17 then 3/6 else 0
 let M:Matrix (Fin 18) (Fin 18) ℝ:=fun i j=>if i.1=0 then c j.1 else if i=j then 1 else 0
 have q:M*R=aY:=Matrix.ext fun i k=>by
  rw[mul_apply]
  by_cases hi0:i.1=0
  · simp only[M,hi0,↓reduceIte,aY]
    let f (j:ℕ):ℝ:=c j*(if j < 17 then if k.1=j then 1 else if k.1=j+1 then -1
      else 0 else if k.1=18 then 1 else if k.1=19 then -1 else 0)
    have o (j:ℕ) (h1:j < 17 → k.1≠j) (h2:k.1≠j+1) (h3:17 ≤ j → k.1 < 18):f j=0:=by
      dsimp only[f];split_ifs<;>first | exact mul_zero _ | omega
    have A (m:ℕ) (l:m < 18) (h:∀ j < 18,j≠m->f j=0) :
        (∑ j∈range 18,f j)=f m :=
      sum_eq_single m (fun j hj=>h j (mem_range.mp hj)) fun h=>absurd (mem_range.mpr l) h
    rw[Fin.sum_univ_eq_sum_range f 18]
    by_cases hk:k.1 < 17
    · by_cases hk0:k.1=0
      · rw[A 0 (by omega) fun j _ hj=>o j (fun _=>by omega) (by omega) fun _=>by omega]
        simp only[f,c,hk0,Nat.reduceLT,↓reduceIte,cz];norm_num1
      · rw[<-sum_subset (show {k.1-1,k.1} ⊆ range 18 from fun j hj=>by
            simp only[mem_insert,mem_singleton] at hj;exact mem_range.mpr (by omega))
          (fun j _ hj=>by
            simp only[mem_insert,mem_singleton,not_or] at hj
            exact o j (fun _=>by omega) (by omega) fun _=>by omega),sum_pair (by omega)]
        simp only[f,show k.1-1 < 17 by omega,hk,show k.1≠k.1-1 by omega,
          show k.1-1+1=k.1 by omega,↓reduceIte]
        by_cases h15:k.1 < 15
        · simp only[c,show k.1-1 < 15 by omega,h15,↓reduceIte,
            Nat.cast_sub (show 1 ≤ k.1 by omega),Nat.cast_one];ring1
        · rcases (show k.1=15∨k.1=16 by omega) with h | h <;>
            (simp only[c,h,Nat.reduceSub,Nat.reduceLT,Nat.reduceEqDiff,↓reduceIte,
             Nat.cast_ofNat];norm_num1)
    · by_cases h17:k.1=17
      · rw[A 16 (by omega) fun j _ hj=>o j (fun _=>by omega) (by omega) fun _=>by omega]
        simp only[f,c,h17,Nat.reduceLT,Nat.reduceEqDiff,↓reduceIte];norm_num1
      · rw[A 17 (by omega) fun j hj ab=>o j (fun _=>by omega) (by omega) fun _=>by omega]
        rcases (show k.1=18∨k.1=19 by omega) with h | h <;>
          (simp only[f,c,h,Nat.reduceLT,Nat.reduceEqDiff,↓reduceIte];norm_num1)
  · rw[sum_eq_single i (fun j _ hj=>by
      simp only[M,hi0,hj.symm,↓reduceIte,zero_mul]) (fun h=>absurd (mem_univ i) h)]
    simp only[M,hi0,↓reduceIte,one_mul,R,aY]
 have dM:M.det=1/6:=by
  rw[det_of_isUpperTriangular (fun i j (h:j < i)=>by
      simp only[M,show i.1≠0 by omega,h.ne',↓reduceIte]),
    prod_eq_single 0 (fun i _ hi=>by
      simp only[M,show i.1≠0 from fun h=>hi (Fin.ext h),↓reduceIte])
      (fun h=>absurd (mem_univ 0) h)]
  simp only[M,c,Fin.val_zero,Nat.reduceLT,↓reduceIte,CharP.cast_eq_zero];norm_num1
 have H:(R*R.transpose).det=36:=by
  have r (m:ℕ) (l:m < 17) (f:Fin 20->ℝ) :
      (∑ k:Fin 20,(if k.1=m then 1 else if k.1=m+1 then -1 else 0)*f k) =
        f ⟨m,by omega⟩-f ⟨m+1,by omega⟩:=by
    let a:Fin 20:=⟨m,by omega⟩;let b:Fin 20:=⟨m+1,by omega⟩
    rw[<-sum_subset (subset_univ {a,b}) fun k _ hk=>by
      simp only[mem_insert,mem_singleton,not_or,bS,a,b] at hk
      simp only[hk.1,hk.2,↓reduceIte,zero_mul],
      sum_pair (by simp only[ne_eq,bS,a,b];omega)]
    simp only[a,b,show ¬m+1=m by omega,↓reduceIte];ring1
  have bK:(R*R.transpose).submatrix ay ay=fromBlocks (cc 17) 0 0 (cc 1):=by
    ext (i | i) (j | j)
    · change (∑ k:Fin 20,R ⟨i.1,by omega⟩ k*R ⟨j.1,by omega⟩ k)=cc 17 i j
      simp only[R,i.2,j.2,↓reduceIte,r i.1 i.2,cc,bS]
      by_cases e0:i.1=j.1
      · simp only[e0,show ¬j.1+1=j.1 by omega,↓reduceIte];norm_num1
      · by_cases e1:i.1+1=j.1
        · simp only[<-e1,show ¬i.1=i.1+1 by omega,show ¬i.1=i.1+1+1 by omega,
            true_or,↓reduceIte];norm_num1
        · by_cases e2:j.1+1=i.1
          · simp only[<-e2,show ¬j.1+1=j.1 by omega,show ¬j.1+1+1=j.1 by omega,
             show ¬j.1+1+1=j.1+1 by omega,or_true,↓reduceIte];norm_num1
          · simp only[e0,e1,e2,show ¬i.1=j.1+1 by omega,show ¬i.1+1=j.1+1 by omega,
             or_self,↓reduceIte];norm_num1
    · change (∑ k:Fin 20,R ⟨i.1,by omega⟩ k*R ⟨17+j.1,by omega⟩ k)=0
      have hj:¬17+j.1 < 17:=by omega
      simp only[R,i.2,hj,↓reduceIte,r i.1 i.2,show i.1≠18 by omega,
        show i.1≠19 by omega,show i.1+1≠18 by omega,show i.1+1≠19 by omega];ring1
    · change (∑ k:Fin 20,R ⟨17+i.1,by omega⟩ k*R ⟨j.1,by omega⟩ k)=0
      have hi:¬17+i.1 < 17:=by omega
      rw[show (∑ k:Fin 20,R ⟨17+i.1,by omega⟩ k*R ⟨j.1,by omega⟩ k) =
        ∑ k:Fin 20,R ⟨j.1,by omega⟩ k*R ⟨17+i.1,by omega⟩ k from
          ag rfl fun _ _=>mul_comm _ _]
      simp only[R,j.2,hi,↓reduceIte,r j.1 j.2,show j.1≠18 by omega,
        show j.1≠19 by omega,show j.1+1≠18 by omega,show j.1+1≠19 by omega];ring1
    · rcases Fin.eq_zero i with rfl;rcases Fin.eq_zero j with rfl
      change (∑ k:Fin 20,R ⟨17,by omega⟩ k*R ⟨17,by omega⟩ k)=cc 1 0 0
      simp only[R,cc,show ¬(17:ℕ) < 17 by omega,↓reduceIte];have J:((18:Fin 20):ℕ)=18:=rfl
      have N:((19:Fin 20):ℕ)=19:=rfl
      rw[<-sum_subset (subset_univ {(18:Fin 20),19}) (fun k _ hk=>by
        simp only[mem_insert,mem_singleton,not_or,bS,J,N] at hk
        simp only[hk.1,hk.2,↓reduceIte,mul_zero]),
        sum_pair (fun e=>by have:=Y Fin.val e;rw[J,N] at this;omega)]
      simp only[J,N,show (19:ℕ)≠18 by omega,↓reduceIte];norm_num1
  have P:=Y Matrix.det bK;rw[det_submatrix_equiv_self,det_fromBlocks_zero₂₁,fl 17,fl 1] at P
  norm_num1 at P;exact P
 have Q:(gramA17A1.map (Int.cast:ℤ->ℝ)).det=1:=by
  rw[<-fj,<-q,transpose_mul,
    show M*R*(R.transpose*M.transpose)=M*(R*R.transpose)*M.transpose by
      simp only[Matrix.mul_assoc],det_mul,det_mul,det_transpose,dM,H];norm_num1
 have dZ:gramA17A1.det=1:=by
  have l:=(Int.castRingHom ℝ).map_det gramA17A1
  simp only[RingHom.mapMatrix_apply,eq_intCast] at l;exact_mod_cast l▸Q
 refine⟨⟨sY,fj▸gl aY fun v hv =>
  eq_zero_of_vecMul_eq_zero (Q.symm▸one_ne_zero)
    (by rw[<-fj,<-vecMul_vecMul,hv,zero_vecMul]),dZ⟩,Pi.single 0 1,?_⟩
 rw[single_dotProduct,one_mul,mulVec,dotProduct_single,mul_one]
 change ¬Even (3:ℤ);rintro ⟨k,hk⟩;omega
end

theorem oeis_a097913_generators_unimodular : IsStrictlyOddUnimodularGram gramZ ∧
    (IsUnimodularGram gramE8 ∧ ¬ IsStrictlyOddUnimodularGram gramE8) ∧
    IsStrictlyOddUnimodularGram gramD12Plus ∧
    IsStrictlyOddUnimodularGram gramA17A1 ∧
    (IsUnimodularGram gramD24Plus ∧ ¬ IsStrictlyOddUnimodularGram gramD24Plus) := by
  have hZ : IsStrictlyOddUnimodularGram gramZ := by
    refine ⟨⟨by ext i j; rfl, ?_, by simp [gramZ]⟩, fun _ => 1, ?_⟩
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; simp [gramZ]) fun x hx => ?_
      have hx0 : x 0 ≠ 0 := fun h => hx (funext fun | 0 => h)
      have : dotProduct (star x) ((gramZ.map (Int.cast : ℤ → ℝ)).mulVec x) = x 0 ^ 2 := by
        simp [dotProduct, Matrix.mulVec, gramZ, sq]
      rw [this]; exact sq_pos_of_ne_zero hx0
    · simp [dotProduct, Matrix.mulVec, gramZ]
  have hE8 : IsUnimodularGram gramE8 := gm ▸ fJ 4 (by omega) ⟨2, rfl⟩
  have hE8_even : ¬ IsStrictlyOddUnimodularGram gramE8 := by
    rintro ⟨_, v, hv⟩; apply hv;refine fK hE8.1 (fun i => ?_) v;simp only [gramE8]
    by_cases h0 : i.1 = 0
    · rw [if_pos ⟨h0, h0⟩]; exact ⟨2, rfl⟩
    · by_cases h7 : i.1 = 7
      · simp [h7]
      · simp [h0, h7]
  have hD12 : IsStrictlyOddUnimodularGram gramD12Plus := by
    refine ⟨gn ▸ fJ 6 (by omega) ⟨3, rfl⟩, Pi.single ⟨11, by omega⟩ 1, ?_⟩
    have : dotProduct (Pi.single (⟨11, by omega⟩ : Fin 12) (1 : ℤ))
        (gramD12Plus.mulVec (Pi.single ⟨11, by omega⟩ 1)) = 3 := by
      let p : Fin 12 := ⟨11, by omega⟩
      change dotProduct (Pi.single p (1 : ℤ)) (gramD12Plus.mulVec (Pi.single p 1)) = 3
      rw [dotProduct, Finset.sum_eq_single p (fun i _ hi => by simp [hi])
        (by simp)]
      simp [p, Matrix.mulVec, dotProduct, Pi.single_apply, gramD12Plus]
    rw [this]; rintro ⟨k, hk⟩; omega
  have hD24 : IsUnimodularGram gramD24Plus := go ▸ fJ 12 (by omega) ⟨6, rfl⟩
  have hD24_even : ¬ IsStrictlyOddUnimodularGram gramD24Plus := by
    rintro ⟨_, v, hv⟩; apply hv;refine fK hD24.1 (fun i => ?_) v;simp only [gramD24Plus]
    by_cases h0 : i.1 = 0
    · rw [if_pos ⟨h0, h0⟩]; exact ⟨2, rfl⟩
    · by_cases h23 : i.1 = 23
      · rw [if_neg (by omega), if_pos ⟨h23, h23⟩]; exact ⟨3, rfl⟩
      · simp [h0, h23]
  exact ⟨hZ, ⟨hE8, hE8_even⟩, hD12, gp, ⟨hD24, hD24_even⟩⟩
section
open Finset Matrix
private def co {m n : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)
  (H : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin (m+n)) (Fin (m+n)) ℤ :=
 (fromBlocks G 0 0 H).submatrix ay.symm ay.symm
private lemma d9 {m n : ℕ} (G : Matrix (Fin m) (Fin m) ℤ)
   (H : Matrix (Fin n) (Fin n) ℤ) (u v : Fin (m + n) -> ℤ) :
   dotProduct u ((co G H).mulVec v) =
    dotProduct (fun i : Fin m => u (ay (Sum.inl i)))
     (G.mulVec (fun i : Fin m => v (ay (Sum.inl i)))) +
    dotProduct (fun j : Fin n => u (ay (Sum.inr j)))
     (H.mulVec (fun j : Fin n => v (ay (Sum.inr j)))) := by
 simp only[co,dotProduct,mulVec,Matrix.submatrix_apply]
 rw[<-Equiv.sum_comp ay];simp only[Fintype.sum_sum_type,Equiv.symm_apply_apply];congr 1
 · refine ag rfl fun i _ => ?_
   congr 1;rw[<-Equiv.sum_comp ay];simp[Fintype.sum_sum_type,Equiv.symm_apply_apply]
 · refine ag rfl fun j _ => ?_
   congr 1;rw[<-Equiv.sum_comp ay];simp[Fintype.sum_sum_type,Equiv.symm_apply_apply]
private lemma cE {m n : ℕ} {G : Matrix (Fin m) (Fin m) ℤ}
   {H : Matrix (Fin n) (Fin n) ℤ} (c : aR G) (l : aR H) :
   aR (co G H) := by
 refine⟨?_,?_,?_⟩
 · ext i j;simp only[co,transpose_apply,Matrix.submatrix_apply]
   rcases ay.symm i with a | a<;>rcases ay.symm j with b | b
   · simpa[transpose_apply] using Y (fun M=>M a b) c.1
   · simp
   · simp
   · simpa[transpose_apply] using Y (fun M=>M a b) l.1
 · have o:(co G H).map (Int.cast:ℤ->ℝ)=(fromBlocks (G.map (Int.cast:ℤ ->
     ℝ)) 0 0 (H.map (Int.cast:ℤ->ℝ))).submatrix ay.symm ay.symm:=by
     ext i j;simp only[co,map_apply,Matrix.submatrix_apply]
     rcases ay.symm i with a | a<;>rcases ay.symm j with b | b
     exacts[rfl,Int.cast_zero,Int.cast_zero,rfl]
   rw[o];refine PosDef.of_dotProduct_mulVec_pos ?_ fun x J => ?_
   · ext i j;simp only[conjTranspose_apply,star_trivial,Matrix.submatrix_apply]
     rcases ay.symm i with a | a<;>rcases ay.symm j with b | b
     · simpa[transpose_apply] using Y (fun M=>(M a b:ℝ)) c.1
     · simp
     · simp
     · simpa[transpose_apply] using Y (fun M=>(M a b:ℝ)) l.1
   · let q:Fin m->ℝ:=fun i=>x (ay (Sum.inl i))
     let r:Fin n->ℝ:=fun j=>x (ay (Sum.inr j))
     have A:dotProduct (star x) (((fromBlocks (G.map (Int.cast:ℤ->ℝ)) 0 0
          (H.map (Int.cast:ℤ->ℝ))).submatrix
           ay.symm ay.symm).mulVec x) =
         dotProduct (star q) ((G.map (Int.cast:ℤ->ℝ)).mulVec q) +
         dotProduct (star r) ((H.map (Int.cast:ℤ->ℝ)).mulVec r):=by
       simp only[dotProduct,mulVec,Matrix.submatrix_apply,star_trivial,q,r]
       rw[<-Equiv.sum_comp ay];simp only[Fintype.sum_sum_type,Equiv.symm_apply_apply]
       congr 1<;>refine ag rfl fun _ _ => ?_<;>congr 1 <;>
         rw[<-Equiv.sum_comp ay] <;>
         simp[Fintype.sum_sum_type,Equiv.symm_apply_apply]
     rw[A]
     have v:q≠0∨r≠0:=by
       by_contra h;rw[not_or,not_ne_iff,not_ne_iff] at h;apply J;ext k
       obtain⟨s,rfl⟩:=ay.surjective k;rcases s with i | j
       · exact congrFun h.1 i
       · exact congrFun h.2 j
     rcases v with h1 | h2
     · exact add_pos_of_pos_of_nonneg (c.2.1.dotProduct_mulVec_pos h1)
         (l.2.1.posSemidef.dotProduct_mulVec_nonneg r)
     · exact add_pos_of_nonneg_of_pos (c.2.1.posSemidef.dotProduct_mulVec_nonneg q)
         (l.2.1.dotProduct_mulVec_pos h2)
 · simp only[co,Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,c.2.2,l.2.2,mul_one]
private def dw {m n : ℕ} (h : m = n) (G : Matrix (Fin m) (Fin m) ℤ) :
  Matrix (Fin n) (Fin n) ℤ :=
 G.submatrix (finCongr h.symm) (finCongr h.symm)
private lemma cX {m n : ℕ} (h : m = n) (G : Matrix (Fin m) (Fin m) ℤ) :
  (aR G -> aR (dw h G)) ∧
  (c8 G -> c8 (dw h G)) ∧
  genus2Theta (dw h G) = genus2Theta G := by
 subst h;have c:dw rfl G=G:=by ext i j;rfl
 simp[c]
private def cN {d : ℕ} (G : Matrix (Fin d) (Fin d) ℤ) :
   ∀ k : ℕ,Matrix (Fin (d*k)) (Fin (d*k)) ℤ
 | 0=>0
 | k+1=>co (cN G k) G
private lemma bt {d : ℕ} {G : Matrix (Fin d) (Fin d) ℤ}
   (hG : aR G) : ∀ k:ℕ,aR (cN G k)
 | 0=>⟨by ext i j;exact Fin.elim0 i,
    PosDef.of_dotProduct_mulVec_pos (by ext i j;exact Fin.elim0 i)
      (fun x hx=>absurd (funext fun i=>Fin.elim0 i) hx),
    by simp[cN]⟩
 | k+1=>cE (bt hG k) hG
private lemma il {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ}
  (h : 18 * t.1 + 8 * t.2.1 + 12 * t.2.2.1 + 24 * t.2.2.2 ≤ n) :
  1 * (n - (18 * t.1 + 8 * t.2.1 + 12 * t.2.2.1 + 24 * t.2.2.2)) +
   18 * t.1 + 8 * t.2.1 + 12 * t.2.2.1 + 24 * t.2.2.2 = n := by omega

private def cp (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Matrix (Fin n) (Fin n) ℤ :=
 if h:18*t.1+8*t.2.1+12*t.2.2.1+24*t.2.2.2 ≤ n then
  dw (il h) (co (co (co
      (co (cN gramZ (n-(18*t.1+8*t.2.1+12*t.2.2.1 +
       24*t.2.2.2))) (cN gramA17A1 t.1))
      (cN gramE8 t.2.1))
     (cN gramD12Plus t.2.2.1))
    (cN gramD24Plus t.2.2.2))
 else dw (Nat.one_mul n) (cN gramZ n)
private lemma et {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (l : A.PosDef) :
   ∃ c : ℝ,0 < c∧∀ v:Fin n->ℝ,c*∑ i:Fin n,v i^2 ≤ dotProduct v (A.mulVec v) := by
 cases n with
 | zero=>exact⟨1,one_pos,fun _=>by simp[dotProduct]⟩
 | succ m =>
   let S:Set (EuclideanSpace ℝ (Fin (m+1))):=Metric.sphere 0 1
   have N:IsCompact S:=isCompact_sphere 0 1
   have am:S.Nonempty:=⟨EuclideanSpace.single 0 1,by simp[S]⟩
   let q:EuclideanSpace ℝ (Fin (m+1))->ℝ :=
     fun x=>dotProduct (x:Fin (m+1)->ℝ) (A.mulVec (x:Fin (m+1)->ℝ))
   have P:Continuous q:=by
     simp only[q,dotProduct,mulVec]
     have Q:∀ k:Fin (m+1),Continuous (fun x:EuclideanSpace ℝ (Fin (m+1)) =>
       (x:Fin (m+1)->ℝ) k):=fun k =>
      (continuous_apply k).comp (EuclideanSpace.equiv (Fin (m+1)) ℝ).continuous
     exact continuous_finsetSum _ fun i _ =>
      (Q i).mul (continuous_finsetSum _ fun j _=>continuous_const.mul (Q j))
   obtain⟨x0,a3,mN⟩:=N.exists_isMinOn am P.continuousOn
   have H:(x0:Fin (m+1)->ℝ)≠0:=fun h=>by
     have h1 : ‖x0‖=1:=mem_sphere_zero_iff_norm.mp a3;have h0:x0=0:=by ext i;exact congrFun h i
     simp only[h0,norm_zero,zero_ne_one] at h1
   refine⟨q x0,l.dotProduct_mulVec_pos H,fun v => ?_⟩
   by_cases hv:v=0
   · subst hv;simp[dotProduct]
   · let r:EuclideanSpace ℝ (Fin (m+1)):=(WithLp.equiv 2 _).symm v
     have o:0 < ‖r‖ := norm_pos_iff.mpr fun h=>hv (by ext i;exact Y (· i) h)
     have a0 : ‖r‖ ^ 2=∑ i:Fin (m+1),v i^2:=by
      rw[EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg fun i _=>sq_nonneg _)]
      refine ag rfl fun i _=>Real.norm_eq_abs (v i)▸sq_abs (v i)
     let u:EuclideanSpace ℝ (Fin (m+1)):=‖r‖⁻¹ • r
     have a1:u∈S:=by rw[mem_sphere_zero_iff_norm,norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ o.ne']
     have ab:q x0 ≤ q u:=mN a1
     have J:q u=(‖r‖ ^ 2)⁻¹*dotProduct v (A.mulVec v):=by
      simp only[q,u,dotProduct,mulVec,mul_sum]
      exact ag rfl fun i _=>ag rfl fun j _=>by
       have a2:(‖r‖ ^ 2)⁻¹=‖r‖⁻¹ ^ 2:=(inv_pow ‖r‖ 2).symm
       change ‖r‖⁻¹*v i*(A i j*(‖r‖⁻¹*v j))=(‖r‖ ^ 2)⁻¹*(v i*(A i j*v j));rw[a2];ring1
     rw[J] at ab;have M:=aE ab (sq_nonneg ‖r‖)
     rw[mul_inv_cancel_left₀ (pow_ne_zero 2 o.ne'),a0,mul_comm] at M;exact M
private lemma cO {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
  (l : aR G) (a b c : ℤ) :
  Set.Finite {p : (Fin n -> ℤ) × (Fin n -> ℤ) | dotProduct p.1 (G.mulVec p.1) = a ∧
    dotProduct p.1 (G.mulVec p.2) = b ∧ dotProduct p.2 (G.mulVec p.2) = c} ∧
  (genus2RepCount G a b c ≠ 0 -> 0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c) := by
 let GR:Matrix (Fin n) (Fin n) ℝ:=G.map (Int.cast:ℤ->ℝ)
 have o:∀ u v:Fin n->ℤ,((dotProduct u (G.mulVec v):ℤ):ℝ) =
      dotProduct (fun i=>(u i:ℝ)) (GR.mulVec (fun i=>(v i:ℝ))):=fun u v=>by
  simp[GR,dotProduct,mulVec]
 obtain⟨γ,hγ,b3⟩:=et l.2.1
 have q:∀ M:ℤ,Set.Finite {u:Fin n->ℤ | dotProduct u (G.mulVec u)=M} := by
  intro M;let Q:ℕ:=Nat.ceil (max 0 ((M:ℝ) / γ))
  let a2:Set (Fin n->ℤ):=Set.pi Set.univ (fun _=>Set.Icc (-(Q:ℤ)) (Q:ℤ))
  have am:a2.Finite:=Set.Finite.pi fun _=>Set.finite_Icc _ _;refine am.subset fun u hu i _ => ?_
  have a3 : γ * (u i:ℝ)^2 ≤ (M:ℝ):=by
    have h1:(u i:ℝ)^2 ≤ ∑ j:Fin n,(u j:ℝ)^2:=single_le_sum (f :=
       fun j:Fin n=>(u j:ℝ)^2) (fun j _=>sq_nonneg _) (mem_univ i)
    have h2:=b3 (fun j=>(u j:ℝ));rw[<-o u u,hu] at h2;exact (aE h1 hγ.le).trans h2
  have a4:(u i:ℝ)^2 ≤ (Q:ℝ)^2:=by
    have h1:(u i:ℝ)^2 ≤ (Q:ℝ) :=
      ((le_div_iff₀' hγ).mpr a3).trans ((le_max_right _ _).trans (Nat.le_ceil _))
    have hB:(u i:ℝ)^2 ≤ ((u i)^2:ℤ):=by push_cast;exact le_rfl
    by_cases hB0:Q=0
    · have:(u i:ℝ)^2 ≤ 0:=by simpa[hB0] using h1
      have:(u i:ℝ)^2=0:=le_antisymm this (sq_nonneg _);simp[this,hB0]
    · have a5:(1:ℝ) ≤ (Q:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hB0
      nlinarith only[h1,a5]
  have J:=abs_le_of_sq_le_sq' a4 (Nat.cast_nonneg Q)
  exact⟨by exact_mod_cast J.1,by exact_mod_cast J.2⟩
 have a0:Set.Finite {p:(Fin n->ℤ) × (Fin n->ℤ) | dotProduct p.1 (G.mulVec p.1)=a ∧
  dotProduct p.1 (G.mulVec p.2)=b ∧
  dotProduct p.2 (G.mulVec p.2) =
  c} := ((q a).prod (q c)).subset fun p hp=>⟨hp.1,hp.2.2⟩
 refine⟨a0,fun b4 => ?_⟩
 have A:Nonempty {p:(Fin n->ℤ) × (Fin n->ℤ) // dotProduct p.1 (G.mulVec p.1)=a ∧
  dotProduct p.1 (G.mulVec p.2)=b∧dotProduct p.2 (G.mulVec p.2)=c} := by
  by_contra hemp;rw[not_nonempty_iff] at hemp;exact b4 (by simp[genus2RepCount])
 rcases A with⟨⟨⟨x,y⟩,ha,hb,hc⟩⟩;have N:=l.2.1.posSemidef
 have a1:(0:ℝ) ≤ (a:ℝ):=by rw[<-ha,o];exact N.dotProduct_mulVec_nonneg _
 have a6:(0:ℝ) ≤ (c:ℝ):=by rw[<-hc,o];exact N.dotProduct_mulVec_nonneg _
 have r:dotProduct y (G.mulVec x)=b:=by
  rw[<-hb];simp only[dotProduct,mulVec,mul_sum]
  rw[sum_comm];refine ag rfl fun i _=>ag rfl fun j _ => ?_
  have hg:G j i=G i j:=by simpa[transpose_apply] using Y (fun M=>M i j) l.1
  rw[hg];ring1
 have P:∀ t:ℝ,0 ≤ (a:ℝ)*t^2+2*(b:ℝ)*t+(c:ℝ):=fun t=>by
  let w:Fin n->ℝ:=fun i=>t*(x i:ℝ)+(y i:ℝ)
  have hw:=N.dotProduct_mulVec_nonneg w
  have eX:dotProduct (star w) (GR.mulVec w)=(a:ℝ)*t^2+2*(b:ℝ)*t+(c:ℝ):=by
    have a7:(a:ℝ)=dotProduct (fun i=>(x i:ℝ)) (GR.mulVec (fun i=>(x i:ℝ))):=by rw[<-o,ha]
    have a8:(b:ℝ)=dotProduct (fun i=>(x i:ℝ)) (GR.mulVec (fun i=>(y i:ℝ))):=by rw[<-o,hb]
    have a9:(c:ℝ)=dotProduct (fun i=>(y i:ℝ)) (GR.mulVec (fun i=>(y i:ℝ))):=by rw[<-o,hc]
    rw[a7,a8,a9]
    have bd:dotProduct (fun i=>(y i:ℝ)) (GR.mulVec (fun i=>(x i:ℝ))) =
       dotProduct (fun i=>(x i:ℝ)) (GR.mulVec (fun i=>(y i:ℝ))):=by
      rw[<-o,<-o,r,hb]
    have ab:dotProduct (star w) (GR.mulVec w) =
      t^2*dotProduct (fun i=>(x i:ℝ)) (GR.mulVec (fun i=>(x i:ℝ))) +
      t*dotProduct (fun i=>(x i:ℝ)) (GR.mulVec (fun i=>(y i:ℝ))) +
      t*dotProduct (fun i=>(y i:ℝ)) (GR.mulVec (fun i=>(x i:ℝ))) +
       dotProduct (fun i=>(y i:ℝ)) (GR.mulVec (fun i=>(y i:ℝ))):=by
      simp only[star_trivial,dotProduct,mulVec,mul_sum]
      simp_rw[show ∀ i j:Fin n,w i*(GR i j*w j)=t^2*((x i:ℝ)*(GR i j*(x j:ℝ))) +
       t*((x i:ℝ)*(GR i j*(y j:ℝ)))+t*((y i:ℝ)*(GR i j*(x j:ℝ))) +
       (y i:ℝ)*(GR i j*(y j:ℝ)) from fun i j=>by dsimp only[w];ring1]
      simp only[sum_add_distrib]
    rw[ab,bd];ring1
  rwa [<-eX]
 have b0:(b:ℝ)^2 ≤ (a:ℝ)*(c:ℝ):=by
  by_cases ha_eq:(a:ℝ)=0
  · by_cases hb_eq:(b:ℝ)=0
    · simp[ha_eq,hb_eq]
    · exfalso;have:=P (-(c+1)/(2*b))
      have b1:2*(b:ℝ)≠0:=mul_ne_zero two_ne_zero hb_eq
      rw[ha_eq,zero_mul,zero_add,mul_div_cancel₀ _ b1] at this;linarith
  · have H:0 < (a:ℝ):=lt_of_le_of_ne a1 (Ne.symm ha_eq)
    have:=ah H.le (P (-(b:ℝ)/(a:ℝ)));have b2:(a:ℝ)*(-(b:ℝ)/(a:ℝ)) = -(b:ℝ):=mul_div_cancel₀ _ H.ne'
    have b5:(a:ℝ)*((a:ℝ)*(-(b:ℝ)/(a:ℝ))^2 +
      2*(b:ℝ)*(-(b:ℝ)/(a:ℝ))+(c:ℝ)) =
       (a:ℝ)*(c:ℝ)-(b:ℝ)^2:=by
      linear_combination ((a:ℝ)*(-(b:ℝ)/(a:ℝ))+(b:ℝ))*b2
    linarith
 exact⟨by exact_mod_cast a1,by exact_mod_cast a6,by exact_mod_cast b0⟩
private lemma gq {m n : ℕ} {G : Matrix (Fin m) (Fin m) ℤ}
   {H : Matrix (Fin n) (Fin n) ℤ} (l : aR G) (o : aR H) :
   genus2Theta (co G H) = genus2Conv (genus2Theta G) (genus2Theta H) := by
 have am:=cE l o;ext ⟨a,b,c⟩;simp only[genus2Theta,genus2Conv]
 by_cases hac:0 ≤ a∧0 ≤ c
 · rw[ai hac];classical
   let Idx:Finset (ℤ × ℤ × ℤ):=(Icc 0 a).biUnion fun a₁ =>
     (Icc 0 c).biUnion fun c₁ => ((Icc (-(a+c)) (a+c)).filter fun b₁ =>
       b₁ ^ 2 ≤ a₁ * c₁ ∧ (b-b₁)^2 ≤ (a-a₁)*(c-c₁)).image fun b₁ => (a₁,b₁,c₁)
   have r:∀ {k} (M:Matrix (Fin k) (Fin k) ℤ) (hM:aR M) x y z,
     genus2RepCount M x y z=(cO hM x y z).1.toFinset.card :=
     fun _ hM x y z=>by rw[<-Set.ncard_coe_finset,Set.Finite.coe_toFinset];rfl
   have a4:(∑ a₁ ∈ Icc 0 a,∑ c₁ ∈ Icc 0 c,∑ b₁ ∈ (Icc (-(a+c)) (a+c)).filter (fun b₁ =>
         b₁ ^ 2 ≤ a₁ * c₁ ∧ (b-b₁)^2 ≤ (a-a₁)*(c-c₁)),
       (genus2RepCount G a₁ b₁ c₁ : ℚ)*genus2RepCount H (a-a₁) (b-b₁) (c-c₁)) =
       ((Idx.sigma fun t=>(cO l t.1 t.2.1 t.2.2).1.toFinset ×ˢ
         (cO o (a-t.1) (b-t.2.1) (c-t.2.2)).1.toFinset).card:ℕ):=by
     simp only[Idx,card_sigma,card_product,<-r _ l,<-r _ o,Nat.cast_sum,Nat.cast_mul]
     rw[sum_biUnion fun x _ y _ h=>disjoint_left.mpr fun z h1 h2=>h (by
       rcases mem_biUnion.mp h1 with⟨_,_,w⟩;rcases mem_image.mp w with⟨_,_,e1⟩
       rcases mem_biUnion.mp h2 with⟨_,_,w⟩
       rcases mem_image.mp w with⟨_,_,e2⟩;exact Y Prod.fst (e1.trans e2.symm))]
     refine ag rfl fun a₁ _ => ?_
     rw[sum_biUnion fun x _ y _ h=>disjoint_left.mpr fun z h1 h2=>h (by
       rcases mem_image.mp h1 with⟨_,_,e1⟩
       rcases mem_image.mp h2 with⟨_,_,e2⟩;exact Y (·.2.2) (e1.trans e2.symm))]
     exact ag rfl fun c₁ _=>(sum_image
       (f:=fun i:ℤ × ℤ × ℤ=>(genus2RepCount G i.1 i.2.1 i.2.2:ℚ) *
         (genus2RepCount H (a-i.1) (b-i.2.1) (c-i.2.2):ℚ))
       (g:=fun b₁ : ℤ=>(a₁,b₁,c₁))
       fun _ _ _ _ h=>Y (fun q:ℤ × ℤ × ℤ=>q.2.1) h).symm
   rw[a4,r _ am];congr 1
   refine card_bij (fun p _ =>
       let A:=fun i=>p.1 (ay (Sum.inl i))
       let J:=fun i=>p.2 (ay (Sum.inl i))
       ⟨(dotProduct A (G.mulVec A),dotProduct A (G.mulVec J),dotProduct J (G.mulVec J)),
         ((A,J),(fun j=>p.1 (ay (Sum.inr j)),
         fun j=>p.2 (ay (Sum.inr j))))⟩)
     (fun p hp => ?_) (fun p1 _ p2 _ h => ?_) (fun⟨⟨a1,b1,c1⟩,⟨A,J⟩,x2,y2⟩ hq => ?_)
   · rw[da] at hp;rcases hp with⟨ea,eb,ec⟩
     rw[d9] at ea eb ec
     have nz:∀ {k} {M:Matrix (Fin k) (Fin k) ℤ} (hM:aR M) {u v:Fin k->ℤ}
         {x y z},dotProduct u (M.mulVec u)=x->dotProduct u (M.mulVec v)=y ->
         dotProduct v (M.mulVec v)=z->0 ≤ x∧0 ≤ z∧y^2 ≤ x*z :=
       fun {k M} hM {u v x y z} ex ey ez=>(cO hM x y z).2 (by
         rw[r _ hM];exact card_ne_zero.mpr ⟨(u,v),(da _).mpr ⟨ex,ey,ez⟩⟩)
     rcases nz l rfl rfl rfl with⟨N,P,s1⟩
     have a0:dotProduct (fun j=>p.1 (ay (Sum.inr j)))
         (H.mulVec fun j=>p.1 (ay (Sum.inr j))) =
         a-dotProduct (fun i=>p.1 (ay (Sum.inl i)))
          (G.mulVec fun i=>p.1 (ay (Sum.inl i))):=eq_sub_of_add_eq' ea
     have a2:dotProduct (fun j=>p.1 (ay (Sum.inr j)))
         (H.mulVec fun j=>p.2 (ay (Sum.inr j))) =
         b-dotProduct (fun i=>p.1 (ay (Sum.inl i)))
          (G.mulVec fun i=>p.2 (ay (Sum.inl i))):=eq_sub_of_add_eq' eb
     have a3:dotProduct (fun j=>p.2 (ay (Sum.inr j)))
         (H.mulVec fun j=>p.2 (ay (Sum.inr j))) =
         c-dotProduct (fun i=>p.2 (ay (Sum.inl i)))
          (G.mulVec fun i=>p.2 (ay (Sum.inl i))):=eq_sub_of_add_eq' ec
     rcases nz o a0 a2 a3 with⟨Q,ab,s2⟩
     refine mem_sigma.mpr ⟨by
       simp only[Idx,mem_biUnion,mem_Icc,mem_image,mem_filter]
       exact⟨_,⟨N,by linarith only[Q]⟩,_,⟨P,by linarith only[ab]⟩,_,
         ⟨abs_le_of_sq_le_sq' (by nlinarith only[s1,N,P,Q,ab])
          (by linarith only[N,P,Q,ab]),s1,s2⟩,rfl⟩,
       mem_product.mpr ⟨(da _).mpr ⟨rfl,rfl,rfl⟩,(da _).mpr ⟨a0,a2,a3⟩⟩⟩
   · have hp:=heq_iff_eq.mp (Sigma.mk.inj_iff.mp h).2;simp only[cn] at hp
     ext k<;>obtain⟨i | j,rfl⟩:=ay.surjective k
     · exact congrFun hp.1.1 i
     · exact congrFun hp.2.1 j
     · exact congrFun hp.1.2 i
     · exact congrFun hp.2.2 j
   · simp only[mem_sigma,mem_product,da] at hq
     rcases hq with⟨_,⟨e1,e2,e3⟩,f1,f2,f3⟩
     exact⟨(Sum.elim A x2 ∘ ay.symm,Sum.elim J y2 ∘ ay.symm),
       (da _).mpr (by
         change dotProduct _ _=a∧dotProduct _ _=b∧dotProduct _ _=c;rw[d9,d9,d9]
         have g1:(fun i=>(Sum.elim A x2 ∘ ay.symm)
          (ay (Sum.inl i)))=A:=funext fun _=>by simp
         have g2:(fun j=>(Sum.elim A x2 ∘ ay.symm)
          (ay (Sum.inr j)))=x2:=funext fun _=>by simp
         have g3:(fun i=>(Sum.elim J y2 ∘ ay.symm)
          (ay (Sum.inl i)))=J:=funext fun _=>by simp
         have g4:(fun j=>(Sum.elim J y2 ∘ ay.symm)
          (ay (Sum.inr j)))=y2:=funext fun _=>by simp
         rw[g1,g2,g3,g4,e1,e2,e3,f1,f2,f3];exact⟨by ring1,by ring1,by ring1⟩),
       by simp[e1,e2,e3]⟩
 · rw[ad hac,show genus2RepCount (co G H) a b c=0 by
     by_contra h;rcases (cO am a b c).2 h with⟨u,v,_⟩;exact hac ⟨u,v⟩]
   simp
end
private noncomputable abbrev B : ℝ:=Real.pi
private noncomputable abbrev aa : ℝ->ℝ:=Real.exp
private lemma k0 {n : ℕ} {u : Fin n -> ℤ} (h : (fun i => (u i : ℝ)) = 0) : u=0 :=
 funext fun i=>Int.cast_injective (α := ℝ) (by simpa using congrFun h i)
open Filter in
private lemma k1 {c : ℝ} (h : 0 < c) (K : ℝ) :
 Tendsto (fun x : ℝ => K * aa (-c * x)) atTop (nhds 0) := by
 simpa using (Real.tendsto_exp_atBot.comp
  (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos h) tendsto_id)).const_mul K
private lemma k2 {c : ℝ} (h : 0 < c) (K : ℝ) :
 Filter.Tendsto (fun x : ℝ => K * aa (-c * x⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
 simpa using (Real.tendsto_exp_atBot.comp
  (Filter.Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos h) tendsto_inv_nhdsGT_zero)).const_mul K
private lemma k3 {α : Type*} {f : α -> ℂ} {g : α -> ℝ} (c : Summable g) {C : ℝ}
 (h : ∀ a, ‖f a‖ ≤ C * g a) : ‖∑' a,f a‖ ≤ C*∑' a,g a := by
 have l:=(c_ (c.mul_left C) h).norm
 exact (norm_tsum_le_tsum_norm l).trans
  ((Summable.tsum_le_tsum h l (c.mul_left C)).trans_eq tsum_mul_left)
open Finset in
private lemma k4 {n : ℕ} (x : Fin n -> ℝ) (w : Fin n -> ℂ) :
 ‖dotProduct (fun i => (x i : ℂ)) w‖ ≤ (∑ i, ‖w i‖) * ∑ i, |x i| :=
 (norm_sum_le _ _).trans (by
  rw [sum_mul]; refine sum_le_sum fun i _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
  exact aE (single_le_sum (f := fun j => |x j|)
   (fun _ _ => abs_nonneg _) (mem_univ i)) (norm_nonneg _))
private lemma k5 (z : ℤ) : (0:ℝ) ≤ (z:ℝ)*((z:ℝ)+1) := by
 have:0≤z*(z+1):=by
  rcases le_or_gt 0 z with h | h
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
 exact_mod_cast this
open Matrix in
private lemma k6 (u v : Fin 18 -> ℤ) :
 ((dotProduct u (gramA17A1.mulVec v) : ℤ) : ℝ) =
  ∑ k : Fin 20,aY.transpose.mulVec (fun i=>(u i:ℝ)) k *
   aY.transpose.mulVec (fun i=>(v i:ℝ)) k := by
 have c:(((u⬝ᵥ(gramA17A1.mulVec v)):ℤ):ℝ)=dotProduct (fun i=>(u i:ℝ))
   ((gramA17A1.map (Int.cast:ℤ->ℝ)).mulVec (fun i=>(v i:ℝ))):=by
  simp[dotProduct,mulVec]
 rw[c,<-fj,<-mulVec_mulVec,dotProduct_mulVec,<-mulVec_transpose,dotProduct]
private def k7 (u : Fin 18 -> ℤ) (k : Fin 20) : ℤ :=
 (if k.1 < 15 then u 0/6 else if k.1 < 18 then -5*(u 0/6)
  else if k.1=18 then 3*(u 0/6) else -3*(u 0/6)) +
 (if h:1 ≤ k.1∧k.1 < 17 then u ⟨k.1,by omega⟩ else 0) -
 (if h:2 ≤ k.1∧k.1 < 18 then u ⟨k.1-1,by omega⟩ else 0) +
 (if k.1=18 then u 17 else if k.1=19 then -u 17 else 0)
open Finset Matrix in
private lemma k8 (u : Fin 18 -> ℤ) (k : Fin 20) :
 aY.transpose.mulVec (fun i => (u i : ℝ)) k =
  if k.1 < 15 then (k7 u k : ℝ) + ((u 0 % 6 : ℤ) : ℝ) / 6
  else if k.1 < 18 then (k7 u k : ℝ) - 5 * ((u 0 % 6 : ℤ) : ℝ) / 6
  else if k.1 = 18 then (k7 u k : ℝ) + ((u 0 % 6 : ℤ) : ℝ) / 2
  else (k7 u k : ℝ) - ((u 0 % 6 : ℤ) : ℝ) / 2 := by
 have q:(u 0:ℝ)=6*((u 0/6:ℤ):ℝ)+((u 0 % 6:ℤ):ℝ):=by
  exact_mod_cast (Int.mul_ediv_add_emod (u 0) 6).symm
 let M:Finset (Fin 18):=(univ.erase 0).erase 17
 have l:∀ i:Fin 18,i∈M↔i.1≠0∧i.1<17:=fun i=>by
  have:=i.2;simp only[M,mem_erase,mem_univ,and_true,ne_eq,bS]
  exact⟨fun⟨a,b⟩=>⟨b,by change i.1≠17 at a;omega⟩,fun⟨b,_⟩=>⟨by change i.1≠17;omega,b⟩⟩
 have c:∀ d:ℕ,(∑ i∈M,if k.1=i.1+d then (u i:ℝ) else 0) =
  ((if h:1+d≤k.1∧k.1<17+d then u ⟨k.1-d,by omega⟩ else 0:ℤ):ℝ):=fun d=>by
  by_cases h:1+d≤k.1∧k.1<17+d
  · rw[dif_pos h,sum_eq_single (⟨k.1-d,by omega⟩:Fin 18)
     (fun i _ r=>ad fun e=>r (Fin.ext (by change i.1=k.1-d;omega)))
     (fun v=>absurd ((l _).mpr ⟨by change k.1-d≠0;omega,
      by change k.1-d<17;omega⟩) v),ai (by change k.1=k.1-d+d;omega)]
  · rw[dif_neg h,Int.cast_zero];exact sum_eq_zero fun i hi=>ad (by have:=(l i).mp hi;omega)
 have o:∀ i∈M,aY i k*(u i:ℝ) =
  (if k.1=i.1+0 then (u i:ℝ) else 0)-(if k.1=i.1+1 then (u i:ℝ) else 0) :=
  fun i hi=>by
   simp only[aY,ad ((l i).mp hi).1,ai ((l i).mp hi).2,add_zero]
   by_cases e1:k.1=i.1
   · simp only[ai e1,ad (by omega:k.1≠i.1+1),one_mul,sub_zero]
   · simp only[ad e1,zero_sub]
     by_cases e2:k.1=i.1+1<;>[simp only[ai e2];simp only[ad e2]]<;>ring1
 simp only[mulVec,dotProduct,transpose_apply]
 rw[<-add_sum_erase _ _ (mem_univ (0:Fin 18)),
  <-sum_erase_add _ _ (show (17:Fin 18)∈univ.erase 0 from
   mem_erase.mpr ⟨fun h=>by have:=Y Fin.val h;change 17=0 at this;omega,mem_univ _⟩),
  ag rfl o,sum_sub_distrib,c 0,c 1,q]
 simp only[add_zero,Nat.sub_zero,aY,bw,↓reduceIte,
  show (17:Fin 18).1=17 from rfl,show (17:ℕ)≠0 by omega,show ¬(17:ℕ)<17 by omega,
  k7,Int.cast_add,Int.cast_sub]
 have:=k.2;split_ifs<;>(push_cast;ring1)
section
open Finset
private lemma k9 (u : Fin 18 -> ℤ) :
 (∑ j : Fin 18, k7 u ⟨j.1, by omega⟩) = 0 := by
 have l:∀ j:Fin 18,k7 u ⟨j.1,by omega⟩=(if j.1<15 then 1 else -5)*(u 0/6) +
  (if h:1≤j.1∧j.1<17 then u ⟨j.1,by omega⟩ else 0) -
  (if h:2≤j.1∧j.1<18 then u ⟨j.1-1,by omega⟩ else 0):=fun j=>by
  simp only[k7,show ¬j.1=18 by omega,show ¬j.1=19 by omega,if_false,add_zero]
  split_ifs<;>first | ring1 | omega
 simp_rw[l,sum_sub_distrib,sum_add_distrib,<-sum_mul]
 have o:(∑ j:Fin 18,if j.1<15 then (1:ℤ) else -5)=0:=by
  rw[Fin.sum_univ_eq_sum_range (fun m=>if m<15 then (1:ℤ) else -5) 18]
  rw[show (18:ℕ)=15+3 from rfl,sum_range_add,ag rfl fun m c=>if_pos (mem_range.mp c),
   ag rfl fun m _=>if_neg (show ¬15+m<15 by omega)]
  simp only[sum_const,card_range];rfl
 rw[o,zero_mul,zero_add,sub_eq_zero,Fin.sum_univ_eq_sum_range (fun m=>if h:1≤ m∧m<17 then u ⟨m,
  by omega⟩ else 0) 18,
  Fin.sum_univ_eq_sum_range (fun m=>if h:2≤ m∧m<18 then u ⟨m-1,by omega⟩ else 0) 18,
  sum_range_succ,dif_neg (by omega),add_zero,eq_comm,sum_range_succ',
  dif_neg (by omega),add_zero]
 refine ag rfl fun m _ => ?_
 by_cases c:1≤ m∧m<17
 · rw[dif_pos (by omega),dif_pos c];rfl
 · rw[dif_neg (by omega),dif_neg c]
private lemma kA {u : Fin 18 -> ℤ}
 (c : dotProduct u (gramA17A1.mulVec u) ≤ 2) : u 0 % 6=0 := by
 set r:ℤ:=u 0 % 6 with hr_def;have M:0≤r:=Int.emod_nonneg _ (by omega)
 have N:r<6:=Int.emod_lt_of_pos _ (by omega)
 by_contra hr_ne
 let y:=aY.transpose.mulVec (fun i=>(u i:ℝ))
 have P:∑ k:Fin 20,y k^2≤2:=by
  have J:(((u⬝ᵥ(gramA17A1.mulVec u)):ℤ):ℝ)≤2:=by exact_mod_cast c
  rw[k6] at J;simpa only[y,sq] using J
 let z:Fin 18->ℤ:=fun j=>if j.1<15 then k7 u ⟨j.1,by omega⟩ else k7 u ⟨j.1,by omega⟩-r
 have Q:∀ j:Fin 18,y ⟨j.1,by omega⟩=(z j:ℝ)+(r:ℝ)/6:=fun j=>by
  simp only[y,k8,<-hr_def,z]
  by_cases h:j.1<15
  · rw[ai h,ai h]
  · rw[ad h,ai j.2,ad h,Int.cast_sub];ring1
 have A:∑ j:Fin 18,(z j:ℝ) = -3*(r:ℝ):=by
  have ha:(∑ j:Fin 18,(k7 u ⟨j.1,by omega⟩:ℝ))=0:=by exact_mod_cast k9 u
  have hs:∑ j:Fin 18,(z j:ℝ)=(∑ j:Fin 18,(k7 u ⟨j.1,by omega⟩:ℝ)) -
   (∑ j:Fin 18,if j.1<15 then (0:ℝ) else 1)*(r:ℝ):=by
   rw[sum_mul,<-sum_sub_distrib]
   exact ag rfl fun j _=>by simp only[z];split_ifs<;>[ring1; (rw[Int.cast_sub];ring1)]
  have hc:(∑ j:Fin 18,if j.1<15 then (0:ℝ) else 1)=3:=by
   rw[Fin.sum_univ_eq_sum_range (fun m=>if m<15 then (0:ℝ) else 1) 18]
   rw[show (18:ℕ)=15+3 from rfl,sum_range_add,ag rfl fun m hm=>if_pos (mem_range.mp hm),
    ag rfl fun m _=>if_neg (show ¬15+m<15 by omega)]
   simp only[sum_const,card_range,nsmul_eq_mul];norm_num1
  rw[hs,ha,hc];ring1
 have l:(r:ℝ)*(6-(r:ℝ))/2≤∑ j:Fin 18,y ⟨j.1,by omega⟩^2:=by
  have hs:=sum_le_sum fun j (_:j∈univ) =>
   (show (r:ℝ)^2/36-(1-(r:ℝ)/3)*(z j:ℝ)≤((z j:ℝ)+(r:ℝ)/6)^2 by
    linarith only[k5 (z j)])
  simp only[sum_sub_distrib,sum_const,card_univ,c9,nsmul_eq_mul,<-mul_sum,A,<-Q] at hs;linarith
 have ab:∑ k:Fin 20,y k^2=(∑ j:Fin 18,y ⟨j.1,by omega⟩^2) +
  y 18^2+y 19^2:=by rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc];rfl
 have v:∀ m:ℤ,(1/4:ℝ)≤((m:ℝ)+1/2)^2:=fun m=>by linarith only[k5 m]
 have o:y 18=(k7 u 18:ℝ)+(r:ℝ)/2:=by simpa[y,<-hr_def] using k8 u 18
 have q:y 19=(k7 u 19:ℝ)-(r:ℝ)/2:=by simpa[y,<-hr_def] using k8 u 19
 have H:r=1∨(r=2∨r=3∨r=4)∨r=5:=by omega
 rcases H with hr | hr | hr
 · have:(1/4:ℝ)≤y 18^2:=(v (k7 u 18)).trans_eq (by rw[o,hr];simp)
   have:(1/4:ℝ)≤y 19^2:=(v (k7 u 19-1)).trans_eq (by rw[q,hr];push_cast;ring1)
   rw[hr] at l;norm_num1 at l;linarith
 · rcases hr with hr | hr | hr <;>
     (rw[hr] at l;norm_num1 at l;linarith[sq_nonneg (y 18),sq_nonneg (y 19)])
 · have:(1/4:ℝ)≤y 18^2:=(v (k7 u 18+2)).trans_eq (by rw[o,hr];push_cast;ring1)
   have:(1/4:ℝ)≤y 19^2:=(v (k7 u 19-3)).trans_eq (by rw[q,hr];push_cast;ring1)
   rw[hr] at l;norm_num1 at l;linarith
end
private def kB (y : Fin 20 -> ℤ) : Fin 18->ℤ:=fun i=>if i.1=0 then 6*y 0
 else if i.1 < 17 then ∑ m∈Finset.range i.1,(y ⟨(m+1) % 20,
  Nat.mod_lt _ (by omega)⟩-if m+1 < 15 then y 0 else -5*y 0)
 else y 18-3*y 0
open Finset in
private lemma kC {y : Fin 20 -> ℤ} (h18 : (∑ j : Fin 18, y ⟨j.1, by omega⟩) = 0)
 (c : y 18 + y 19 = 0) : (kB y) 0 % 6=0∧k7 (kB y)=y := by
 refine⟨by simp[kB],funext fun k => ?_⟩;have r:6*y 0/6=y 0:=Int.mul_ediv_cancel_left _ (by omega)
 simp only[k7,kB,bw,if_true,r,show (17:Fin 18).1=17 from rfl,
  show (17:ℕ)≠0 by omega,show ¬(17:ℕ)<17 by omega,if_false]
 have v:=k.2
 by_cases h0:k.1=0
 · rw[show k=0 from Fin.ext h0];simp
 · by_cases h1:k.1=1
   · rw[show k=1 from Fin.ext h1];simp
   · by_cases h17:k.1<17
     · rw[dif_pos (by omega:1≤k.1∧k.1<17),dif_pos (by omega:2≤k.1∧k.1<18),
        ad (by omega:¬k.1=18),ad (by omega:¬k.1=19),ad h0,ai h17,
        ad (by omega:k.1-1≠0),ai (by omega:k.1-1<17)]
       have l:(∑ m∈range k.1,(y ⟨(m+1) % 20,
        Nat.mod_lt _ (by omega)⟩-if m+1<15 then y 0 else -5*y 0)) =
        (∑ m∈range (k.1-1),(y ⟨(m+1) % 20,Nat.mod_lt _ (by omega)⟩ -
         if m+1<15 then y 0 else -5*y 0)) +
        (y k-if k.1<15 then y 0 else -5*y 0):=by
        conv_lhs=>rw[show k.1=k.1-1+1 by omega,sum_range_succ]
        congr 2
        · exact Y y (Fin.ext (by change (k.1-1+1) % 20=k.1;omega))
        · by_cases h:k.1<15
          · rw[ai (by omega),ai h]
          · rw[ad (by omega),ad h]
       rw[l];split_ifs<;>first | ring1 | omega
     · by_cases e17:k.1=17
       · rw[show k=17 from Fin.ext e17]
         have q:y 0+(∑ m∈range 16,y ⟨(m+1) % 20,Nat.mod_lt _ (by omega)⟩)+y 17=0:=by
          rw[<-h18,Fin.sum_univ_castSucc,Fin.sum_univ_succ];rfl
         have o:(∑ m∈range 16,if m+1<15 then y 0 else -5*y 0)=4*y 0:=by
          rw[show (4:ℤ)=∑ m∈range 16,if m+1<15 then 1 else -5 by
           rw[show (16:ℕ)=14+2 from rfl,sum_range_add,
            ag rfl fun m A=>if_pos (by have:=mem_range.mp A;omega),
            ag rfl fun m _=>if_neg (show ¬14+m+1<15 by omega)]
           simp only[sum_const,card_range];rfl,sum_mul]
          exact ag rfl fun _ _=>by split_ifs<;>ring1
         simp only[show (17:Fin 20).1=17 from rfl,
          dif_neg (by omega:¬(1≤17∧17<17)),dif_pos (by omega:2≤17∧17<18),
          sum_sub_distrib,o];norm_num;linarith
       · by_cases e18:k.1=18
         · rw[show k=18 from Fin.ext e18];simp
         · rw[show k=19 from Fin.ext (by omega)];simp;omega
private lemma kD {u v : Fin 18 -> ℤ} (c : u 0 % 6 = 0) (h : v 0 % 6 = 0) :
 dotProduct u (gramA17A1.mulVec v) = ∑ k : Fin 20,k7 u k*k7 v k := by
 have l:∀ w:Fin 18->ℤ,w 0 % 6=0->∀ k,
  aY.transpose.mulVec (fun i=>(w i:ℝ)) k=(k7 w k:ℝ):=fun w q k=>by
  rw[k8,q];simp only[Int.cast_zero,mul_zero,zero_div,add_zero,sub_zero,ite_self]
 have o:=k6 u v;simp_rw[l u c,l v h] at o;exact_mod_cast o
private abbrev kE := {ab : Fin 18 × Fin 18 // ab.1 ≠ ab.2} ⊕ Bool
private def kF (p q : Fin 20) (k : Fin 20) : ℤ :=
 (if k=p then 1 else 0)-(if k=q then 1 else 0)
private def kG : kE->Fin 20->ℤ
 | Sum.inl ab=>kF ⟨ab.1.1.1,by omega⟩ ⟨ab.1.2.1,by omega⟩
 | Sum.inr false=>kF 18 19
 | Sum.inr true=>kF 19 18
private lemma kH (p q r s : Fin 20) : ∑ k,kF p q k*kF r s k =
 (if p=r then 1 else 0)-(if p=s then 1 else 0) -
 (if q=r then 1 else 0)+(if q=s then 1 else 0) := by
 have c:∀ x y:Fin 20,(∑ k,(if k=x then (1:ℤ) else 0)*if k=y then 1 else 0) =
  if x=y then 1 else 0:=fun x y=>by simp[mul_ite,eq_comm]
 simp only[kF,mul_sub,sub_mul,Finset.sum_sub_distrib,c];ring1
open Finset in
private lemma io :
 genus2RepCount gramA17A1 0 0 0 = 1 ∧
 genus2RepCount gramA17A1 1 0 0 = 0 ∧
 genus2RepCount gramA17A1 2 0 0 = 308 ∧
 genus2RepCount gramA17A1 1 0 1 = 0 ∧
 genus2RepCount gramA17A1 2 1 2 = 9792 := by
 have a8:=gp.1
 have hz:∀ u:Fin 18->ℤ,(u⬝ᵥ(gramA17A1.mulVec u))=0↔u=0:=fun u =>
  ⟨fun h0=>Classical.not_not.mp fun a0=>(lt_irrefl (0:ℝ)) (by
   have hp:=a8.2.1.dotProduct_mulVec_pos (x:=fun i=>(u i:ℝ)) (mt k0 a0)
   rw[show dotProduct (star fun i=>(u i:ℝ))
    ((gramA17A1.map (Int.cast:ℤ->ℝ)).mulVec fun i=>(u i:ℝ)) =
    (((u⬝ᵥ(gramA17A1.mulVec u)):ℤ):ℝ) by simp[dotProduct,Matrix.mulVec],
    h0,Int.cast_zero] at hp;exact hp),fun h=>by simp only[h,zero_dotProduct]⟩
 have a4:∀ u:Fin 18->ℤ,k7 u 18+k7 u 19=0:=fun u=>by
  simp only[k7,show (18:Fin 20).1=18 from rfl,show (19:Fin 20).1=19 from rfl];norm_num;ring1
 have a5:∀ u:Fin 18->ℤ,∑ k,k7 u k=0:=fun u=>by
  rw[Fin.sum_univ_castSucc,Fin.sum_univ_castSucc]
  change (∑ j:Fin 18,k7 u ⟨j.1,by omega⟩)+k7 u 18+k7 u 19=0;linarith only[k9 u,a4 u]
 have z0:∀ u:Fin 18->ℤ,(u⬝ᵥ(gramA17A1.mulVec u))≠1:=fun u h1=>by
  have hm:=kA (u:=u) (by omega);rw[kD hm hm] at h1
  have a6:Even (∑ k,(k7 u k*k7 u k-k7 u k)):=even_sum _ fun k _ =>
   by simpa only[mul_sub,mul_one] using Int.even_mul_pred_self (k7 u k)
  rw[sum_sub_distrib,h1,a5 u,sub_zero] at a6;rcases a6 with⟨m,_⟩;omega
 have H:∀ x:kE,(∑ j:Fin 18,kG x ⟨j.1,by omega⟩)=0∧kG x 18+kG x 19=0:=by
  rintro (⟨⟨a,b⟩,_⟩ | (_ | _))
  · refine⟨?_,by simp[kG,kF,bS,show 18≠a.1 by omega,
     show 18≠b.1 by omega,show 19≠a.1 by omega,show 19≠b.1 by omega]⟩
    simp only[kG,kF,bS,sum_sub_distrib]
    simp[show ∀ x:Fin 18,(∑ j:Fin 18,if j.1=x.1 then (1:ℤ) else 0)=1 from
     fun x=>by simp[<-bS]]
  all_goals exact⟨sum_eq_zero fun j _=>by
   dsimp only[kG,kF]
   simp only[bS];split_ifs<;>omega,by simp only[kG,kF,Fin.reduceEq,↓reduceIte];norm_num1⟩
 have a9:Function.Injective kG:=by
  have z1:∀ {p q r s:Fin 20},p≠q->kF p q=kF r s->p=r∧q=s:=fun {p q _ _} a0 h=>by
    have h1:=congrFun h p;have h2:=congrFun h q;simp only[kF,if_true,ad a0,ad a0.symm] at h1 h2
    exact⟨Classical.not_not.mp fun e=>by rw[ad e] at h1;split_ifs at h1<;>omega,
     Classical.not_not.mp fun e=>by rw[ad e] at h2;split_ifs at h2<;>omega⟩
  have hn:∀ {a b:Fin 18},a≠b->(⟨a.1,by omega⟩:Fin 20) ≠ ⟨b.1,by omega⟩ :=
   fun h e=>h (Fin.ext (Fin.mk.inj e))
  rintro (⟨⟨a,b⟩,A⟩ | (_ | _)) (⟨⟨c,d⟩,_⟩ | (_ | _)) h
  · rcases z1 (hn A) h with⟨e1,e2⟩
    exact Y Sum.inl (Subtype.ext (Prod.ext (Fin.ext (Fin.mk.inj e1))
     (Fin.ext (Fin.mk.inj e2))))
  all_goals first | rfl |
   (have:=Y Fin.val (z1 (by first | exact hn A | rintro ⟨⟩) h).1;dsimp at this;omega)
 have bd:∀ x:kE,∑ k,kG x k*kG x k=2:=by
  rintro (⟨⟨a,b⟩,A⟩ | (_ | _))
  · simp[kG,kH,<-bS,A,A.symm]
  all_goals (simp only[kG,kH,Fin.reduceEq,↓reduceIte];norm_num1)
 let fR:kE -> {u:Fin 18->ℤ // (u⬝ᵥ(gramA17A1.mulVec u))=2}:=fun x=>⟨kB (kG x),by
   rcases kC (H x).1 (H x).2 with⟨hm,hC⟩;rw[kD hm hm,hC,bd]⟩
 have M:∀ x,k7 (fR x).1=kG x:=fun x=>(kC (H x).1 (H x).2).2
 have b0:∀ {u v:Fin 18->ℤ},u 0 % 6=0->v 0 % 6=0->k7 u=k7 v->u=v :=
  fun {u v} hu hv h=>sub_eq_zero.mp ((hz (u-v)).mp (by
   have h0:∀ w:Fin 18->ℤ,w 0 % 6=0 ->aY.transpose.mulVec (fun i=>(w i:ℝ))=fun k=>(k7 w k:ℝ) :=
    fun w hw=>funext fun k=>by
     rw[k8,hw];simp only[Int.cast_zero,mul_zero,zero_div,add_zero,sub_zero,ite_self]
   have z2:aY.transpose.mulVec (fun i=>((u-v) i:ℝ))=0:=by
    rw[show (fun i=>((u-v) i:ℝ))=(fun i=>(u i:ℝ))-fun i=>(v i:ℝ) from
     funext fun _=>by simp only[Pi.sub_apply,Int.cast_sub],
     Matrix.mulVec_sub,h0 u hu,h0 v hv,h,sub_self]
   have hR:=k6 (u-v) (u-v)
   simp only[z2,Pi.zero_apply,zero_mul,sum_const_zero] at hR;exact_mod_cast hR))
 have b1:Function.Bijective fR :=
  ⟨fun x y h=>a9 ((M x).symm.trans ((Y k7 (Y Subtype.val h)).trans
   (M y))),
   fun⟨u,hu⟩=>by
    have hm:=kA hu.le;set y:=k7 u;have hsq:∑ k,y k*y k=2:=(kD hm hm).symm.trans hu
    have a1:∀ k,y k = -1∨y k=0∨y k=1:=fun k=>by
     have hk:y k*y k≤2:=hsq▸single_le_sum (fun j _=>mul_self_nonneg (y j))
      (mem_univ k)
     rcases lt_or_ge (y k) (-1) with h | h
     · have:=mul_self_le_mul_self (by omega) (by omega:(2:ℤ)≤-y k);rw[neg_mul_neg] at this;omega
     · rcases le_or_gt (y k) 1 with h' | h' <;>
       [omega;(have:=mul_self_le_mul_self (by omega) (by omega:(2:ℤ)≤y k);omega)]
    let P:=univ.filter fun k:Fin 20=>y k=1
    let N:=univ.filter fun k:Fin 20=>y k = -1
    have b6:(P.card:ℤ)+N.card=2:=by
     rw[<-hsq,show (∑ k,y k*y k)=∑ k,((if k∈P then (1:ℤ) else 0) +
      if k∈N then 1 else 0) from ag rfl fun k _=>by
       rcases a1 k with h | h | h <;>
        (simp only[P,N,mem_filter,mem_univ,true_and,h,↓reduceIte];norm_num),sum_add_distrib]
     simp only[sum_boole,filter_mem_eq_inter,univ_inter]
    have b7:(P.card:ℤ)-N.card=0:=by
     rw[<-a5 u,show (∑ k,y k)=∑ k,((if k∈P then (1:ℤ) else 0) -
      if k∈N then 1 else 0) from ag rfl fun k _=>by
       rcases a1 k with h | h | h <;>
        (simp only[P,N,mem_filter,mem_univ,true_and,h,↓reduceIte];norm_num),sum_sub_distrib]
     simp only[sum_boole,filter_mem_eq_inter,univ_inter]
    obtain⟨p,hp⟩:=card_eq_one.mp (show P.card=1 by omega)
    obtain⟨q,hq⟩:=card_eq_one.mp (show N.card=1 by omega)
    have a2:y p=1:=(mem_filter.mp (show p∈P by rw[hp];exact mem_singleton_self p)).2
    have a3:y q = -1:=(mem_filter.mp (show q∈N by rw[hq];exact mem_singleton_self q)).2
    have l:p≠q:=fun e=>by rw[e,a3] at a2;omega
    have a7:y=kF p q:=funext fun k=>by
     rcases a1 k with h | h | h
     · have hk:k∈N:=mem_filter.mpr ⟨mem_univ _,h⟩
       rw[show k=q from mem_singleton.mp (hq▸hk)];simp[kF,l.symm,a3]
     · simp[kF,h,show k≠p from fun e=>by rw[e,a2] at h;omega,
        show k≠q from fun e=>by rw[e,a3] at h;omega]
     · have hk:k∈P:=mem_filter.mpr ⟨mem_univ _,h⟩
       rw[show k=p from mem_singleton.mp (hp▸hk)];simp[kF,l,a2]
    have am:=a4 u;change y 18+y 19=0 at am;rw[a7] at am
    have hx:∃ x:kE,kG x=kF p q:=by
     have:=p.2;have:=q.2
     by_cases hp8:p.1<18
     · have hq8:q.1<18:=Classical.not_not.mp fun hq8=>by
        rcases (show q=18∨q=19 by
         rcases (by omega:q.1=18∨q.1=19) with h | h <;>
          [exact Or.inl (Fin.ext h);exact Or.inr (Fin.ext h)]) with rfl | rfl <;>
         simp[kF,bS,show 18≠p.1 by omega,show 19≠p.1 by omega] at am
       exact⟨Sum.inl ⟨(⟨p.1,hp8⟩,⟨q.1,hq8⟩),fun e=>l (Fin.ext (
        show p.1=q.1 from Fin.mk.inj e))⟩,rfl⟩
     · have hq8:¬q.1<18:=fun hq8=>by
        rcases (show p=18∨p=19 by
         rcases (by omega:p.1=18∨p.1=19) with h | h <;>
          [exact Or.inl (Fin.ext h);exact Or.inr (Fin.ext h)]) with rfl | rfl <;>
         simp[kF,bS,show 18≠q.1 by omega,show 19≠q.1 by omega] at am
       rcases (by omega:(p.1=18∧q.1=19)∨(p.1=19∧q.1=18)) with
        ⟨a,b⟩ | ⟨a,b⟩
       · exact⟨Sum.inr false,by rw[show p=18 from Fin.ext a,show q=19 from Fin.ext b];rfl⟩
       · exact⟨Sum.inr true,by rw[show p=19 from Fin.ext a,show q=18 from Fin.ext b];rfl⟩
    obtain⟨x,hx⟩:=hx
    exact⟨x,Subtype.ext (b0 (kC (H x).1 (H x).2).1 hm
     ((M x).trans (hx.trans a7.symm)))⟩⟩
 let o:=Equiv.ofBijective fR b1
 have z3:Fintype.card {ab:Fin 18 × Fin 18 // ab.1≠ab.2} = 306:=by
  rw[show Fintype.card {ab:Fin 18 × Fin 18 // ab.1≠ab.2} =
   (offDiag (univ:Finset (Fin 18))).card from Fintype.card_of_subtype _
    fun _=>by simp[mem_offDiag],offDiag_card];simp
 have z4:genus2RepCount gramA17A1 2 0 0=308:=by
  have hc:Nat.card kE=308:=by rw[Nat.card_eq_fintype_card,Fintype.card_sum,z3,Fintype.card_bool]
  rw[genus2RepCount,<-hc];symm;exact Nat.card_congr (o.trans
   ⟨fun u=>⟨(u.1,0),u.2,by simp[dotProduct],by simp[dotProduct]⟩,fun p=>⟨p.1.1,p.2.1⟩,fun _=>rfl,
    fun⟨⟨_,v⟩,_,_,hv⟩=>Subtype.ext (Prod.ext rfl ((hz v).mp hv).symm)⟩)
 have J:∀ x y:kE,dotProduct (o x).1 (gramA17A1.mulVec (o y).1)=∑ k,kG x k*kG y k :=
  fun x y=>(kD (kA (o x).2.le) (kA (o y).2.le)).trans
   (by change ∑ k,k7 (fR x).1 k*k7 (fR y).1 k=_;rw[M,M])
 refine⟨Nat.card_eq_one_iff_exists.mpr ⟨⟨(0,0),by simp[dotProduct]⟩,fun⟨⟨u,v⟩,hu,_,
  hv⟩=>Subtype.ext (Prod.ext ((hz u).mp hu) ((hz v).mp hv))⟩,
  @Nat.card_of_isEmpty _ ⟨fun⟨⟨u,_⟩,hu,_⟩=>z0 u hu⟩,z4,
  @Nat.card_of_isEmpty _ ⟨fun⟨⟨u,_⟩,hu,_⟩=>z0 u hu⟩,?_⟩
 let Q:={xy:kE × kE // ∑ k,kG xy.1 k*kG xy.2 k=1}
 have b2:genus2RepCount gramA17A1 2 1 2=Nat.card Q:=Nat.card_congr
  ⟨fun p=>⟨(o.symm ⟨p.1.1,p.2.1⟩,o.symm ⟨p.1.2,p.2.2.2⟩),by
   have h:=J (o.symm ⟨p.1.1,p.2.1⟩) (o.symm ⟨p.1.2,p.2.2.2⟩)
   rw[o.apply_symm_apply,o.apply_symm_apply] at h;exact h.symm.trans p.2.2.1⟩,
   fun q=>⟨((o q.1.1).1,(o q.1.2).1),(o q.1.1).2,(J q.1.1 q.1.2).trans q.2,(o q.1.2).2⟩,
   fun p=>Subtype.ext (Prod.ext (Y Subtype.val (o.apply_symm_apply ⟨p.1.1,p.2.1⟩))
    (Y Subtype.val (o.apply_symm_apply ⟨p.1.2,p.2.2.2⟩))),
   fun q=>Subtype.ext (Prod.ext (o.symm_apply_apply q.1.1) (o.symm_apply_apply q.1.2))⟩
 let T := Σ ab : {ab:Fin 18 × Fin 18 // ab.1≠ab.2},Bool × {r:Fin 18 // r≠ab.1.1∧r≠ab.1.2}
 have b3:T ≃ Q:=Equiv.ofBijective
  (fun⟨ab,b,r⟩=>⟨(Sum.inl ab,Sum.inl (if b then ⟨(r.1,ab.1.2),r.2.2⟩
   else ⟨(ab.1.1,r.1),r.2.1.symm⟩)),by
   have h1:=ab.2;have h2:=r.2.1;have h3:=r.2.2
   cases b<;>simp only[kG,kH,↓reduceIte,Bool.false_eq_true,Fin.mk.injEq,<-bS,
     h1,h1.symm,h2.symm,h3.symm,Int.reduceAdd,sub_zero,add_zero]⟩)
  ⟨fun⟨ab,b,r⟩ ⟨cd,c,s⟩ h=>by
   have h1:=Prod.mk.inj (Y Subtype.val h);have A:ab=cd:=Sum.inl.inj h1.1;subst A
   have h2:=Y Subtype.val (Sum.inl.inj h1.2)
   rcases b with _ | _<;>rcases c with _ | _
   · exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext (Prod.mk.inj h2).2)))
   · exact absurd (Prod.mk.inj h2).2 r.2.2
   · exact absurd (Prod.mk.inj h2).2.symm s.2.2
   · exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Subtype.ext (Prod.mk.inj h2).1))),
   fun⟨⟨x,y⟩,h⟩=>by
    rcases x with⟨⟨p,q⟩,l⟩ | (_ | _)<;>rcases y with⟨⟨r,s⟩,hrs⟩ | (_ | _) <;>
     simp only[kG,kH,bS] at h
    · simp only[<-bS] at h
      by_cases J:p=r
      · subst J;have hsq:s≠q:=fun e=>by subst e;simp[l,l.symm] at h
        exact⟨⟨⟨(p,q),l⟩,(false,⟨s,hrs.symm,hsq⟩)⟩,rfl⟩
      · have b4:q=s:=Classical.not_not.mp fun e=>by
         rw[ad J,ad e] at h;split_ifs at h<;>omega
        subst b4;exact⟨⟨⟨(p,q),l⟩,(true,⟨r,Ne.symm J,hrs⟩)⟩,rfl⟩
    all_goals (exfalso;split_ifs at h<;>omega)⟩
 rw[b2,Nat.card_eq_fintype_card,<-Fintype.card_congr b3,Fintype.card_sigma]
 have b5:∀ ab : {ab:Fin 18 × Fin 18 // ab.1≠ab.2},
  Fintype.card (Bool × {r:Fin 18 // r≠ab.1.1∧r≠ab.1.2})=32:=fun⟨⟨p,q⟩,l⟩=>by
  rw[Fintype.card_prod,Fintype.card_bool,
   Fintype.card_of_subtype ((univ.erase p).erase q) fun r=>by simp[mem_erase,and_comm],
   card_erase_of_mem (mem_erase.mpr ⟨l.symm,mem_univ _⟩),
   card_erase_of_mem (mem_univ _)];simp
 simp[b5,z3]
private abbrev ao := ℂ × ℂ × ℂ
private def af (Z : ao) : Prop:=0 < Z.1.im∧0 < Z.2.2.im∧Z.2.1.im^2 < Z.1.im*Z.2.2.im
private def bO (c : ℝ) (Z : ao) : Prop :=
 c < Z.1.im∧c < Z.2.2.im∧Z.2.1.im^2 < (Z.1.im-c)*(Z.2.2.im-c)
private lemma fm {c : ℝ} (hc : 0 ≤ c) {Z : ao} (h : bO c Z) : af Z :=
 ⟨hc.trans_lt h.1,hc.trans_lt h.2.1,h.2.2.trans_le (mul_le_mul (sub_le_self _ hc)
   (sub_le_self _ hc) (sub_pos.2 h.2.1).le (hc.trans_lt h.1).le)⟩
private lemma kI {c : ℝ} {Z : ao} (h : bO c Z) (a b : ℝ) :
 c * (a ^ 2 + b ^ 2) ≤ Z.1.im * a ^ 2 + 2 * Z.2.1.im * a * b + Z.2.2.im * b ^ 2 := by
 have l:0≤(Z.1.im-c)*((Z.1.im-c)*a^2+2*Z.2.1.im*a*b+(Z.2.2.im-c)*b^2):=by
  nlinarith only[sq_nonneg ((Z.1.im-c)*a+Z.2.1.im*b),sub_pos.mpr h.2.2,sq_nonneg b]
 linarith only[nonneg_of_mul_nonneg_right l (sub_pos.mpr h.1)]
private lemma fo {Z : ao} (h : af Z) :
 ∃ yD : ℝ,0 < yD ∧ bO yD Z∧∀ a b:ℝ,yD * (a^2+b^2) ≤
   Z.1.im*a^2+2*Z.2.1.im*a*b+Z.2.2.im*b^2 := by
 rcases h with⟨r,o,c⟩
 let yD := (Z.1.im*Z.2.2.im-Z.2.1.im^2)/(2*(Z.1.im+Z.2.2.im))
 have q:0 < Z.1.im+Z.2.2.im:=add_pos r o
 have hδ : 0 < yD := div_pos (sub_pos.mpr c) (mul_pos two_pos q)
 have oδ : yD * (Z.1.im+Z.2.2.im)=(Z.1.im*Z.2.2.im-Z.2.1.im^2)/2:=by
  dsimp only[yD];rw[<-div_div,div_mul_cancel₀ _ q.ne']
 have l:bO yD Z :=
  ⟨lt_of_mul_lt_mul_right (by linarith only[oδ,c,sq_nonneg Z.2.1.im,sq_nonneg Z.1.im]) q.le,
   lt_of_mul_lt_mul_right (by linarith only[oδ,c,sq_nonneg Z.2.1.im,sq_nonneg Z.2.2.im]) q.le,
   by linarith only[oδ,c,sq_nonneg yD]⟩
 exact⟨yD,hδ,l,kI l⟩
open Complex in
private lemma kJ (c : ℝ) : IsOpen {Z:ℂ × ℂ × ℂ | bO c Z} := by
 have l:Continuous fun Z:ℂ × ℂ × ℂ=>Z.1.im:=continuous_im.comp continuous_fst
 have h:Continuous fun Z:ℂ × ℂ × ℂ=>Z.2.1.im :=
  continuous_im.comp (continuous_fst.comp continuous_snd)
 have o:Continuous fun Z:ℂ × ℂ × ℂ=>Z.2.2.im :=
  continuous_im.comp (continuous_snd.comp continuous_snd)
 exact (isOpen_lt av l).inter ((isOpen_lt av o).inter
  (isOpen_lt (h.pow 2) ((l.sub av).mul (o.sub av))))
private lemma fL : IsOpen {Z:ℂ × ℂ × ℂ | af Z} := by
 simpa[bO,af] using kJ 0
open Complex in
private lemma kK {Z : ao} (h : af Z) :
 af (-1 / Z.1, Z.2.1 / Z.1, Z.2.2 - Z.2.1 ^ 2 / Z.1) := by
 have c:0<normSq Z.1:=normSq_pos.mpr fun e=>h.1.ne' (by simp[e])
 have o:0<(-1/Z.1).im:=by rw[neg_div,one_div,neg_im,inv_im,neg_div,neg_neg];exact div_pos h.1 c
 have q:(-1/Z.1).im*(Z.2.2-Z.2.1^2/Z.1).im-(Z.2.1/Z.1).im^2 =
  (Z.1.im*Z.2.2.im-Z.2.1.im^2)/normSq Z.1:=by
  have r:Z.1.re^2+Z.1.im^2=normSq Z.1:=by simp only[sq,normSq_apply]
  have l:=c.ne'
  have v:(-1/Z.1).im=Z.1.im/normSq Z.1:=by rw[neg_div,one_div,neg_im,inv_im,neg_div,neg_neg]
  have A:(Z.2.1/Z.1).im=(Z.2.1.im*Z.1.re-Z.2.1.re*Z.1.im)/normSq Z.1:=by rw[div_im];ring1
  have H:(Z.2.2-Z.2.1^2/Z.1).im=(Z.2.2.im*normSq Z.1-((Z.2.1.re^2-Z.2.1.im^2)*(-Z.1.im)+
    2*Z.2.1.re*Z.2.1.im*Z.1.re))/normSq Z.1:=by
    rw[sub_im,div_im,sq,mul_re,mul_im,<-sub_div,sub_div' l];ring1
  rw[v,A,H,div_mul_div_comm,<-sq,div_pow,<-sub_div,div_eq_div_iff (pow_ne_zero 2 l) l]
  linear_combination (-normSq Z.1*Z.2.1.im^2)*r
 have J:0<(-1/Z.1).im*(Z.2.2-Z.2.1^2/Z.1).im-(Z.2.1/Z.1).im^2 :=q▸div_pos (sub_pos.mpr h.2.2) c
 exact⟨o,pos_of_mul_pos_right (by linarith[sq_nonneg (Z.2.1/Z.1).im]) o.le,by linarith⟩
private lemma eA {c : ℝ} (l : 0 < c) (h : ℝ) :
 Summable (fun m : ℤ => aa (-c * (m : ℝ) ^ 2 + h * |(m : ℝ)|)) := by
 have o:Summable (fun k:ℕ=>aa (-c*(k:ℝ)^2+h*(k:ℝ))):=by
  refine Summable.of_norm_bounded_eventually_nat
   (summable_geometric_of_lt_one (bb _).le (Real.exp_lt_one_iff.mpr (by norm_num1)) :
    Summable fun k:ℕ=>aa (-1)^k)
   (Filter.eventually_atTop.mpr ⟨Nat.ceil ((|h| + 1)/c)+1,fun k q => ?_⟩)
  rw[Real.norm_of_nonneg (bb _).le,<-Real.exp_nat_mul];apply bq
  have r:|h| + 1≤(k:ℝ)*c:=(div_le_iff₀ l).mp
   ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans q))
  nlinarith[mul_le_mul_of_nonneg_right (le_abs_self h) (Nat.cast_nonneg k),
   show (1:ℝ)≤k by exact_mod_cast (Nat.succ_pos _).trans_le q]
 exact summable_int_iff_summable_nat_and_neg.mpr
  ⟨o.congr fun k=>by simp[abs_of_nonneg (aT k)],
   o.congr fun k=>by simp[abs_of_nonneg (aT k)]⟩
private lemma eB (n : ℕ) {c : ℝ} (l : 0 < c) (h : ℝ) :
 Summable (fun v : Fin n -> ℤ =>
  aa (-c * (∑ i : Fin n, (v i : ℝ) ^ 2) + h * ∑ i : Fin n, |(v i : ℝ)|)) := by
 induction n with
 | zero=>exact (hasSum_fintype _).summable
 | succ m ih =>
  let e:ℤ × (Fin m->ℤ) ≃ (Fin (m+1)->ℤ) :=
   ⟨fun p=>Fin.cons p.1 p.2,fun v=>(v 0,Fin.tail v),fun⟨_,_⟩=>by simp,Fin.cons_self_tail⟩
  rw[<-e.summable_iff]
  refine (Summable.mul_of_nonneg (eA l h) ih
   (fun _=>(bb _).le) (fun _=>(bb _).le)).congr fun⟨a,u⟩ => ?_
  simp only[Function.comp_apply,e,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
   <-Real.exp_add];congr 1;ring1
open Finset in
private lemma kL : ∀ {n:ℕ} {A:Matrix (Fin n) (Fin n) ℝ},
 A.PosDef->∃ zB:Matrix (Fin n) (Fin n) ℝ,zB.transpose*zB=A
 | 0,_,_=>⟨0,by ext i;exact Fin.elim0 i⟩
 | n+1,A,hA=>by
  have hs:∀ i j,A j i=A i j:=fun i j=>by
   simpa[Matrix.conjTranspose_apply] using Y (fun M=>M i j) hA.1
  have ha:0 < A 0 0:=hA.diag_pos
  let M:Matrix (Fin (n+1)) (Fin n) ℝ :=
   Matrix.of (Fin.cons (fun j=>-A 0 j.succ/A 0 0) fun i j=>if i=j then 1 else 0)
  let S:Matrix (Fin n) (Fin n) ℝ:=M.conjTranspose*A*M
  have hSe:∀ i j,S i j=A i.succ j.succ-A 0 i.succ*A 0 j.succ/A 0 0:=fun i j=>by
   simp only[S,M,Matrix.mul_assoc,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,
    star_trivial,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ,ite_mul,one_mul,zero_mul,mul_ite,
    mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,hs i.succ 0]
   rw[mul_div_cancel₀ _ ha.ne'];simp only[div_eq_mul_inv];ring1
  have hinj:Function.Injective M.mulVec:=fun u v h=>funext fun i=>by
   simpa[M,Matrix.mulVec,dotProduct] using congrFun h i.succ
  obtain⟨C,hC⟩:=kL (hA.conjTranspose_mul_mul_same hinj)
  let r:=Real.sqrt (A 0 0)
  have hr:0 < r:=Real.sqrt_pos.mpr ha
  have hr2:r^2=A 0 0:=Real.sq_sqrt ha.le
  refine⟨Matrix.of (Fin.cons (Fin.cons r fun j=>A 0 j.succ/r) fun i=>Fin.cons 0 (C i)),?_⟩
  ext i j;rw[Matrix.mul_apply,Fin.sum_univ_succ]
  simp only[Matrix.transpose_apply,Matrix.of_apply,Fin.cons_zero,Fin.cons_succ]
  refine Fin.cases ?_ (fun i' => ?_) i<;>refine Fin.cases ?_ (fun j' => ?_) j
  · simp[<-sq,hr2]
  · simp[mul_div_cancel₀ _ hr.ne']
  · simp[div_mul_cancel₀ _ hr.ne',hs 0 i'.succ]
  · have hcij:∑ k,C k i'*C k j'=S i' j' := by
     dsimp only[S];rw[<-hC];simp only[Matrix.mul_apply,Matrix.transpose_apply]
    simp only[Fin.cons_succ,hcij,hSe,div_mul_div_comm,<-sq,hr2];ring1
open Finset Matrix in
private lemma kM {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (h : aR G)
 {y1 y12 y2 yD : ℝ}
 (c : ∀ a b : ℝ, yD * (a ^ 2 + b ^ 2) ≤ y1 * a ^ 2 + 2 * y12 * a * b + y2 * b ^ 2)
 (u v : Fin n -> ℝ) :
 let GR := G.map (Int.cast : ℤ -> ℝ)
 yD * (dotProduct u (GR.mulVec u) + dotProduct v (GR.mulVec v)) ≤
  y1 * dotProduct u (GR.mulVec u) + 2 * y12 * dotProduct u (GR.mulVec v) +
   y2 * dotProduct v (GR.mulVec v) := by
 obtain⟨zB,o⟩:=kL h.2.1
 have l:∀ x y,dotProduct x ((G.map (Int.cast:ℤ->ℝ)).mulVec y) =
  ∑ k,zB.mulVec x k*zB.mulVec y k:=fun x y=>by
  rw[<-o,<-mulVec_mulVec,dotProduct_mulVec,<-mulVec_transpose,transpose_transpose,dotProduct]
 dsimp only;simp only[l,<-sq,mul_sum,<-sum_add_distrib]
 exact sum_le_sum fun k _=>by linarith only[c (zB.mulVec u k) (zB.mulVec v k)]
private lemma kN {R : Type*} [Ring R] {n : ℕ} {A zB : Matrix (Fin n) (Fin n) ℤ}
 (h : A * zB = 1) : A.map (Int.cast:ℤ->R)*zB.map (Int.cast:ℤ->R)=1 := by
 ext i j;simpa[Matrix.mul_apply,Matrix.one_apply,apply_ite (Int.cast:ℤ->R)] using
  Y (fun M=>(M i j:R)) h
open Matrix in
private lemma kO {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (c : aR G) :
 G * G⁻¹ = 1 ∧ G⁻¹ * G = 1 ∧ (G⁻¹).IsSymm ∧ ((G⁻¹).map (Int.cast : ℤ -> ℝ)).PosDef := by
 have l:IsUnit G.det:=c.2.2▸isUnit_one;have h:=mul_nonsing_inv G l
 have o:=Y (· * G⁻¹) (Y transpose h)
 rw[transpose_mul,c.1.eq,transpose_one,Matrix.mul_assoc,h,Matrix.mul_one,Matrix.one_mul] at o
 exact⟨h,nonsing_inv_mul G l,o,(inv_eq_right_inv (kN (R := ℝ) h))▸c.2.1.inv⟩
section
open Complex
private lemma kP {z : ℂ} (c : z ≠ 0) (w : ℂ) : z^w≠0 := by
 rw[cpow_def_of_ne_zero c];exact exp_ne_zero _
private lemma kQ {z : ℂ} (hz : 0 < z.re) : z.arg≠B:=fun h=>by
 have hne:z≠0:=fun e=>by simp only[e,zero_re,lt_self_iff_false] at hz
 have hc:=cos_arg hne;rw[h,Real.cos_pi] at hc
 linarith only[hc,div_pos hz (norm_pos_iff.mpr hne)]
end
private noncomputable def aL {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (v : Fin n -> ℂ) : ℂ :=
 dotProduct v ((G.map (Int.cast:ℤ->ℂ)).mulVec v)
private noncomputable def ax {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
 (u v : Fin n -> ℂ) : ℂ :=
 dotProduct u ((G.map (Int.cast:ℤ->ℂ)).mulVec v)
open MeasureTheory Set in
private lemma kR {n : ℕ} (φ : (Fin n -> ℝ) -> ℂ) (hint : Integrable φ) :
 (∫ y : Fin n -> ℝ, φ y) = ∑' m : Fin n->ℤ,∫ x in {x:Fin n->ℝ | ∀ i,x i∈Ioc 0 1},
  φ (fun i=>x i+(m i:ℝ)) := by
 let c:(Fin n->ℤ)->Set (Fin n->ℝ):=fun m=>Set.univ.pi fun i=>Ioc (m i:ℝ) ((m i:ℝ)+1)
 have l:∀ m,MeasurableSet (c m):=fun _=>MeasurableSet.univ_pi fun _=>measurableSet_Ioc
 have A:Pairwise fun m1 m2=>Disjoint (c m1) (c m2):=fun m1 m2 o =>
  disjoint_left.mpr fun y J M=>o (funext fun i=>by
   have a:=J i trivial;have b:=M i trivial;have N:m1 i< m2 i+1:=by exact_mod_cast a.1.trans_le b.2
   have z2:m2 i< m1 i+1:=by exact_mod_cast b.1.trans_le a.2
   omega)
 have H:(⋃ m,c m)=Set.univ:=Set.ext fun y=>by
  simp only[mem_iUnion,Set.mem_univ,iff_true,c,mem_univ_pi,mem_Ioc]
  exact⟨fun i=>Int.ceil (y i)-1,fun i=>by
   push_cast;rw[sub_add_cancel]
   exact⟨sub_lt_iff_lt_add.mpr (Int.ceil_lt_add_one _),Int.le_ceil _⟩⟩
 rw[<-setIntegral_univ,<-H,integral_iUnion l A hint.integrableOn];refine aC fun m => ?_
 let v:Fin n->ℝ:=fun i=>(m i:ℝ)
 have q:∀ x,x+v∈c m↔x∈c 0:=fun x=>by
  simp only[c,mem_univ_pi,mem_Ioc,Pi.add_apply,v,Pi.zero_apply,Int.cast_zero,zero_add]
  exact forall_congr' fun i=>⟨fun⟨a,b⟩=>⟨by linarith only[a],by linarith only[b]⟩,
   fun⟨a,b⟩=>⟨by linarith only[a],by linarith only[b]⟩⟩
 have r:=integral_add_right_eq_self (μ := volume)
  (fun y=>(c m).indicator φ y) v
 rw[integral_indicator (l m)] at r
 rw[<-r,show {x:Fin n->ℝ | ∀ i,x i∈Ioc 0 1} = c 0 by ext x;simp[c],<-integral_indicator (l 0)]
 congr 1;ext x
 by_cases hx:x∈c 0
 · rw[indicator_of_mem ((q x).mpr hx),indicator_of_mem hx];rfl
 · rw[indicator_of_notMem fun h=>hx ((q x).mp h),indicator_of_notMem hx]
open Complex Finset Matrix MeasureTheory in
private lemma kS {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (l : aR G)
 {a : ℂ} (o : 0 < a.re) (u : Fin n -> ℂ) :
 Integrable (fun y : Fin n -> ℝ => exp (-B * a * aL G (fun i => (y i : ℂ)) +
   2 * B * I * dotProduct (fun i => (y i : ℂ)) u)) ∧
 (∫ y : Fin n -> ℝ, exp (-B * a * aL G (fun i => (y i : ℂ)) +
  2 * B * I * dotProduct (fun i => (y i : ℂ)) u)) =
  ((a ^ (1 / 2 : ℂ)) ^ n)⁻¹ *
   exp (-(B / a) * dotProduct u (((G⁻¹).map (Int.cast : ℤ -> ℂ)).mulVec u)) := by
 obtain⟨zB,hB⟩:=kL l.2.1
 have J:(G.map (Int.cast:ℤ->ℝ)).det=1:=by
  have h1:=RingHom.map_det (Int.castRingHom ℝ) G
  rw[l.2.2,map_one] at h1;simpa[RingHom.mapMatrix_apply] using h1.symm
 have q:zB.det^2=1:=by rw[sq,<-J,<-hB,det_mul,det_transpose]
 have z0 : |zB.det| = 1:=(sq_eq_one_iff.mp ((sq_abs zB.det).trans q)).resolve_right
   (by linarith only[abs_nonneg zB.det])
 have z1:zB.det≠0:=fun h=>by simp only[h,abs_zero,zero_ne_one] at z0
 have r:IsUnit zB.det:=isUnit_iff_ne_zero.mpr z1;have z2:zB*zB⁻¹=1:=mul_nonsing_inv zB r
 have z3:zB⁻¹*zB=1:=nonsing_inv_mul zB r
 let L:(Fin n->ℝ) →ₗ[ℝ] (Fin n->ℝ):=toLin' zB⁻¹
 have A:LinearMap.det L=zB.det⁻¹ := by rw[LinearMap.det_toLin',det_nonsing_inv,Ring.inverse_eq_inv']
 have z4:LinearMap.det L≠0:=A▸inv_ne_zero z1
 have H:MeasurePreserving L volume volume:=⟨L.continuous_of_finiteDimensional.measurable,by
   rw[Measure.map_linearMap_addHaar_eq_smul_addHaar _ z4,A,inv_inv,z0,ENNReal.ofReal_one,one_smul]⟩
 have z5:MeasurableEmbedding L:=by
  let eL:(Fin n->ℝ) ≃L[ℝ] (Fin n->ℝ):=(L.equivOfDetNeZero z4).toContinuousLinearEquiv
  exact eL.toHomeomorph.isClosedEmbedding.measurableEmbedding
 have hb:0<((B:ℂ)*a).re:=by simp[mul_pos aS o]
 let BiC:Matrix (Fin n) (Fin n) ℂ:=zB⁻¹.map (algebraMap ℝ ℂ)
 let c:Fin n->ℂ:=fun k=>2*B*I*BiC.transpose.mulVec u k
 have z6:∀ v:Fin n->ℝ,exp (-B*a*aL G (fun i=>(L v i:ℂ)) +2*B*I*dotProduct (fun i=>(L v i:ℂ)) u) =
  exp (-((B:ℂ)*a)*(∑ k,(v k:ℂ)^2)+∑ k,c k*(v k:ℂ)):=fun v=>by
  have N:dotProduct (zB⁻¹.mulVec v) ((G.map (Int.cast:ℤ->ℝ)).mulVec (zB⁻¹.mulVec v)) =
   ∑ k,v k^2:=by
   have h1:zB.mulVec (zB⁻¹.mulVec v)=v:=by rw[mulVec_mulVec,z2,one_mulVec]
   rw[<-hB,<-mulVec_mulVec,h1,dotProduct_mulVec,<-mulVec_transpose,transpose_transpose,h1,
    dotProduct]
   simp only[sq]
  have hq:aL G (fun i=>(L v i:ℂ))=∑ k,(v k:ℂ)^2:=by
   rw[show aL G (fun i=>(L v i:ℂ)) =
    ((dotProduct (zB⁻¹.mulVec v) ((G.map (Int.cast:ℤ->ℝ)).mulVec (zB⁻¹.mulVec v)):ℝ):ℂ) by
     simp[aL,L,dotProduct,mulVec],N];simp
  have hl:2*B*I*dotProduct (fun i=>(L v i:ℂ)) u=∑ k,c k*(v k:ℂ):=by
   have:(fun i=>(L v i:ℂ))=BiC.mulVec (fun k=>(v k:ℂ)):=by ext i;simp[L,BiC,mulVec,dotProduct]
   rw[this,dotProduct_comm,dotProduct_mulVec,<-mulVec_transpose,dotProduct,mul_sum]
   exact ag rfl fun k _=>by simp only[c];ring1
  rw[hq,hl,neg_mul]
 refine⟨(H.integrable_comp_emb z5).mp
  ((GaussianFourier.integrable_cexp_neg_mul_sum_add hb c).congr
   (Filter.Eventually.of_forall fun v=>(z6 v).symm)),?_⟩
 rw[<-H.integral_comp z5];simp_rw[z6];rw[GaussianFourier.integral_cexp_neg_mul_sum_add hb c,c9]
 have z7:(B:ℂ)≠0:=cD aS.ne';have P:a≠0:=fun h=>by simp only[h,zero_re,lt_self_iff_false] at o
 have Q:BiC*BiC.transpose=(G⁻¹).map (Int.cast:ℤ->ℂ):=by
  have ab:(G.map (Int.cast:ℤ->ℝ))⁻¹=zB⁻¹*zB⁻¹.transpose:=inv_eq_right_inv (by
   rw[<-hB,<-Matrix.mul_assoc,Matrix.mul_assoc zB.transpose,z2,Matrix.mul_one,<-transpose_mul,z3,
    transpose_one])
  have am:(G.map (Int.cast:ℤ->ℝ))⁻¹=(G⁻¹).map (Int.cast:ℤ->ℝ) :=inv_eq_right_inv (kN (kO l).1)
  ext i j
  simpa[BiC,mul_apply] using
   Y (fun x:ℝ=>(x:ℂ)) (Y (fun M=>M i j) (ab.symm.trans am))
 congr 1
 · rw[show (B:ℂ)/((B:ℂ)*a)=a⁻¹ by
    rw[div_mul_eq_div_div,div_self z7,one_div],
    show (n:ℂ)/2=(n:ℂ)*(1/2:ℂ) by ring1,cpow_nat_mul,
    inv_cpow _ _ (kQ o),inv_pow]
 · congr 1
   have hs:dotProduct u (((G⁻¹).map (Int.cast:ℤ->ℂ)).mulVec u) =
    ∑ k,BiC.transpose.mulVec u k^2:=by
    rw[<-Q,<-mulVec_mulVec,dotProduct_mulVec,<-mulVec_transpose,dotProduct];simp only[sq]
   have a0:∑ k,c k^2 = -4*(B:ℂ)^2*∑ k,BiC.transpose.mulVec u k^2:=by
    rw[mul_sum];exact ag rfl fun k _=>by simp only[c,mul_pow,I_sq];ring1
   rw[a0,hs];field_simp
open Complex Finset MeasureTheory UnitAddTorus in
private lemma fp {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (l : aR G)
 {a : ℂ} (c : 0 < a.re) (w : Fin n -> ℂ) :
 (∑' m : Fin n -> ℤ, Complex.exp (-B * a * aL G (fun i => (m i : ℂ)) +
   2 * B * Complex.I * dotProduct (fun i => (m i : ℂ)) w)) =
 ((a ^ (1 / 2 : ℂ)) ^ n)⁻¹ * ∑' m : Fin n->ℤ,Complex.exp (-(B/a) *
    aL G (fun i=>(m i:ℂ)-((G⁻¹).map (Int.cast:ℤ->ℂ)).mulVec w i)) := by
 obtain⟨γ,hγ,b4⟩:=et l.2.1;rcases kO l with⟨r,v,a2,H⟩
 let q:(Fin n->ℝ)->(Fin n->ℤ)->ℂ:=fun x m=>exp (-B*a*aL G (fun i=>(x i:ℂ)+(m i:ℂ)) +
   2*B*I*dotProduct (fun i=>(x i:ℂ)+(m i:ℂ)) w)
 let N:=B*a.re * γ;have P:0<N:=mul_pos (mul_pos aS c) hγ
 let Bw:=2*B*∑ i,‖w i‖
 have Q:∀ R:ℝ,0≤R->∃ bd:(Fin n->ℤ)->ℝ,Summable bd ∧
  ∀ x:Fin n->ℝ,(∀ i,|x i| ≤ R)->∀ m,‖q x m‖ ≤ bd m:=fun R hR=>by
  let C:=aa ((n:ℝ)*(N*R^2+Bw*R))
  refine⟨fun m=>C*aa (-(N/2)*(∑ i,(m i:ℝ)^2)+Bw*∑ i,|(m i:ℝ)|),
   (eB n (half_pos P) Bw).mul_left C,fun x hx m => ?_⟩
  dsimp only[q,C];rw[norm_exp,<-Real.exp_add];apply bq
  have hq:aL G (fun i=>(x i:ℂ)+(m i:ℂ))=((dotProduct (fun i=>x i+(m i:ℝ))
    ((G.map (Int.cast:ℤ->ℝ)).mulVec fun i=>x i+(m i:ℝ)):ℝ):ℂ):=by
   simp[aL,dotProduct,Matrix.mulVec]
  have b6:(-(B:ℂ)*a*aL G (fun i=>(x i:ℂ)+(m i:ℂ))).re ≤ -N*∑ i,(x i+(m i:ℝ))^2:=by
   rw[hq];simp only[mul_re,neg_re,neg_im,ofReal_re,ofReal_im,mul_zero,sub_zero,neg_zero,N]
   linarith only[aE (b4 fun i=>x i+(m i:ℝ)) (ah aS.le c.le)]
  have b7:(2*(B:ℂ)*I*dotProduct (fun i=>(x i:ℂ)+(m i:ℂ)) w).re ≤ Bw*∑ i,|x i+(m i:ℝ)| := by
   refine (re_le_norm _).trans ?_
   rw[norm_mul,norm_mul,norm_I,mul_one,
    show ‖(2:ℂ)*B‖=2*B by simp[abs_of_pos aS]]
   rw[show Bw*∑ i,|x i+(m i:ℝ)| =2*B*((∑ i,‖w i‖)*∑ i,|x i+(m i:ℝ)|) from mul_assoc _ _ _,
    show (fun i=>(x i:ℂ)+(m i:ℂ))=fun i=>((x i+(m i:ℝ):ℝ):ℂ) by ext;simp]
   exact aE (k4 _ w) (mul_pos two_pos aS).le
  have a5:(1/2:ℝ)*(∑ i,(m i:ℝ)^2)-(n:ℝ)*R^2 ≤ ∑ i,(x i+(m i:ℝ))^2:=by
   have:=sum_le_sum fun i (_:i∈univ)=>(show (1/2:ℝ)*(m i:ℝ)^2-R^2≤(x i+(m i:ℝ))^2 by
     linarith only[sq_nonneg (x i+(m i:ℝ)/2),
       sq_le_sq.mpr ((hx i).trans_eq (abs_of_nonneg hR).symm)])
   simpa[sum_sub_distrib,mul_sum] using this
  have a6:∑ i,|x i+(m i:ℝ)| ≤ (n:ℝ)*R+∑ i,|(m i:ℝ)| := by
   have:=sum_le_sum fun i (_:i∈univ) =>
    (abs_add_le (x i) (m i:ℝ)).trans (add_le_add (hx i) le_rfl)
   simpa[sum_add_distrib] using this
  have a7:0≤Bw:=ah (mul_pos two_pos aS).le (sum_nonneg fun _ _=>norm_nonneg _);rw[add_re]
  linarith[aE a5 P.le,aE a6 a7]
 have ab (m:Fin n->ℤ):Continuous fun x=>q x m:=by
  have hu (i:Fin n):Continuous fun x:Fin n->ℝ=>(x i:ℂ)+(m i:ℂ):=
   (bM.comp (continuous_apply i)).add av
  dsimp only[q,aL,dotProduct,Matrix.mulVec]
  exact cV.comp ((av.mul (continuous_finsetSum _ fun i _=>
   (hu i).mul (continuous_finsetSum _ fun j _=>av.mul (hu j)))).add
   (av.mul (continuous_finsetSum _ fun i _=>(hu i).mul av)))
 have a8:Continuous fun x=>∑' m,q x m:=continuous_iff_continuousAt.mpr fun x0=>by
  let R:=1+∑ i,|x0 i|
  obtain⟨bd,hbd,hle⟩:=Q R (add_nonneg zero_le_one (sum_nonneg fun _ _=>abs_nonneg _))
  refine (continuousOn_tsum (fun m=>(ab m).continuousOn)
   hbd fun m x hx=>hle x hx m).continuousAt ?_
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x0 one_pos) fun x hx i => ?_
  have hd:|x i-x0 i| < 1:=by simpa[Real.dist_eq] using (dist_pi_lt_iff one_pos).mp hx i
  have h0:|x0 i| ≤ ∑ j,|x0 j| :=
   single_le_sum (f:=fun j => |x0 j|) (fun _ _=>abs_nonneg _) (mem_univ i)
  linarith[abs_sub_abs_le_abs_sub (x i) (x0 i)]
 let o:(Fin n->ℝ)->UnitAddTorus (Fin n):=fun x i=>(x i:UnitAddCircle)
 have hq:Topology.IsQuotientMap o :=
  (IsOpenQuotientMap.piMap fun _=>QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
 have z0:∀ x y,o x=o y->(∑' m,q x m)=∑' m,q y m:=fun x y b5=>by
  have hk:∀ i,∃ k:ℤ,x i=y i+(k:ℝ):=fun i=>by
   have hi:((x i-y i:ℝ):UnitAddCircle)=0:=by
    rw[QuotientAddGroup.mk_sub,sub_eq_zero];exact congrFun b5 i
   obtain⟨k,hk⟩:=(AddCircle.coe_eq_zero_iff (p:=(1:ℝ))).mp hi
   exact⟨k,by simp only[zsmul_eq_mul,mul_one] at hk;linarith⟩
  choose k hk using hk;rw[show x=fun i=>y i+(k i:ℝ) from funext hk,<-(Equiv.subRight k).tsum_eq]
  exact aC fun m=>by simp[q]
 let J:C(UnitAddTorus (Fin n),ℂ) :=
  ⟨fun u=>∑' m,q (fun i=>(AddCircle.equivIoc (1:ℝ) 0 (u i)).1) m,
   hq.continuous_iff.mpr (a8.congr fun x=>z0 x _ (funext fun i =>
    ((AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply (x i:UnitAddCircle)).symm))⟩
 have am:∀ x,J (o x)=∑' m,q x m:=fun x =>
  z0 _ x (funext fun i=>(AddCircle.equivIoc (1:ℝ) 0).symm_apply_apply _)
 have a0:∀ (yX : Fin n->ℤ) (x:Fin n->ℝ),mFourier (-yX) (o x) =
  exp (-2*B*I*dotProduct (fun i=>(x i:ℂ)) (fun i=>(yX i:ℂ))):=fun yX x=>by
  simp only[mFourier,ContinuousMap.coe_mk,Pi.neg_apply,o,fourier_coe_apply,<-exp_sum,dotProduct,
   mul_sum]
  exact Y exp (ag rfl fun i _=>by push_cast;ring1)
 let GiC:=(G⁻¹).map (Int.cast:ℤ->ℂ);let GC:=G.map (Int.cast:ℤ->ℂ)
 have a1:∀ yX,mFourierCoeff J yX = ((a^(1/2:ℂ))^n)⁻¹ *
  exp (-(B/a)*dotProduct (fun i=>w i-(yX i:ℂ))
   (GiC.mulVec fun i=>w i-(yX i:ℂ))):=fun yX => by
  rw[mFourierCoeff_eq_integral J yX 0];simp only[Pi.zero_apply,zero_add,smul_eq_mul]
  rcases kS l c (fun i=>w i-(yX i:ℂ)) with⟨hint,a3⟩;rw[<-a3,kR _ hint]
  let S0:Set (Fin n->ℝ):={x | ∀ i,x i∈Set.Ioc 0 1}
  have z1:S0=Set.univ.pi fun _=>Set.Ioc (0:ℝ) 1:=by ext x;simp[S0]
  have A:MeasurableSet S0:=z1▸MeasurableSet.univ_pi fun _=>measurableSet_Ioc
  have a9:volume S0=1:=by rw[z1,volume_pi_pi];simp
  obtain⟨bd,hbd,hle⟩:=Q 1 zero_le_one
  rw[setIntegral_congr_fun A fun x _=>by
   change mFourier (-yX) (o x)*J (o x) =
    ∑' m,exp (-2*B*I*dotProduct (fun i=>(x i:ℂ)) fun i=>(yX i:ℂ))*q x m
   rw[a0,am,bZ],
   integral_tsum
    (fun m=>(Continuous.aestronglyMeasurable (f:=fun x:Fin n->ℝ=>
      exp (-2*B*I*dotProduct (fun i=>(x i:ℂ)) fun i=>(yX i:ℂ))*q x m)
     ((cV.comp (av.mul (continuous_finsetSum _ fun i _=>
      (bM.comp (continuous_apply i)).mul av))).mul (ab m)))) (by
    have hf:∀ m,(∫⁻ x in S0,‖exp (-2*B*I*dotProduct (fun i=>(x i:ℂ)) fun i=>(yX i:ℂ)) *
      q x m‖ₑ)≤ENNReal.ofReal (bd m):=fun m=>by
     refine (setLIntegral_mono' A fun x hx => ?_).trans
      (by rw[setLIntegral_const,a9,mul_one])
     have h1:‖exp (-2*B*I*dotProduct (fun i=>(x i:ℂ)) fun i=>(yX i:ℂ))‖=1:=by
      rw[show -2*(B:ℂ)*I*dotProduct (fun i=>(x i:ℂ)) (fun i=>(yX i:ℂ)) =
       ((-2*B*∑ i,x i*(yX i:ℝ):ℝ):ℂ)*I by
        simp only[dotProduct,ofReal_mul,ofReal_neg,ofReal_ofNat,ofReal_sum,ofReal_intCast];ring1]
      exact norm_exp_ofReal_mul_I _
     rw[<-ofReal_norm,norm_mul,h1,one_mul]
     exact ENNReal.ofReal_le_ofReal (hle x (fun i=>abs_le.mpr
      ⟨by linarith only[(hx i).1],(hx i).2⟩) m)
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hf) ?_)
    rw[<-ENNReal.ofReal_tsum_of_nonneg (fun m=>(norm_nonneg _).trans
     (hle 0 (fun _=>by simp) m)) hbd];exact ENNReal.ofReal_lt_top)]
  refine aC fun m=>setIntegral_congr_fun A fun x _ => ?_
  have hi:exp ((-∑ i,m i * yX i:ℤ)*(2*B*I))=1:=exp_int_mul_two_pi_mul_I _
  rw[<-mul_one (exp _*q x m),<-hi];simp only[q,<-exp_add,dotProduct];congr 1;push_cast
  simp only[mul_sub,add_mul,sum_sub_distrib,sum_add_distrib];ring1
 have b0:Summable (mFourierCoeff J):=by
  rw[show mFourierCoeff J=_ from funext a1];apply Summable.mul_left;obtain⟨γi,hγi,a4⟩:=et H
  have b1:0<((B:ℂ)/a).re:=by
   simp only[div_eq_mul_inv,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,inv_re]
   exact mul_pos aS (div_pos c (normSq_pos.mpr fun h=>by simp[h] at c))
  refine c_ ((eB n (mul_pos b1 hγi)
   (2*‖(B:ℂ)/a‖*∑ i,‖GiC.mulVec w i‖)).mul_left
    (aa ‖-((B:ℂ)/a)*(w⬝ᵥ(GiC.mulVec w))‖)) fun yX => ?_
  have b2:dotProduct (fun i=>w i-(yX i:ℂ)) (GiC.mulVec fun i=>w i-(yX i:ℂ)) =
   dotProduct (fun i=>(yX i:ℂ)) (GiC.mulVec fun i=>(yX i:ℂ)) -
   2*dotProduct (fun i=>(yX i:ℂ)) (GiC.mulVec w)+(w⬝ᵥ(GiC.mulVec w)):=by
   have hs:∀ i j,GiC j i=GiC i j:=fun i j=>by
    simpa[GiC,Matrix.transpose_apply] using Y (fun M=>(M i j:ℂ)) a2
   have:(∑ i,∑ j,w i*(GiC i j*(yX j:ℂ)))=∑ i,∑ j,(yX i:ℂ)*(GiC i j*w j):=by
    rw[sum_comm];exact ag rfl fun i _=>ag rfl fun j _=>by rw[hs j i];ring1
   simp only[dotProduct,Matrix.mulVec,sub_mul,mul_sub,sum_sub_distrib,mul_sum,two_mul,
    sum_add_distrib]
   linear_combination -this
  rw[b2,mul_add,mul_sub,exp_add,norm_mul,norm_exp,norm_exp,<-Real.exp_add,<-Real.exp_add];apply bq
  have h1:(-((B:ℂ)/a)*dotProduct (fun i=>(yX i:ℂ)) (GiC.mulVec fun i=>(yX i:ℂ))).re ≤
   -((B:ℂ)/a).re * γi*∑ i,(yX i:ℝ)^2:=by
   rw[show dotProduct (fun i=>(yX i:ℂ)) (GiC.mulVec fun i=>(yX i:ℂ))=((dotProduct (fun i=>(yX i:ℝ))
     (((G⁻¹).map (Int.cast:ℤ->ℝ)).mulVec fun i=>(yX i:ℝ)):ℝ):ℂ) by
     simp[GiC,dotProduct,Matrix.mulVec]]
   simp only[mul_re,neg_re,ofReal_re,ofReal_im,mul_zero,sub_zero];nlinarith[a4 fun i=>(yX i:ℝ)]
  have h2:(-(-((B:ℂ)/a)*(2*dotProduct (fun i=>(yX i:ℂ)) (GiC.mulVec w)))).re ≤
   2*‖(B:ℂ)/a‖*(∑ i,‖GiC.mulVec w i‖)*∑ i,|(yX i:ℝ)| := by
   rw[neg_mul,neg_neg];refine (re_le_norm _).trans ?_
   rw[norm_mul,norm_mul,norm_ofNat,mul_left_comm,<-mul_assoc]
   simpa only[ofReal_intCast,<-mul_assoc] using
    aE (k4 (fun i=>(yX i:ℝ)) (GiC.mulVec w))
     (ah zero_le_two (norm_nonneg ((B:ℂ)/a)))
  rw[neg_re] at h2;rw[sub_re];linarith[re_le_norm (-((B:ℂ)/a)*(w⬝ᵥ(GiC.mulVec w)))]
 have hf:=(hasSum_mFourier_series_apply_of_summable b0 (o 0)).tsum_eq
 have b3:∀ yX,mFourier yX (o 0)=1:=fun yX => by simpa[dotProduct] using a0 (-yX) 0
 simp only[b3,smul_eq_mul,mul_one,am 0,a1,bZ] at hf
 rw[show (∑' m:Fin n->ℤ,exp (-B*a*aL G (fun i=>(m i:ℂ)) +
  2*B*I*dotProduct (fun i=>(m i:ℂ)) w))=∑' m,q 0 m from
  aC fun m=>by simp[q],<-hf];congr 1
 let eG:(Fin n->ℤ) ≃ (Fin n->ℤ) :=
  ⟨G.mulVec,(G⁻¹).mulVec,fun m=>by rw[Matrix.mulVec_mulVec,v,Matrix.one_mulVec],
   fun m=>by rw[Matrix.mulVec_mulVec,r,Matrix.one_mulVec]⟩
 rw[<-eG.tsum_eq];refine aC fun m => ?_;congr 2
 let d:Fin n->ℂ:=fun i=>(m i:ℂ)-GiC.mulVec w i
 have z2:(fun i=>w i-((eG m i:ℤ):ℂ)) = -(GC.mulVec d):=by
  have h1:GC.mulVec d=GC.mulVec (fun j=>(m j:ℂ))-w:=by
   change GC.mulVec ((fun j=>(m j:ℂ))-GiC.mulVec w)=_
   rw[Matrix.mulVec_sub,Matrix.mulVec_mulVec,kN r,Matrix.one_mulVec]
  ext i;simp only[Pi.neg_apply,h1,Pi.sub_apply,neg_sub]
  have:((eG m i:ℤ):ℂ)=GC.mulVec (fun j=>(m j:ℂ)) i:=by simp[eG,GC,Matrix.mulVec,dotProduct]
  rw[this]
 rw[z2,Matrix.mulVec_neg,dotProduct_neg,neg_dotProduct,neg_neg,Matrix.mulVec_mulVec,kN v,
  Matrix.one_mulVec,dotProduct_comm];rfl
open Complex in
private lemma kT {a : ℂ} (c : 0 < a.re) (z : ℂ) :
 (∑' k : ℤ, exp (-B * a * (k : ℂ) ^ 2 + 2 * B * I * (k : ℂ) * z)) =
 (a ^ (1 / 2 : ℂ))⁻¹ * ∑' k : ℤ,exp (-(B/a)*((k:ℂ)-z)^2) := by
 have o:=oeis_a097913_generators_unimodular.1.1
 have h:gramZ⁻¹=1:=Matrix.inv_eq_right_inv (Matrix.ext fun | 0,0=>rfl)
 let e:ℤ ≃ (Fin 1->ℤ):=(Equiv.funUnique (Fin 1) ℤ).symm
 have l:=fp o c (fun _=>z);rw[pow_one,<-e.tsum_eq,<-e.tsum_eq] at l
 refine (aC fun k => ?_).trans (l.trans (Y _ (aC fun k => ?_)))
 · simp only[e,Equiv.funUnique_symm_apply,uniqueElim_const,aL,gramZ,dotProduct,Matrix.mulVec,
    Fin.sum_univ_one,Matrix.map_apply,Int.cast_one,one_mul,sq];congr 1;ring1
 · simp[e,h,aL,gramZ,dotProduct,Matrix.mulVec,sq]
private noncomputable def bk {n : ℕ} (a : Fin n -> Fin 2) : Fin n->ℂ :=
 fun i=>((a i).1:ℂ)/2
private noncomputable def bH {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
 (a1 a2 b1 b2 : Fin n -> Fin 2) (Z : ao) (p : (Fin n -> ℤ) × (Fin n -> ℤ)) : ℂ :=
 let u1:Fin n->ℂ:=fun i=>(p.1 i:ℂ)+bk a1 i
 let u2:Fin n->ℂ:=fun i=>(p.2 i:ℂ)+bk a2 i
 Complex.exp (B*Complex.I *
  (aL G u1*Z.1+2*ax G u1 u2*Z.2.1+aL G u2*Z.2.2) +
  2*B*Complex.I*(ax G u1 (bk b1)+ax G u2 (bk b2)))
private lemma fM {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (a1 a2 b1 b2 : Fin n -> Fin 2)
 {X : Type*} [TopologicalSpace X] {f : X -> ao} (h : Continuous f)
 (p : (Fin n -> ℤ) × (Fin n -> ℤ)) : Continuous fun x=>bH G a1 a2 b1 b2 (f x) p :=
 cV.comp ((av.mul
  (((av.mul h.fst).add (av.mul h.snd.fst)).add
   (av.mul h.snd.snd))).add av)
private noncomputable def dd {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ)
 (a1 a2 b1 b2 : Fin n -> Fin 2) (Z : ao) : ℂ :=
 ∑' p:(Fin n->ℤ) × (Fin n->ℤ),bH G a1 a2 b1 b2 Z p
private noncomputable def aw {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (Z : ao) : ℂ :=
 ∑' p:(Fin n->ℤ) × (Fin n->ℤ),Complex.exp (B*Complex.I *
   (((dotProduct p.1 (G.mulVec p.1):ℤ):ℂ)*Z.1 +
    2*((dotProduct p.1 (G.mulVec p.2):ℤ):ℂ)*Z.2.1 +
    ((dotProduct p.2 (G.mulVec p.2):ℤ):ℂ)*Z.2.2))
open Complex in
private lemma kU {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (Z : ao)
 (p : (Fin n -> ℤ) × (Fin n -> ℤ)) :
 exp (B * I * (((dotProduct p.1 (G.mulVec p.1) : ℤ) : ℂ) * Z.1 +
  2 * ((dotProduct p.1 (G.mulVec p.2) : ℤ) : ℂ) * Z.2.1 +
  ((dotProduct p.2 (G.mulVec p.2) : ℤ) : ℂ) * Z.2.2)) = bH G 0 0 0 0 Z p := by
 have c:bk (0:Fin n->Fin 2)=0:=funext fun _=>by simp only[bk,Pi.zero_apply,bw,cz,zero_div]
 simp only[bH,c,Pi.zero_apply,add_zero,aL,ax,dotProduct,Matrix.mulVec,
  Matrix.map_apply,Int.cast_sum,Int.cast_mul,mul_zero,Finset.sum_const_zero]
private lemma d_ {n : ℕ} (G : Matrix (Fin n) (Fin n) ℤ) (Z : ao) :
 aw G Z = dd G 0 0 0 0 Z := by exact aC (kU G Z)

private lemma kV (t : ℝ) (e : Fin 2) :
 (1 / 2 : ℝ) * t ^ 2 - 1 ≤ (t + (e.1 : ℝ) / 2) ^ 2 := by
 have c:(e.1:ℝ)≤1:=by exact_mod_cast (show e.1≤1 by omega)
 nlinarith only[c,sq_nonneg (t+(e.1:ℝ)),aT e.1]
open Complex Finset in
private lemma kW {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (o : aR G)
 (a1 a2 b1 b2 : Fin n -> Fin 2) {c : ℝ} (l : 0 < c) :
 ∃ bd : (Fin n->ℤ) × (Fin n->ℤ)->ℝ,Summable bd∧(∀ p,0 ≤ bd p) ∧
  ∀ Z:ao,bO c Z->∀ p,‖bH G a1 a2 b1 b2 Z p‖ ≤ bd p := by
 obtain⟨γ,hγ,J⟩:=et o.2.1
 let A:(Fin n->ℤ)->ℝ:=fun m =>
  aa (B*c * γ * n)*aa (-(B*c * γ / 2)*∑ i,(m i:ℝ)^2)
 have H:Summable A:=by
  simpa[A] using (eB n (half_pos (mul_pos (mul_pos aS l) hγ)) 0).mul_left
   (aa (B*c * γ * n))
 refine⟨fun p=>A p.1*A p.2,
  Summable.mul_of_nonneg H H (fun _=>ah (bb _).le (bb _).le)
   (fun _=>ah (bb _).le (bb _).le),
  fun _=>ah (ah (bb _).le (bb _).le)
   (ah (bb _).le (bb _).le),fun Z hΩ ⟨m1,m2⟩ => ?_⟩
 let GR:=G.map (Int.cast:ℤ->ℝ)
 let q:Fin n->ℝ:=fun i=>(m1 i:ℝ)+((a1 i).1:ℝ)/2
 let r:Fin n->ℝ:=fun i=>(m2 i:ℝ)+((a2 i).1:ℝ)/2
 have M:∀ x y:Fin n->ℝ,ax G (fun i=>(x i:ℂ)) (fun i=>(y i:ℂ)) =
  ((x⬝ᵥ(GR.mulVec y)):ℝ):=fun _ _=>by simp[ax,GR,dotProduct,Matrix.mulVec]
 have hq:∀ x,aL G x=ax G x x:=fun _=>rfl
 have v:∀ b:Fin n->Fin 2,bk b=fun i=>((((b i).1:ℝ)/2:ℝ):ℂ):=fun _ =>
  funext fun _=>by simp only[bk,ofReal_div,ofReal_natCast,ofReal_ofNat]
 have N:(fun i=>(m1 i:ℂ)+bk a1 i)=fun i=>(q i:ℂ):=funext fun _=>by
  simp only[q,v,ofReal_add,ofReal_intCast]
 have P:(fun i=>(m2 i:ℂ)+bk a2 i)=fun i=>(r i:ℂ):=funext fun _=>by
  simp only[r,v,ofReal_add,ofReal_intCast]
 dsimp only[bH,A];rw[hq,hq,N,P,v,v];simp only[M,norm_exp]
 rw[show aa (B*c * γ * n)*aa (-(B*c * γ / 2)*∑ i,(m1 i:ℝ)^2) *
  (aa (B*c * γ * n)*aa (-(B*c * γ / 2)*∑ i,(m2 i:ℝ)^2)) =
  aa (2*B*c * γ * n-(B*c * γ / 2) *
   (∑ i,(m1 i:ℝ)^2+∑ i,(m2 i:ℝ)^2)) by simp only[<-Real.exp_add];congr 1;ring1]
 apply bq
 have Q:((B:ℂ)*I*(((q⬝ᵥ(GR.mulVec q)):ℝ)*Z.1 +
  2*((q⬝ᵥ(GR.mulVec r)):ℝ)*Z.2.1+((r⬝ᵥ(GR.mulVec r)):ℝ)*Z.2.2) +
  2*B*I*((dotProduct q (GR.mulVec fun i=>((b1 i).1:ℝ)/2):ℝ) +
   (dotProduct r (GR.mulVec fun i=>((b2 i).1:ℝ)/2):ℝ))).re =
  -B*(Z.1.im*(q⬝ᵥ(GR.mulVec q))+2*Z.2.1.im*(q⬝ᵥ(GR.mulVec r)) +
   Z.2.2.im*(r⬝ᵥ(GR.mulVec r))):=by
  simp only[add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,re_ofNat,im_ofNat];ring1
 rw[Q]
 have ab:(1/2:ℝ)*(∑ i,(m1 i:ℝ)^2)-n≤∑ i,q i^2:=by
  simpa[q,sum_sub_distrib,mul_sum] using sum_le_sum fun i (_:i∈univ)=>kV (m1 i) (a1 i)
 have am:(1/2:ℝ)*(∑ i,(m2 i:ℝ)^2)-n≤∑ i,r i^2:=by
  simpa[r,sum_sub_distrib,mul_sum] using sum_le_sum fun i (_:i∈univ)=>kV (m2 i) (a2 i)
 linarith[aE (kM o (kI hΩ) q r) aS.le,aE (add_le_add (J q) (J r)) (mul_pos aS l).le,
  aE (add_le_add ab am) (mul_pos (mul_pos aS l) hγ).le]
private lemma dU {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
 (c : aR G) (a1 a2 b1 b2 : Fin n -> Fin 2) {Z : ao} (hΩ : af Z) :
 Summable (bH G a1 a2 b1 b2 Z) := by
 obtain⟨yD,hδ,l,_⟩:=fo hΩ;obtain⟨bd,o,_,q⟩:=kW c a1 a2 b1 b2 hδ;exact c_ o (q Z l)
open Complex in
private lemma kX {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (hG : aR G)
 {Z : ao} (hΩ : af Z) :
 Summable fun p : (Fin n->ℤ) × (Fin n->ℤ)=>exp (B*I *
  (((dotProduct p.1 (G.mulVec p.1):ℤ):ℂ)*Z.1 +
   2*((dotProduct p.1 (G.mulVec p.2):ℤ):ℂ)*Z.2.1 +
   ((dotProduct p.2 (G.mulVec p.2):ℤ):ℂ)*Z.2.2)) :=
 (dU hG 0 0 0 0 hΩ).congr fun p=>(kU G Z p).symm
private lemma fN {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
 (l : aR G) (a1 a2 b1 b2 : Fin n -> Fin 2) {c : ℝ} (o : 0 < c) :
 ∃ M : ℝ,0 ≤ M∧∀ Z:ao,bO c Z->‖dd G a1 a2 b1 b2 Z‖ ≤ M := by
 obtain⟨bd,q,v,r⟩:=kW l a1 a2 b1 b2 o
 exact⟨∑' p,bd p,tsum_nonneg v,fun Z hΩ =>
  (norm_tsum_le_tsum_norm (c_ q (r Z hΩ)).norm).trans
   (Summable.tsum_le_tsum (r Z hΩ) (c_ q (r Z hΩ)).norm q)⟩
private def cY (F : ao -> ℂ) : Prop :=
 ∀ (Z V:ℂ × ℂ × ℂ),af Z->DifferentiableAt ℂ (fun t:ℂ=>F (Z+t•V)) 0
private lemma fq {F : ao -> ℂ} (c : cY F) (Z V : ℂ × ℂ × ℂ) {t : ℂ}
 (h : af (Z + t • V)) : DifferentiableAt ℂ (fun s:ℂ=>F (Z+s•V)) t := by
 have heq:(fun s:ℂ=>F (Z+s•V))=(fun u:ℂ=>F (Z+t•V+u•V))∘fun s:ℂ=>s-t:=by ext s;simp[sub_smul]
 rw[heq]
 exact DifferentiableAt.comp t (by simpa only[sub_self] using c _ V h)
  (differentiableAt_id.sub_const t)
open Complex in
private lemma fO {D F : ao -> ℂ} (l : cY D) (o : cY F)
 {Ω0 : ao} (hΩ0 : af Ω0) (q : D Ω0 ≠ 0)
 (c : ∀ Z, af Z -> D Z * F Z = 0) :
 ∀ Z, af Z -> F Z = 0 := by
 have ab:Convex ℝ {Z:ℂ × ℂ × ℂ | af Z}:=fun x A y J a b ha hb hab=>by
  have z0:∀ {u v:ℝ},0<u->0<v->0<a*u+b*v:=fun hu hv=>by
   rcases eq_or_lt_of_le ha with rfl | ha'
   · simpa[show b=1 by linarith] using hv
   · exact add_pos_of_pos_of_nonneg (mul_pos ha' hu) (ah hb hv.le)
  refine⟨by simpa using z0 A.1 J.1,by simpa using z0 A.2.1 J.2.1,?_⟩
  simp only[Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,add_im,real_smul,mul_im,
   ofReal_re,ofReal_im,zero_mul,add_zero]
  have hc:0≤x.1.im*y.2.2.im+y.1.im*x.2.2.im-2*x.2.1.im*y.2.1.im:=by
   nlinarith[mul_le_mul A.2.2.le J.2.2.le (sq_nonneg _) (mul_pos A.1 A.2.1).le,
    sq_nonneg (x.1.im*y.2.2.im-y.1.im*x.2.2.im),mul_pos A.1 J.2.1,mul_pos J.1 A.2.1]
  have h3:0<a^2*(x.1.im*x.2.2.im-x.2.1.im^2)+b^2*(y.1.im*y.2.2.im-y.2.1.im^2):=by
   rcases eq_or_lt_of_le ha with rfl | ha'
   · rw[show b=1 by linarith];linarith[J.2.2]
   · nlinarith[mul_pos (sq_pos_of_pos ha') (sub_pos.mpr A.2.2),
      ah (sq_nonneg b) (sub_pos.mpr J.2.2).le]
  nlinarith[ah (ah ha hb) hc]
 intro Ω1 hΩ1
 let r:ℂ × ℂ × ℂ := Ω0;let o1:ℂ × ℂ × ℂ := Ω1;let v:ℂ × ℂ × ℂ:=o1-r
 let L:ℂ->ℂ × ℂ × ℂ:=fun t=>r+t•v
 have M:L 0 = Ω0:=by change r+(0:ℂ)•v=r;simp
 have N:L 1 = Ω1:=by change r+(1:ℂ)•(o1-r)=o1;simp
 let P:Set ℂ:=L ⁻¹' {Z | af Z}
 have Q:IsOpen P:=fL.preimage (av.add (continuous_id.smul av))
 have am:Convex ℝ P:=fun s hs t ht a b ha hb hab=>by
  have z1:(a:ℂ)+(b:ℂ)=1:=by exact_mod_cast hab
  have:L (a•s+b•t)=a•L s+b•L t:=by
   ext<;>simp only[L,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,real_smul,
    smul_eq_mul] <;>
    [linear_combination -r.1*z1;linear_combination -r.2.1*z1;
     linear_combination -r.2.2*z1]
  change af _;rw[this];exact ab hs ht ha hb hab
 have H:(0:ℂ)∈P:=by change af (L 0);rwa [M]
 have a0:(1:ℂ)∈P:=by change af (L 1);rwa [N]
 have a1:AnalyticOnNhd ℂ (fun t=>F (L t)) P:=(analyticOnNhd_iff_differentiableOn Q).mpr
   fun t ht=>(fq o r v ht).differentiableWithinAt
 have a2:=((fq l r v H).continuousAt.eventually_ne
  (by change D (L 0)≠0;rwa [M])).and (Q.mem_nhds H)
 have hz:=a1.eqOn_zero_of_preconnected_of_frequently_eq_zero am.isPreconnected H
  (Filter.Eventually.frequently (by filter_upwards [nhdsWithin_le_nhds a2] with t ⟨h1,h2⟩ using
   (mul_eq_zero.mp (c (L t) h2)).resolve_left h1)) a0
 dsimp only at hz;rwa [N] at hz
private lemma fP {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
 (l : aR G) (a1 a2 b1 b2 : Fin n -> Fin 2) :
 cY (dd G a1 a2 b1 b2) := by
 intro Z V hΩ;obtain⟨δ,hδ,o,_⟩:=fo hΩ
 let v:Set ℂ:=(fun t:ℂ=>Z+t•V) ⁻¹' {W | bO (δ / 2) W}
 have q:IsOpen v:=(kJ (δ / 2)).preimage (av.add (continuous_id.smul av))
 have A:(0:ℂ)∈v:=by
  change bO (δ / 2) (Z+(0:ℂ)•V);rw[zero_smul,add_zero];have r:=half_lt_self hδ
  exact⟨r.trans o.1,r.trans o.2.1,o.2.2.trans (mul_lt_mul'
   (by linarith only[r]) (by linarith only[r]) (sub_pos.2 o.2.1).le (sub_pos.2 (r.trans o.1)))⟩
 obtain⟨bd,M,_,N⟩:=kW l a1 a2 b1 b2 (half_pos hδ)
 have H:=(tendstoUniformlyOn_tsum M fun p (t:ℂ) (ht:t∈v) =>
  N (Z+t•V) ht p).tendstoLocallyUniformlyOn
 exact (H.differentiableOn (Filter.Eventually.of_forall fun S =>
  have J (a b c:ℂ):Differentiable ℂ fun t:ℂ=>a*(b+t*c):=
   ((differentiable_const b).add (differentiable_id.mul_const c)).const_mul a
  DifferentiableOn.fun_sum fun p _=>(Complex.differentiable_exp.comp
   (((differentiable_const _).mul (((J _ Z.1 V.1).add (J _ Z.2.1 V.2.1)).add
    (J _ Z.2.2 V.2.2))).add (differentiable_const _))).differentiableOn)
  q).differentiableAt (q.mem_nhds A)
private lemma ed {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
 (c : aR G) : cY (aw G) := by
 rw[show aw G=dd G 0 0 0 0 from funext (d_ G)];exact fP c 0 0 0 0
open Finset Matrix in
private lemma kY {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (c : G.IsSymm)
 (m : Fin n -> ℤ) : Even (dotProduct m (G.mulVec m)-∑ i,m i*G i i) := by
 suffices ∀ s:Finset (Fin n),Even ((∑ i∈s,∑ j∈s,m i*(G i j*m j))-∑ i∈s,m i*G i i) by
  simpa[dotProduct,mulVec,mul_sum] using this univ
 intro s;refine Finset.induction_on s (by simp) fun a s o ih => ?_
 have h:∀ j,G j a=G a j:=fun j=>by simpa[transpose_apply] using Y (fun M=>M a j) c
 simp only[sum_insert o,sum_add_distrib]
 have l:∑ i∈s,m i*(G i a*m a)=∑ j∈s,m a*(G a j*m j):=ag rfl fun j _=>by rw[h j];ring1
 rw[l,show m a*(G a a*m a)+∑ j∈s,m a*(G a j*m j) +
  ((∑ j∈s,m a*(G a j*m j))+∑ i∈s,∑ j∈s,m i*(G i j*m j)) -
  (m a*G a a+∑ i∈s,m i*G i i) =
  ((∑ i∈s,∑ j∈s,m i*(G i j*m j))-∑ i∈s,m i*G i i) +
   m a*(m a-1)*G a a+2*∑ j∈s,m a*(G a j*m j) by ring1]
 exact (ih.add ((Int.even_mul_pred_self (m a)).mul_right _)).add ⟨_,two_mul _⟩
section
open Complex
private lemma bW (k : ℤ) :
 Complex.exp (2 * B * Complex.I * (k : ℂ)) = 1 := by
 rw[mul_comm];exact exp_int_mul_two_pi_mul_I k
private lemma kZ {k : ℤ} (c : Even k) : exp (B*I*(k:ℂ))=1 := by
 rcases c with⟨q,rfl⟩;rw[show (B:ℂ)*I*((q+q:ℤ):ℂ)=2*B*I*q by push_cast;ring1];exact bW q
end
open Complex Equiv in
private lemma eV {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
 (c : aR G) (Z : ao) (hΩ : af Z) :
 aw G (Z.1 + 2, Z.2.1, Z.2.2) = aw G Z ∧
 aw G (Z.1, Z.2.1 + 1, Z.2.2) = aw G Z ∧
 aw G (Z.2.2, Z.2.1, Z.1) = aw G Z ∧
 aw G (Z.1, -Z.2.1, Z.2.2) = aw G Z ∧
 aw G (Z.1 + 2 * Z.2.1 + Z.2.2, Z.2.1 + Z.2.2, Z.2.2) = aw G Z ∧
 aw G (-1 / Z.1, Z.2.1 / Z.1, Z.2.2 - Z.2.1 ^ 2 / Z.1) =
  ((-Complex.I * Z.1) ^ (1 / 2 : ℂ)) ^ n * aw G Z := by
 have q:∀ u v,(v⬝ᵥ(G.mulVec u))=(u⬝ᵥ(G.mulVec v)):=fun u v=>by
  rw[Matrix.dotProduct_mulVec,<-Matrix.mulVec_transpose,c.1.eq,dotProduct_comm]
 have r:∀ (z:ℂ) (k:ℤ),exp (z+2*B*I*k)=exp z :=
  fun z k=>by rw[exp_add,bW,mul_one]
 refine⟨aC fun⟨u,v⟩ => ?_,aC fun⟨u,v⟩ => ?_,?_,?_,?_,?_⟩
 · conv_rhs=>rw[<-r _ ((u⬝ᵥ(G.mulVec u)))]
   congr 1;dsimp only;ring1
 · conv_rhs=>rw[<-r _ ((u⬝ᵥ(G.mulVec v)))]
   congr 1;dsimp only;ring1
 · unfold aw;rw[<-(prodComm (Fin n->ℤ) (Fin n->ℤ)).tsum_eq]
   exact aC fun⟨u,v⟩=>Y exp (by dsimp;rw[q v u];ring1)
 · unfold aw;rw[<-(prodCongr (Equiv.refl _) (Equiv.neg _)).tsum_eq]
   exact aC fun⟨_,_⟩=>by simp[Matrix.mulVec_neg,dotProduct_neg]
 · let e:(Fin n->ℤ) × (Fin n->ℤ) ≃ (Fin n->ℤ) × (Fin n->ℤ) :=
    ⟨fun p=>(p.1,p.2-p.1),fun p=>(p.1,p.2+p.1),fun⟨_,_⟩=>by simp,fun⟨_,_⟩=>by simp⟩
   unfold aw;rw[<-e.tsum_eq];refine aC fun⟨u,v⟩=>Y exp ?_
   simp only[e,coe_fn_mk,Matrix.mulVec_sub,dotProduct_sub,sub_dotProduct,q v u,Int.cast_sub];ring1
 · let Ω':ao:=(-1/Z.1,Z.2.1/Z.1,Z.2.2-Z.2.1^2/Z.1)
   have h1:=kX c (Z := Ω') (kK hΩ);have h2:=kX c hΩ
   change aw G Ω'=_;unfold aw
   conv_lhs=>rw[<-(prodComm (Fin n->ℤ) (Fin n->ℤ)).tsum_eq]
   conv_rhs=>enter [2];rw[<-(prodComm (Fin n->ℤ) (Fin n->ℤ)).tsum_eq]
   simp only[prodComm_apply];rw[h1.prod_symm.tsum_prod,h2.prod_symm.tsum_prod,<-bZ]
   dsimp only[Prod.fst_swap,Prod.snd_swap];refine aC fun m2 => ?_
   let GC:=G.map (Int.cast:ℤ->ℂ);let GiC:=(G⁻¹).map (Int.cast:ℤ->ℂ)
   let a:ℂ:=-I*Z.1;have ha:0<a.re:=by simp[a,hΩ.1]
   have A:a≠0:=fun h=>by simp only[h,zero_re,lt_self_iff_false] at ha
   have hΩ1:Z.1=I*a:=by simp only[a,<-mul_assoc];simp
   let l:Fin n->ℂ:=fun i=>(m2 i:ℂ)
   let v:Fin n->ℂ:=fun i=>Z.2.1*l i
   have Q:=Y ((a^(1/2:ℂ))^n * ·) (fp c ha (GC.mulVec v))
   rw[mul_inv_cancel_left₀ (pow_ne_zero n (kP A _))] at Q
   have z0:((G⁻¹).map (Int.cast:ℤ->ℂ)).mulVec (GC.mulVec v)=v:=by
    rw[Matrix.mulVec_mulVec,kN (kO c).2.1,Matrix.one_mulVec]
   simp_rw[z0] at Q
   have H:∀ u:Fin n->ℤ,(((u⬝ᵥ(G.mulVec m2)):ℤ):ℂ) =
    dotProduct (fun i=>(u i:ℂ)) (GC.mulVec l):=fun u=>by
    simp[GC,l,dotProduct,Matrix.mulVec]
   have J:∀ u:Fin n->ℤ,(((u⬝ᵥ(G.mulVec u)):ℤ):ℂ) =
    aL G (fun i=>(u i:ℂ)):=fun u=>by simp[aL,dotProduct,Matrix.mulVec]
   have z1:GC.transpose=GC:=by
    ext i j;simpa[GC,Matrix.transpose_apply] using Y (fun M=>(M i j:ℂ)) c.1
   have N:GC.mulVec v=Z.2.1•GC.mulVec l:=by
    change GC.mulVec (Z.2.1•l)=_;exact Matrix.mulVec_smul GC Z.2.1 l
   have ab:∀ m1:Fin n->ℤ,aL G (fun i=>(m1 i:ℂ)-v i)=aL G (fun i=>(m1 i:ℂ)) -
     2*Z.2.1*dotProduct (fun i=>(m1 i:ℂ)) (GC.mulVec l) +
     Z.2.1^2*aL G l:=fun m1=>by
    let o:Fin n->ℂ:=fun i=>(m1 i:ℂ)
    change dotProduct (o-v) (GC.mulVec (o-v))=_
    have z2:(v⬝ᵥ(GC.mulVec o))=(o⬝ᵥ(GC.mulVec v)):=by
     rw[Matrix.dotProduct_mulVec,<-Matrix.mulVec_transpose,z1,dotProduct_comm]
    rw[Matrix.mulVec_sub,dotProduct_sub,sub_dotProduct,sub_dotProduct,z2,N]
    change aL G o-(o⬝ᵥ(Z.2.1•GC.mulVec l)) -
     ((o⬝ᵥ(Z.2.1•GC.mulVec l))-dotProduct (Z.2.1•l) (Z.2.1•GC.mulVec l))=_
    simp only[dotProduct_smul,smul_dotProduct,smul_eq_mul,aL];ring1
   let P:=exp (B*I*(aL G l*Z.2.2))
   rw[show (∑' m1:Fin n->ℤ,exp (B*I*((((m1⬝ᵥ(G.mulVec m1)):ℤ):ℂ) *
     Ω'.1+2*(((m1⬝ᵥ(G.mulVec m2)):ℤ):ℂ) * Ω'.2.1 +
     (((m2⬝ᵥ(G.mulVec m2)):ℤ):ℂ) * Ω'.2.2))) =
    P*∑' m1:Fin n->ℤ,exp (-(B/a)*aL G (fun i=>(m1 i:ℂ)-v i)) by
    rw[<-bZ];refine aC fun m1 => ?_;simp only[P,<-exp_add,J,H,ab,Ω'];rw[hΩ1];dsimp only[l]
    congr 1;have:=I_ne_zero;field_simp [A];ring1,
    <-Q,<-mul_assoc,mul_comm P,mul_assoc,<-bZ]
   congr 1;refine aC fun m1 => ?_;simp only[P,<-exp_add,J,H,N,dotProduct_smul,smul_eq_mul,a]
   congr 1;ring1
open Complex in
private lemma de {m n : ℕ} {G : Matrix (Fin m) (Fin m) ℤ}
 {H : Matrix (Fin n) (Fin n) ℤ} (c : aR G) (l : aR H)
 {Z : ao} (hΩ : af Z) :
 aw (co G H) Z = aw G Z * aw H Z := by
 let e:((Fin m->ℤ) × (Fin m->ℤ)) × ((Fin n->ℤ) × (Fin n->ℤ)) ≃
  (Fin (m+n)->ℤ) × (Fin (m+n)->ℤ) :=
  ⟨fun pq=>(Sum.elim pq.1.1 pq.2.1∘ay.symm,Sum.elim pq.1.2 pq.2.2∘ay.symm),
   fun p=>(((fun i=>p.1 (ay (Sum.inl i))),fun i=>p.2 (ay (Sum.inl i))),
    ((fun j=>p.1 (ay (Sum.inr j))),fun j=>p.2 (ay (Sum.inr j)))),
   fun⟨⟨_,_⟩,⟨_,_⟩⟩=>by simp only[Function.comp_def,ay.symm_apply_apply,Sum.elim_inl,Sum.elim_inr],
   fun⟨_,_⟩=>by ext k<;>(obtain⟨s,rfl⟩:=ay.surjective k;cases s <;>
     simp only[Function.comp_apply,ay.symm_apply_apply,Sum.elim_inl,Sum.elim_inr])⟩
 unfold aw;rw[tsum_mul_tsum_of_summable_norm (kX c hΩ).norm (kX l hΩ).norm,<-e.tsum_eq]
 refine aC fun⟨⟨_,_⟩,⟨_,_⟩⟩ => ?_
 simp only[e,Function.comp_apply,Equiv.coe_fn_mk,d9,Equiv.symm_apply_apply,
  Sum.elim_inl,Sum.elim_inr,Int.cast_add,<-exp_add];congr 1;ring1
private lemma dV {m n : ℕ} (h : m = n) (G : Matrix (Fin m) (Fin m) ℤ)
 (Z : ao) : aw (dw h G) Z=aw G Z:=by subst h;rfl

private lemma ee {d : ℕ} {G : Matrix (Fin d) (Fin d) ℤ}
 (c : aR G) (k : ℕ) {Z : ao} (hΩ : af Z) :
 aw (cN G k) Z = aw G Z ^ k := by
 induction k with
 | zero =>
  have l:∀ v:Fin (d*0)->ℤ,v=0:=fun v=>funext fun i=>Fin.elim0 ⟨i.1,by
   have:=i.2;simp only[Nat.mul_zero,mul_zero,not_lt_zero] at this⟩
  rw[pow_zero,aw,tsum_eq_single (0,0) fun p o =>
   absurd (Prod.ext (l p.1) (l p.2)) o];simp[dotProduct]
 | succ k ih =>
  rw[cN,de (bt c k) c hΩ,ih,pow_succ]
section
open Complex
private lemma j0 (k : ℤ) {L : ℝ} (h : 0 < L) :
 (∫ x : ℝ in Set.Ioc 0 L, exp (2 * B * I * (k : ℂ) * (x : ℂ) / (L : ℂ))) =
  if k = 0 then (L : ℂ) else 0 := by
 rw[<-intervalIntegral.integral_of_le h.le]
 by_cases hk:k=0
 · subst hk;simp
 · rw[ad hk]
   let c:ℂ:=2*B*I*k/L
   have o:c≠0:=div_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero two_ne_zero (cD aS.ne')) I_ne_zero)
    (Int.cast_ne_zero.mpr hk)) (cD h.ne')
   have q:∀ x∈Set.uIcc (0:ℝ) L,HasDerivAt (fun t:ℝ=>exp (c*t)/c) (exp (c*x)) x:=fun x _=>by
    simpa[mul_div_cancel_right₀ _ o] using
     ((by simpa using (ofRealCLM.hasDerivAt (x:=x)).const_mul c :
      HasDerivAt (fun t:ℝ=>c*t) c x).cexp).div_const c
   rw[show (fun x:ℝ=>exp (2*B*I*k*x/L))=fun x:ℝ=>exp (c*x) by
    ext x;simp only[c];congr 1;ring1]
   have l:Continuous fun x:ℝ=>exp (c*x):=
   cV.comp (av.mul bM)
   rw[intervalIntegral.integral_eq_sub_of_hasDerivAt q (l.intervalIntegrable 0 L),
    show c*(L:ℂ)=2*B*I*k from div_mul_cancel₀ _ (cD h.ne')]
   rw[bW];simp
private noncomputable def j1 (t : ℝ × ℝ × ℝ) : ao:=((t.1:ℂ)+I,(t.2.1:ℂ),(t.2.2:ℂ)+I)
private noncomputable def j2 (a b c : ℤ) (t : ℝ × ℝ × ℝ) : ℂ :=
 exp (-B*I*(a*(t.1:ℂ)+2*b*(t.2.1:ℂ)+c*(t.2.2:ℂ)))
private lemma gr : Continuous j1 :=
 ((bM.comp continuous_fst).add av).prodMk
  ((bM.comp continuous_snd.fst).prodMk
   ((bM.comp continuous_snd.snd).add av))
private lemma gs (a b c : ℤ) : Continuous (j2 a b c) :=
 cV.comp (av.mul
  (((av.mul (bM.comp continuous_fst)).add
   (av.mul (bM.comp continuous_snd.fst))).add
   (av.mul (bM.comp continuous_snd.snd))))
end
open Complex MeasureTheory Set in
private lemma j3 {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ} (l : aR G)
 (a b c : ℤ) :
 (∫ t in Ioc (0 : ℝ) 2 ×ˢ (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 2), aw G (j1 t) * j2 a b c t) =
 4 * (aa (-B * ((a : ℝ) + c)) : ℂ) * (genus2RepCount G a b c : ℂ) := by
 let r:Set (ℝ × ℝ × ℝ):=Ioc 0 2 ×ˢ (Ioc 0 1 ×ˢ Ioc 0 2)
 have A:MeasurableSet r:=measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
 have H:volume r=4:=by
  simp only[r,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc];norm_num
 obtain⟨bd,M,_,N⟩:=kW l 0 0 0 0 (by norm_num1:(0:ℝ)<1/2)
 let g:(Fin n → ℤ) × (Fin n → ℤ) → ℝ × ℝ × ℝ → ℂ:=fun p t=>bH G 0 0 0 0 (j1 t) p*j2 a b c t
 have o:∀ p t,‖g p t‖ ≤ bd p:=fun p t=>by
  have P:‖j2 a b c t‖=1:=by
   rw[j2,show -(B:ℂ)*I*(a*t.1+2*b*t.2.1+c*t.2.2) =
    ((-B*(a*t.1+2*b*t.2.1+c*t.2.2):ℝ):ℂ)*I by
     push_cast;ring1];exact norm_exp_ofReal_mul_I _
  simpa[g,norm_mul,P] using N (j1 t) (by simp[j1,bO];norm_num) p
 simp_rw[d_,dd,<-tsum_mul_right]
 rw[integral_tsum
  (fun p=>(Continuous.aestronglyMeasurable (f:=fun t=>bH G 0 0 0 0 (j1 t) p*j2 a b c t)
   ((fM 0 0 0 0 gr p).mul (gs a b c))))
  (ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun p =>
   (setLIntegral_mono' A (g:=fun _=>ENNReal.ofReal (bd p)) fun t _ =>
    ofReal_norm (g p t)▸ENNReal.ofReal_le_ofReal (o p t)).trans_eq
    (by rw[setLIntegral_const,H]))
   (by
    rw[ENNReal.tsum_mul_right,
     <-ENNReal.ofReal_tsum_of_nonneg (fun p=>(norm_nonneg _).trans (o p 0)) M]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num))))]
 have q:∀ {β : Type} [MeasureSpace β]
  [SFinite (volume:Measure β)]
  (u:Set ℝ) (v:Set β) (f1:ℝ->ℂ) (f2 : β -> ℂ),
  (∫ z in u ×ˢ v,f1 z.1*f2 z.2)=(∫ x in u,f1 x) * ∫ y in v,f2 y:=fun u v f1 f2=>by
  rw[Measure.volume_eq_prod];exact setIntegral_prod_mul f1 f2 u v
 have J:∀ p,(∫ t in r,g p t) =
  if dotProduct p.1 (G.mulVec p.1)=a∧dotProduct p.1 (G.mulVec p.2)=b ∧
   dotProduct p.2 (G.mulVec p.2)=c then
   4*(aa (-B*((a:ℝ)+c)):ℂ) else 0:=fun p=>by
  set qa:=dotProduct p.1 (G.mulVec p.1);set qb:=dotProduct p.1 (G.mulVec p.2)
  set qc:=dotProduct p.2 (G.mulVec p.2)
  have Q:∀ t,g p t=(exp (-B*((qa:ℂ)+qc))*exp (2*B*I*((qa-a:ℤ):ℂ)*t.1/((2:ℝ):ℂ))) *
   (exp (2*B*I*((qb-b:ℤ):ℂ)*t.2.1/((1:ℝ):ℂ)) *exp (2*B*I*((qc-c:ℤ):ℂ)*t.2.2/((2:ℝ):ℂ))) :=
   fun t=>by
    dsimp only[g];rw[<-kU];simp only[j1,j2,<-exp_add]
    congr 1;push_cast;linear_combination (B:ℂ)*((qa:ℂ)+qc)*I_sq
  simp_rw[Q]
  rw[q (Ioc 0 2) (Ioc (0:ℝ) 1 ×ˢ Ioc (0:ℝ) 2)
   (fun x:ℝ=>exp (-B*((qa:ℂ)+qc))*exp (2*B*I*((qa-a:ℤ):ℂ)*x/((2:ℝ):ℂ)))
   (fun y:ℝ × ℝ=>exp (2*B*I*((qb-b:ℤ):ℂ)*y.1/((1:ℝ):ℂ)) *exp (2*B*I*((qc-c:ℤ):ℂ)*y.2/((2:ℝ):ℂ))),
   q (Ioc 0 1) (Ioc (0:ℝ) 2)
    (fun x:ℝ=>exp (2*B*I*((qb-b:ℤ):ℂ)*x/((1:ℝ):ℂ)))
    (fun y:ℝ=>exp (2*B*I*((qc-c:ℤ):ℂ)*y/((2:ℝ):ℂ))),
   integral_const_mul,j0 (qa-a) two_pos,
   j0 (qb-b) one_pos,j0 (qc-c) two_pos];simp only[sub_eq_zero]
  by_cases h:qa=a∧qb=b∧qc=c
  · rcases h with⟨rfl,rfl,rfl⟩;simp[ofReal_exp];ring1
  · rw[ad h];split_ifs<;>first | exact absurd ⟨‹_›,‹_›,‹_›⟩ h | simp only[mul_zero,zero_mul]
 classical
 let S:=(cO l a b c).1.toFinset
 rw[aC J,tsum_eq_sum (s:=S) fun p hp=>ad (by simpa[S] using hp),
  ag rfl fun p hp=>ai (by simpa[S] using hp),Finset.sum_const,nsmul_eq_mul,
  mul_comm (S.card:ℂ),genus2RepCount,<-Fintype.card_coe,<-Nat.card_eq_fintype_card]
 exact Y (_ * ·) (Y Nat.cast
  (Nat.card_congr (Equiv.subtypeEquivRight fun _=>by simp[S])).symm)
open Complex Finset MeasureTheory in
private lemma fQ {ι : Type} (s : Finset ι)
 (rk : ι -> ℕ) (G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) ℤ)
 (l : ∀ i ∈ s, aR (G i)) (q : ι -> ℚ) :
 (∑ i ∈ s, q i • genus2Theta (G i) = 0) ↔
  (∀ Z : ao, af Z -> ∑ i ∈ s, (q i : ℂ) * aw (G i) Z = 0) := by
 refine⟨fun J Z hΩ => ?_,fun J=>funext fun⟨a,b,c⟩ => ?_⟩
 · let o:ℤ × ℤ × ℤ->ℂ:=fun t=>exp (B*I*(t.1*Z.1+2*t.2.1*Z.2.1+t.2.2*Z.2.2))
   have r:∀ i∈s,HasSum (fun t:ℤ × ℤ × ℤ =>
    (q i:ℂ)*((genus2RepCount (G i) t.1 t.2.1 t.2.2:ℂ)*o t))
    ((q i:ℂ)*aw (G i) Z):=fun i hi=>by
    let φ : (Fin (rk i)->ℤ) × (Fin (rk i)->ℤ)->ℤ × ℤ × ℤ:=fun p =>
     (dotProduct p.1 ((G i).mulVec p.1),dotProduct p.1 ((G i).mulVec p.2),
      dotProduct p.2 ((G i).mulVec p.2))
    refine (((kX (l i hi) hΩ).hasSum.tsum_fiberwise φ).congr_fun fun⟨a,b,c⟩ => ?_
     ).mul_left (q i:ℂ)
    rw[show (fun p : φ ⁻¹' {(a,b,c)}=>o (φ p.1))=fun _=>o (a,b,c) from
     funext fun p=>Y o p.2,tsum_const,nsmul_eq_mul]
    exact Y (fun k:ℕ=>(k:ℂ)*o (a,b,c))
     (Nat.card_congr (Equiv.subtypeEquivRight fun _=>by
      simp[φ,Set.mem_preimage]))
   rw[<-(hasSum_sum r).tsum_eq];refine (aC fun t => ?_).trans tsum_zero
   have hc:∑ i∈s,(q i:ℂ)*(genus2RepCount (G i) t.1 t.2.1 t.2.2:ℂ)=0:=by
    exact_mod_cast (by simpa[genus2Theta] using congrFun J t :
     ∑ i∈s,q i*(genus2RepCount (G i) t.1 t.2.1 t.2.2:ℚ)=0)
   simp only[<-mul_assoc,<-sum_mul,hc,zero_mul]
 · simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,genus2Theta]
   let M:Set (ℝ × ℝ × ℝ):=Set.Ioc 0 2 ×ˢ (Set.Ioc 0 1 ×ˢ Set.Ioc 0 2)
   have N:∀ i∈s,IntegrableOn
    (fun t=>(q i:ℂ)*(aw (G i) (j1 t)*j2 a b c t)) M:=fun i hi=>by
    obtain⟨bd,A,_,H⟩:=kW (l i hi) 0 0 0 0 (by norm_num1:(0:ℝ)<1/2)
    have hc:Continuous fun t=>aw (G i) (j1 t):=by
     simp_rw[d_]
     exact continuous_tsum (fM 0 0 0 0 gr) A
      fun p _=>H _ (by simp[j1,bO];norm_num) p
    have v:Continuous fun t=>(q i:ℂ)*(aw (G i) (j1 t)*j2 a b c t) :=av.mul (hc.mul (gs a b c))
    exact (v.continuousOn.integrableOn_compact
     (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
     (Set.prod_mono Set.Ioc_subset_Icc_self
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self))
   have P:4*(aa (-B*((a:ℝ)+c)):ℂ) *
    ∑ i∈s,(q i:ℂ)*(genus2RepCount (G i) a b c:ℂ)=0:=by
    rw[mul_sum,ag rfl fun i hi=>show 4*(aa (-B*((a:ℝ)+c)):ℂ) *
      ((q i:ℂ)*(genus2RepCount (G i) a b c:ℂ)) =
     ∫ t in M,(q i:ℂ)*(aw (G i) (j1 t)*j2 a b c t) by rw[integral_const_mul,j3 (l i hi)];ring1,
     <-integral_finsetSum s N]
    exact (setIntegral_congr_fun
     (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)) fun t _=>by
      simp only[<-mul_assoc,<-sum_mul,J (j1 t) (by simp[j1,af]),zero_mul]).trans (integral_zero _ _)
   exact_mod_cast (mul_eq_zero.mp P).resolve_left
    (mul_ne_zero (by norm_num1) (cD (bb _).ne'))
open Complex Finset in
private lemma ip {n : ℕ} {G : Matrix (Fin n) (Fin n) ℤ}
 (l : c8 G) {z2 : ℂ} (c : 0 < z2.im) :
 Filter.Tendsto
  (fun η : ℝ => ((η : ℂ) ^ (1 / 2 : ℂ)) ^ n * aw G (1 + Complex.I * (η : ℂ), 0, z2))
  (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
 rcases l with⟨o,v0,P⟩;obtain⟨γ,hγ,v⟩:=et o.2.1
 let d:Fin n->ℤ:=(G⁻¹).mulVec fun i=>G i i
 have H:¬∀ i,Even (d i):=fun ha=>P (fK o.1 (fun i=>by
  rw[show G i i=(G.mulVec d) i by
   simp only[d,Matrix.mulVec_mulVec,(kO o).1,Matrix.one_mulVec],Matrix.mulVec,
   dotProduct]
  exact even_sum _ fun j _=>(ha j).mul_left _) v0)
 let GR:=G.map (Int.cast:ℤ->ℝ)
 let Qv:(Fin n->ℤ)->ℝ:=fun m =>
  dotProduct (fun i=>(m i:ℝ)-d i/2) (GR.mulVec fun i=>(m i:ℝ)-d i/2)
 have Q:∀ m,1/4≤Qv m:=fun m=>by
  let u:Fin n->ℤ:=fun i=>2*m i-d i
  have hp:=o.2.1.dotProduct_mulVec_pos (x:=fun i=>(u i:ℝ)) fun h =>
   H fun i=>⟨m i,by have:=congrFun (k0 h) i;dsimp[u] at this;omega⟩
  have A:1≤(u⬝ᵥ(G.mulVec u)):=Int.lt_iff_add_one_le.mp
   (by exact_mod_cast (by simpa[dotProduct,Matrix.mulVec] using hp :
    (0:ℝ)<((u⬝ᵥ(G.mulVec u)):ℤ)))
  have h1:(1:ℝ)≤((u⬝ᵥ(G.mulVec u)):ℤ):=by exact_mod_cast A
  rw[show Qv m=(1/4:ℝ)*((u⬝ᵥ(G.mulVec u)):ℤ) by
   dsimp only[Qv]
   rw[show (fun i=>(m i:ℝ)-d i/2)=(1/2:ℝ)•fun i=>(u i:ℝ) by
    ext i;simp[u];ring1]
   simp only[Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,
    show dotProduct (fun i=>(u i:ℝ)) (GR.mulVec fun i=>(u i:ℝ)) =
     ((u⬝ᵥ(G.mulVec u)):ℤ) by simp[GR,dotProduct,Matrix.mulVec]];ring1]
  linarith
 let q:ℂ->ℂ:=fun z=>∑' m:Fin n->ℤ,exp (B*I*(((m⬝ᵥ(G.mulVec m)):ℤ)*z))
 have r:∀ {z:ℂ},0<z.im->Summable fun m:Fin n->ℤ =>
  exp (B*I*(((m⬝ᵥ(G.mulVec m)):ℤ)*z)):=fun {z} A =>
  c_ (by
   simpa only[zero_mul,add_zero] using eB n (mul_pos (mul_pos aS A) hγ) 0)
   fun m=>by
   rw[norm_exp];apply bq
   rw[show ((B:ℂ)*I*(((m⬝ᵥ(G.mulVec m)):ℤ)*z)).re = -B*z.im*((m⬝ᵥ(G.mulVec m)):ℤ) by
     simp[mul_re,mul_im];ring1]
   nlinarith only[show γ * ∑ i,(m i:ℝ)^2≤((m⬝ᵥ(G.mulVec m)):ℤ) by
    simpa[dotProduct,Matrix.mulVec] using v fun i=>(m i:ℝ),mul_pos aS A]
 let D:ℝ:=∑ i,((d i:ℝ)/2)^2
 have J:Summable fun m=>aa (-(B/2)*Qv m):=c_
  (by
   simpa using (eB n (div_pos (mul_pos aS hγ) (by norm_num1:(0:ℝ)<4)) 0).mul_left
    (aa (B/2 * γ * D))) fun m=>by
   rw[Real.norm_of_nonneg (bb _).le,<-Real.exp_add];apply bq
   have h2:(1/2:ℝ)*(∑ i,(m i:ℝ)^2)-D≤∑ i,((m i:ℝ)-d i/2)^2:=by
    simpa[D,sum_sub_distrib,mul_sum] using sum_le_sum fun i _ =>
     show (1/2:ℝ)*(m i:ℝ)^2-((d i:ℝ)/2)^2≤((m i:ℝ)-d i/2)^2 by
      linarith only[sq_nonneg ((m i:ℝ)/2-d i/2)]
   nlinarith only[h2,v fun i=>(m i:ℝ)-d i/2,mul_pos aS hγ,aS]
 refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
  (Filter.Eventually.of_forall fun _=>norm_nonneg _)
  (g:=fun η => (∑' m,aa (-(B/2)*Qv m))*‖q z2‖ *
   aa (-(B/8) * η⁻¹)) ?_ (k2 (div_pos aS (by norm_num1:(0:ℝ)<8)) _))
 filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with η hη hη1
 have z0:aw G (1+I * η,0,z2)=q (1+I * η)*q z2:=by
  unfold aw;rw[tsum_mul_tsum_of_summable_norm (r (z:=1+I * η) (by simpa using hη)).norm (r c).norm]
  exact aC fun⟨_,_⟩=>by rw[<-exp_add];simp[mul_add]
 let w:Fin n->ℂ:=fun i=>(G i i:ℂ)/2
 have M:((η : ℂ)^(1/2:ℂ))^n*q (1+I * η) =
  ∑' m:Fin n->ℤ,exp (-(B / η)*aL G (fun i=>(m i:ℂ)-d i/2)):=by
  have heq:q (1+I * η)=∑' m:Fin n->ℤ,exp (-B * η * aL G (fun i=>(m i:ℂ)) +
    2*B*I*dotProduct (fun i=>(m i:ℂ)) w):=aC fun m=>by
   have he:=kZ (kY o.1 m);rw[Int.cast_sub,mul_sub,exp_sub,div_eq_one_iff_eq (exp_ne_zero _)] at he
   rw[show aL G (fun i=>(m i:ℂ))=((m⬝ᵥ(G.mulVec m)):ℤ) by
    simp[aL,dotProduct,Matrix.mulVec],
    show 2*(B:ℂ)*I*dotProduct (fun i=>(m i:ℂ)) w=B*I*(∑ i,m i*G i i:ℤ) by
      simp only[w,dotProduct,mul_sum,Int.cast_sum,Int.cast_mul];exact ag rfl fun _ _=>by ring1,
    exp_add,<-he,<-exp_add];congr 1
   linear_combination (B:ℂ) * η * ((m⬝ᵥ(G.mulVec m)):ℤ)*I_sq
  rw[heq,fp o (by simpa:0<(η : ℂ).re) w,mul_inv_cancel_left₀ (pow_ne_zero n (kP (cD hη.ne') _))]
  exact aC fun m=>by congr 3;ext i;simp[d,w,Matrix.mulVec,dotProduct,sum_div,mul_div_assoc]
 rw[z0,<-mul_assoc,M,norm_mul]
 refine (mul_le_mul_of_nonneg_right (k3 J (C:=aa (-(B/8) * η⁻¹))
  fun m => ?_) (norm_nonneg _)).trans_eq (by ring1)
 rw[show aL G (fun i=>(m i:ℂ)-d i/2)=(Qv m:ℂ) by
  simp[Qv,GR,aL,dotProduct,Matrix.mulVec],
  show -((B:ℂ) / η)*(Qv m:ℂ)=((-(B * η⁻¹*Qv m):ℝ):ℂ) by
   push_cast;ring1,norm_exp,ofReal_re,<-Real.exp_add]
 have N:1 ≤ η⁻¹ := (one_div η)▸((one_lt_div hη).mpr hη1).le;apply bq
 have m1:B*Qv m≤B * η⁻¹*Qv m :=
  mul_le_mul_of_nonneg_right (by linarith only[aE N aS.le])
   (by linarith[Q m])
 have m2:=aE (Q m) (ah aS.le (inv_nonneg.mpr hη.le));linarith
private def ce (i : Fin 4) : Fin 2 × Fin 2 :=
 (⟨i.1/2,by omega⟩,⟨i.1 % 2,Nat.mod_lt _ (by omega)⟩)
private noncomputable def aQ (a : Fin 2 × Fin 2) (Z : ao) (m : ℤ × ℤ) : ℂ :=
 let u1:ℂ:=(m.1:ℂ)+(a.1.1:ℂ)/2
 let u2:ℂ:=(m.2:ℂ)+(a.2.1:ℂ)/2
 Complex.exp (2*B*Complex.I*(u1^2*Z.1+2*u1*u2*Z.2.1+u2^2*Z.2.2))
private noncomputable def ae (i : Fin 4) (Z : ao) : ℂ:=∑' m:ℤ × ℤ,aQ (ce i) Z m
private def j4 : ℤ × ℤ ≃ (Fin 1->ℤ) × (Fin 1->ℤ) :=
 ⟨fun m=>(fun _=>m.1,fun _=>m.2),fun p=>(p.1 0,p.2 0),fun⟨_,_⟩=>rfl,fun⟨_,
  _⟩=>Prod.ext (funext fun | 0=>rfl) (funext fun | 0=>rfl)⟩
private lemma j5 (a : Fin 2 × Fin 2) (Z : ao) (m : ℤ × ℤ) :
 aQ a Z m = bH gramZ (fun _ => a.1) (fun _ => a.2) 0 0
  (2 * Z.1, 2 * Z.2.1, 2 * Z.2.2) (j4 m) := by
 simp only[aQ,bH,j4,Equiv.coe_fn_mk,bk,Pi.zero_apply,bw,cz,zero_div,aL,ax,dotProduct,Matrix.mulVec,
  gramZ,Fin.sum_univ_one,Matrix.map_apply,Int.cast_one,one_mul,mul_zero,add_zero]
 congr 1;ring1
private lemma j6 (i : Fin 4) (Z : ao) :
 ae i Z = dd gramZ (fun _ => (ce i).1) (fun _ => (ce i).2) 0 0
  (2 * Z.1, 2 * Z.2.1, 2 * Z.2.2) := by
 unfold ae dd;rw[<-j4.tsum_eq];exact aC (j5 _ Z)
open Complex in
private lemma j7 {Z : ao} (h : af Z) : af (2*Z.1,2*Z.2.1,2*Z.2.2) := by
 simp only[af,mul_im,re_ofNat,im_ofNat,zero_mul,add_zero]
 exact⟨by linarith only[h.1],by linarith only[h.2.1],by linear_combination 4*h.2.2⟩
private lemma eC (a : Fin 2 × Fin 2) {Z : ao} (hΩ : af Z) :
 Summable (aQ a Z) := by
 exact (j4.summable_iff.mpr (dU oeis_a097913_generators_unimodular.1.1
  (fun _=>a.1) (fun _=>a.2) 0 0 (j7 hΩ))).congr fun m=>(j5 a Z m).symm
open MvPolynomial in
private lemma eh (P : U) :
 cY (fun Z => MvPolynomial.eval (fun i => ae i Z) P) := by
 have c:∀ i:Fin 4,cY (ae i):=fun i Z V hΩ =>
  (fP oeis_a097913_generators_unimodular.1.1 (fun _=>(ce i).1)
   (fun _=>(ce i).2) 0 0 (2*Z.1,2*Z.2.1,2*Z.2.2)
   (2*V.1,2*V.2.1,2*V.2.2) (j7 hΩ)).congr_of_eventuallyEq
   (Filter.Eventually.of_forall fun t=>by
    let W:ao:=Z+t•V
    change ae i W=_;rw[j6];congr 1
    exact Prod.ext (by simp[W,mul_add,mul_left_comm])
     (Prod.ext (by simp[W,mul_add,mul_left_comm]) (by simp[W,mul_add,mul_left_comm])))
 induction P using MvPolynomial.induction_on with
 | C _=>intro _ _ _;simp
 | add _ _ hp hq=>intro Z V hΩ;simp only[map_add];exact (hp Z V hΩ).add (hq Z V hΩ)
 | mul_X _ i hp =>
  intro Z V hΩ;simp only[ar,be];exact (hp Z V hΩ).mul (c i Z V hΩ)
open Complex MvPolynomial in
private lemma gt (P : U) {c : ℝ} (l : 0 < c) :
 ∃ M : ℝ,0 ≤ M∧∀ Z:ao,bO c Z->‖MvPolynomial.eval (fun i=>ae i Z) P‖ ≤ M := by
 induction P using MvPolynomial.induction_on with
 | C r=>exact⟨‖r‖,norm_nonneg r,fun _ _=>by simp⟩
 | add _ _ hp hq =>
  rcases hp with⟨A,hA,ha⟩;rcases hq with⟨zB,hB,hb⟩
  exact⟨A+zB,add_nonneg hA hB,fun Z h=>by
   rw[map_add];exact (norm_add_le _ _).trans (add_le_add (ha Z h) (hb Z h))⟩
 | mul_X _ i hp =>
  rcases hp with⟨A,hA,ha⟩
  obtain⟨zB,hB,hb⟩:=fN oeis_a097913_generators_unimodular.1.1
   (fun _=>(ce i).1) (fun _=>(ce i).2) 0 0 (mul_pos two_pos l)
  refine⟨A*zB,ah hA hB,fun Z h => ?_⟩;rw[map_mul,eval_X,norm_mul,j6]
  refine mul_le_mul (ha Z h) (hb _ ?_) (norm_nonneg _) hA
  simp only[bO,mul_im,re_ofNat,im_ofNat,zero_mul,add_zero]
  exact⟨by linarith only[h.1],by linarith only[h.2.1],by linear_combination 4*h.2.2⟩
private def j8 : ℤ ≃ Fin 2 × ℤ where
 toFun k:=(⟨(k % 2).toNat,by
  have:=Int.emod_nonneg k (by omega:(2:ℤ)≠0)
  have:=Int.emod_lt_of_pos k (by omega:(0:ℤ) < 2);omega⟩,k/2)
 invFun p:=2*p.2+p.1.1
 left_inv k := by
  dsimp only;rw[Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))];exact Int.mul_ediv_add_emod k 2
 right_inv:=fun⟨a,m⟩=>Prod.ext (Fin.ext (by dsimp;omega)) (by dsimp;omega)
open Complex Equiv in
private lemma dx (Z : ao) (hΩ : af Z) :
 (fun i : Fin 4 => ae i (Z.1 + 1, Z.2.1, Z.2.2)) =
  ![ae 0 Z, ae 1 Z, Complex.I * ae 2 Z, Complex.I * ae 3 Z] ∧
 (fun i : Fin 4 => ae i (Z.1, Z.2.1 + 1, Z.2.2)) =
  ![ae 0 Z, ae 1 Z, ae 2 Z, -ae 3 Z] ∧
 (fun i : Fin 4 => ae i (Z.2.2, Z.2.1, Z.1)) =
  ![ae 0 Z, ae 2 Z, ae 1 Z, ae 3 Z] ∧
 (fun i : Fin 4 => ae i (Z.1, -Z.2.1, Z.2.2)) = (fun i : Fin 4 => ae i Z) ∧
 (fun i : Fin 4 => ae i (Z.1 + 2 * Z.2.1 + Z.2.2, Z.2.1 + Z.2.2, Z.2.2)) =
  ![ae 0 Z, ae 1 Z, ae 3 Z, ae 2 Z] ∧
 (fun i : Fin 4 => ae i (-1 / Z.1, Z.2.1 / Z.1, Z.2.2 - Z.2.1 ^ 2 / Z.1)) =
  let c : ℂ:=(-Complex.I*Z.1)^(1/2:ℂ)*(Real.sqrt 2:ℂ)⁻¹
  ![c*(ae 0 Z+ae 2 Z),c*(ae 1 Z+ae 3 Z),c*(ae 0 Z-ae 2 Z),
   c*(ae 1 Z-ae 3 Z)] := by
 have z0:exp (B*I/2)=I:=by
  rw[show (B:ℂ)*I/2=(B/2:ℂ)*I by ring1,exp_mul_I]
  simp
 have M:∀ W:ao,(fun i=>ae i (W.1,-W.2.1,W.2.2))=fun i=>ae i W :=
  fun W=>funext fun i=>by
   let l:=(ce i).2
   let e:ℤ × ℤ ≃ ℤ × ℤ:=⟨fun m=>(m.1,-m.2-l.1),fun m=>(m.1,-m.2-l.1),fun⟨_,
    _⟩=>by ext<;>dsimp;omega,fun⟨_,_⟩=>by ext<;>dsimp;omega⟩
   unfold ae;rw[<-e.tsum_eq];refine aC fun⟨_,_⟩ => ?_
   simp only[aQ,e,coe_fn_mk,l,Int.cast_sub,Int.cast_neg,Int.cast_natCast];congr 1;ring1
 have o:∀ a:Fin 2 × Fin 2,(∑' m,aQ a (Z.1+1,Z.2.1,Z.2.2) m) =
  I^a.1.1*∑' m,aQ a Z m:=fun⟨a1,l⟩=>by
  rw[<-bZ];refine aC fun⟨m1,m2⟩ => ?_;rcases bD a1 with rfl|rfl
  · dsimp only[aQ];simp only[bw,pow_zero,one_mul,cz,zero_div,add_zero]
    conv_rhs=>rw[<-mul_one (exp _),<-bW (m1^2),<-exp_add]
    congr 1;push_cast;ring1
  · have hi:I=exp (B*I/2)*exp (2*B*I*((m1^2+m1:ℤ):ℂ)):=by
     rw[z0,bW,mul_one]
    dsimp only[aQ];simp only[aZ,pow_one,Nat.cast_one]
    conv_rhs=>enter [1];rw[hi]
    rw[<-exp_add,<-exp_add];congr 1;push_cast;ring1
 have z1:∀ a:Fin 2 × Fin 2,(∑' m,aQ a (Z.1,Z.2.1+1,Z.2.2) m) =
  (-1:ℂ)^(a.1.1*a.2.1)*∑' m,aQ a Z m:=fun⟨a1,l⟩=>by
  rw[<-bZ];refine aC fun⟨m1,m2⟩ => ?_
  have a5:(-1:ℂ)^(a1.1*l.1)=exp (((a1.1*l.1:ℕ):ℂ)*(B*I)) *
   exp (2*B*I*((2*m1*m2+l.1*m1+a1.1*m2:ℤ):ℂ)):=by
   rw[exp_nat_mul,exp_pi_mul_I,bW,mul_one]
  simp only[aQ,a5,<-exp_add];congr 1;push_cast;ring1
 have q:∀ a:Fin 2 × Fin 2,(∑' m,aQ a (Z.2.2,Z.2.1,Z.1) m)=∑' m,aQ (a.2,
  a.1) Z m:=fun a=>by
  rw[<-(prodComm ℤ ℤ).tsum_eq]
  exact aC fun⟨_,_⟩=>by dsimp only[aQ,prodComm_apply,Prod.swap];congr 1;ring1
 have r:∀ a:Fin 2 × Fin 2,(∑' m,aQ a (Z.1+2*Z.2.1+Z.2.2,Z.2.1+Z.2.2,Z.2.2) m) =
  ∑' m,aQ (a.1,⟨(a.1.1+a.2.1) % 2,by omega⟩) Z m:=fun⟨a1,l⟩=>by
  let s:ℤ:=((a1.1+l.1)/2:ℕ)
  let e:ℤ × ℤ ≃ ℤ × ℤ:=⟨fun m=>(m.1,m.2-m.1-s),fun m=>(m.1,m.2+m.1+s),fun⟨_,
   _⟩=>by ext<;>dsimp;omega,fun⟨_,_⟩=>by ext<;>dsimp;omega⟩
  rw[<-e.tsum_eq];refine aC fun⟨m1,m2⟩ => ?_
  have hu:(m2:ℂ)-s+(l.1:ℂ)/2=(m2:ℂ)+(((a1.1+l.1) % 2:ℕ):ℂ)/2-(a1.1:ℂ)/2:=by
   have:(2:ℂ)*(((a1.1+l.1)/2:ℕ):ℂ)+(((a1.1+l.1) % 2:ℕ):ℂ) =
    (a1.1:ℂ)+l.1:=by exact_mod_cast Nat.div_add_mod (a1.1+l.1) 2
   simp only[s,Int.cast_natCast];linear_combination -this/2
  simp only[aQ,e,coe_fn_mk,Int.cast_sub];congr 1
  rw[show (m2:ℂ)-m1-s+(l.1:ℂ)/2=((m2:ℂ)-s+(l.1:ℂ)/2)-m1 by ring1,hu];ring1
 have a6:ce 0=(0,0):=rfl;have a7:ce 1=(0,1):=rfl;have hi2:ce 2=(1,0):=rfl;have a8:ce 3=(1,1):=rfl
 refine⟨funext fun
   | 0=>(o (0,0)).trans (one_mul _) | 1=>(o (0,1)).trans (one_mul _)
   | 2=>(o (1,0)).trans (by dsimp only[aZ];rw[pow_one];rfl)
   | 3=>(o (1,1)).trans (by dsimp only[aZ];rw[pow_one];rfl),
  funext fun
   | 0=>(z1 (0,0)).trans (one_mul _) | 1=>(z1 (0,1)).trans (one_mul _)
   | 2=>(z1 (1,0)).trans (one_mul _)
   | 3=>(z1 (1,1)).trans (by dsimp only[aZ];rw[pow_one,neg_one_mul];rfl),
  funext fun | 0=>q (0,0) | 1=>q (0,1) | 2=>q (1,0) | 3=>q (1,1),
  M Z,
  funext fun | 0=>r (0,0) | 1=>r (0,1) | 2=>r (1,0) | 3=>r (1,1),?_⟩
 have hJ:∀ (l:Fin 2) {W:ao},af W ->(∑' m,aQ (0,l) (-1/W.1,W.2.1/W.1,W.2.2-W.2.1^2/W.1) m) =
  (-I*W.1)^(1/2:ℂ)*(Real.sqrt 2:ℂ)⁻¹ *
   ((∑' m,aQ (0,l) W m)+∑' m,aQ (1,l) W m):=fun l {W} hW=>by
  have b8:W.1≠0:=fun h=>hW.1.ne' (by simp[h]);have N:=(eC (0,l) hW).prod_symm
  have P:=(eC (1,l) hW).prod_symm
  let W':ao:=(-1/W.1,W.2.1/W.1,W.2.2-W.2.1^2/W.1)
  have a9:=(eC (0,l) (Z:=W') (kK hW)).prod_symm
  change (∑' m,aQ (0,l) W' m)=_
  rw[<-(prodComm ℤ ℤ).tsum_eq (aQ (0,l) W'),<-(prodComm ℤ ℤ).tsum_eq (aQ (0,l) W),
   <-(prodComm ℤ ℤ).tsum_eq (aQ (1,l) W)]
  simp only[prodComm_apply]
  rw[a9.tsum_prod,N.tsum_prod,P.tsum_prod,<-Summable.tsum_add N.prod P.prod,<-bZ]
  dsimp only[Prod.swap]
  let a:ℂ:=-I*W.1/2;have v:0<a.re:=by simp[a,div_eq_mul_inv,hW.1]
  let c:ℂ:=(-I*W.1)^(1/2:ℂ)*(Real.sqrt 2:ℂ)⁻¹
  have Q:a^(1/2:ℂ)=c:=by
   have bd:(a^(1/2:ℂ))^2=c^2:=by simp only[c,a,mul_pow,<-cpow_nat_mul,eo];norm_num;ring1
   have ab:∀ {z:ℂ},0<z.re->0<(z^(1/2:ℂ)).re:=fun {z} hz=>by
    rw[cpow_def_of_ne_zero fun h=>by simp[h] at hz,exp_re]
    refine mul_pos (bb _) (Real.cos_pos_of_mem_Ioo ?_)
    rw[show (z.log*(1/2:ℂ)).im=z.arg/2 by simp[log_im,div_eq_mul_inv]]
    exact⟨by linarith[neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz),aS],
     by linarith[arg_lt_pi_div_two_iff.mpr (Or.inl hz),aS]⟩
   have b9:0<c.re:=by
    rw[show c=(-I*W.1)^(1/2:ℂ)*(((Real.sqrt 2)⁻¹ : ℝ):ℂ) by simp[c],mul_re,ofReal_re,ofReal_im,
     mul_zero,sub_zero]
    exact mul_pos (ab (by simp[hW.1])) (inv_pos.mpr (Real.sqrt_pos.mpr two_pos))
   exact (sq_eq_sq_iff_eq_or_eq_neg.mp bd).resolve_right fun h=>by
    linarith[ab v,show (a^(1/2:ℂ)).re = -c.re by rw[h,neg_re]]
  have hcn:c≠0:=Q▸kP (fun h=>by simp only[h,zero_re,lt_self_iff_false] at v) _
  refine aC fun m2 => ?_
  let J:ℂ:=(m2:ℂ)+(l.1:ℂ)/2
  have b0:Summable fun k:ℤ=>exp (-B*a*(k:ℂ)^2+2*B*I*(k:ℂ)*(W.2.1*J)) :=
   c_ (eA (half_pos (mul_pos aS hW.1))
    (2*B*‖W.2.1*J‖)) fun k=>by
    rw[norm_exp];apply bq;rw[add_re]
    have h1:(-(B:ℂ)*a*(k:ℂ)^2).re = -(B*W.1.im/2)*(k:ℝ)^2:=by
     rw[show -(B:ℂ)*a*(k:ℂ)^2=((B*(k:ℝ)^2/2:ℝ):ℂ)*(I*W.1) by
       simp only[a];push_cast;ring1,
      mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero];simp;ring1
    have h2:(2*(B:ℂ)*I*(k:ℂ)*(W.2.1*J)).re ≤
     2*B*‖W.2.1*J‖ * |(k:ℝ)| := (re_le_norm _).trans (by
     simp only[norm_mul,norm_ofNat,norm_real,norm_I,mul_one,Real.norm_eq_abs,
      abs_of_pos aS,<-ofReal_intCast]
     exact le_of_eq (by ring1))
    linarith
  have b1:(∑' m1,aQ (0,l) W (m1,m2))+(∑' m1,aQ (1,l) W (m1,m2)) =
   exp (2*B*I*(J^2*W.2.2))*∑' k:ℤ,
    exp (-B*a*(k:ℂ)^2+2*B*I*(k:ℂ)*(W.2.1*J)):=by
   have am:=j8.symm.summable_iff.mpr b0;rw[Function.comp_def] at am
   conv_rhs=>rw[<-j8.symm.tsum_eq,am.tsum_prod,tsum_fintype,Fin.sum_univ_two]
   rw[mul_add,<-bZ,<-bZ]
   congr 1<;>exact aC fun m1=>by
    simp only[aQ,j8,coe_fn_symm_mk,bw,aZ,<-exp_add,J,a];congr 1;push_cast;ring1
  have A:a≠0:=fun h=>v.ne' (by simp[h])
  have b2:W.1=2*I*a:=by simp only[a];linear_combination W.1*I_sq
  rw[b1,kT v,Q,show (-I*W.1)^(1/2:ℂ)*(Real.sqrt 2:ℂ)⁻¹=c from rfl,mul_left_comm (exp _),
   <-mul_assoc,mul_inv_cancel₀ hcn,one_mul,<-bZ]
  refine aC fun k => ?_;simp only[aQ,bw,cz,zero_div,add_zero,<-exp_add,W']
  have b3:2*I*a≠0:=mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) A
  have hi2 (z:ℂ):z/(2*I*a) = -I*z/2/a:=(eq_div_iff A).mpr (mul_right_cancel₀
   (mul_ne_zero two_ne_zero I_ne_zero) (by
    rw[show z/(2*I*a)*a*(2*I)=z/(2*I*a)*(2*I*a) by ring1,div_mul_cancel₀ _ b3]
    linear_combination z*I_sq))
  have b4 (z:ℂ):z/a*a=z:=div_mul_cancel₀ z A
  rw[b2,hi2 (-1),hi2 W.2.1,hi2 (W.2.1^2)];congr 1;apply mul_right_cancel₀ A
  simp only[add_mul,sub_mul,mul_add,mul_sub,neg_mul,<-mul_div_assoc,div_mul_eq_mul_div,b4]
  linear_combination (B:ℂ)*((k:ℂ)-W.2.1*J)^2*I_sq
 let Ω':ao:=(-1/Z.1,Z.2.1/Z.1,Z.2.2-Z.2.1^2/Z.1)
 have H:Z.1≠0:=fun h=>hΩ.1.ne' (by simp[h])
 have b5:(-1 / Ω'.1,Ω'.2.1 / Ω'.1,Ω'.2.2 - Ω'.2.1^2 / Ω'.1)=(Z.1,-Z.2.1,Z.2.2):=by
  have a0:-1/Z.1≠0:=div_ne_zero (by norm_num1) H
  have e1:-1/(-1/Z.1)=Z.1:=(div_eq_iff a0).mpr (by rw[mul_comm,div_mul_cancel₀ _ H])
  have e2:Z.2.1/Z.1/(-1/Z.1) = -Z.2.1:=(div_eq_iff a0).mpr (by
   rw[neg_mul_comm,neg_div,neg_neg,mul_one_div])
  exact Prod.ext e1 (Prod.ext e2 (by dsimp only[Ω'];rw[sq (_/_),mul_div_assoc,e2];ring1))
 have b6:(-I * Ω'.1)^(1/2:ℂ)=((-I*Z.1)^(1/2:ℂ))⁻¹ := by
  rw[show -I * Ω'.1=(-I*Z.1)⁻¹ from eq_inv_of_mul_eq_one_left (by
   dsimp only[Ω'];rw[mul_div_assoc',mul_neg_one,neg_neg,<-mul_assoc,mul_right_comm,
    div_mul_cancel₀ _ H]
   linear_combination -I_sq),inv_cpow _ _ (kQ (by simp[hΩ.1]))]
 let p:=(-I*Z.1)^(1/2:ℂ);let s:ℂ:=(Real.sqrt 2:ℂ)⁻¹
 have b7:p≠0:=kP (by simp[H]) _
 have hcn:2*p*s*(p⁻¹*s)=1:=by
  rw[show 2*p*s*(p⁻¹*s)=(p*p⁻¹)*(2*s^2) by ring1,mul_inv_cancel₀ b7,eo];norm_num1
 have hm:∀ (j k:Fin 4) (l:Fin 2),ce j=(0,l)->ce k=(1,l) ->ae j Ω'=p*s*(ae j Z+ae k Z) ∧
  ae k Ω'=p*s*(ae j Z-ae k Z):=fun j k l hj hk=>by
  have ha:ae j Ω'=p*s*(ae j Z+ae k Z):=by simpa only[ae,hj,hk] using hJ l hΩ
  have hb:ae j Z=p⁻¹*s*(ae j Ω'+ae k Ω'):=(congrFun (M Z) j).symm.trans (by
    have h:=hJ l (W := Ω') (kK hΩ);rw[b5,b6] at h
    simpa only[ae,hj,hk] using h)
  have hc:=Y (2*p*s * ·) hb;rw[<-mul_assoc,hcn,one_mul,ha] at hc;exact⟨ha,by linear_combination -hc⟩
 have a3:=hm 0 2 0 a6 hi2;have a4:=hm 1 3 1 a7 a8
 exact funext fun | 0=>a3.1 | 1=>a4.1 | 2=>a3.2 | 3=>a4.2
open Complex in
private noncomputable def j9 (a b : Fin 2 × Fin 2) (Z : ao) (m : ℤ × ℤ) : ℂ :=
 let u1:ℂ:=(m.1:ℂ)+(a.1.1:ℂ)/2;let u2:ℂ:=(m.2:ℂ)+(a.2.1:ℂ)/2
 exp (B*I*(u1^2*Z.1+2*u1*u2*Z.2.1+u2^2*Z.2.2) +
  B*I*((b.1.1:ℂ)*m.1+(b.2.1:ℂ)*m.2))
private noncomputable def jA (a b : Fin 2 × Fin 2) (Z : ao) : ℂ:=∑' m,j9 a b Z m
open Complex in
private lemma jB (a b : Fin 2 × Fin 2) {Z : ao} (hΩ : af Z) :
 Summable (j9 a b Z) := by
 have c:=j4.summable_iff.mpr (dU oeis_a097913_generators_unimodular.1.1
  (fun _=>a.1) (fun _=>a.2) (fun _=>b.1) (fun _=>b.2) hΩ)
 refine (c.mul_right (exp (-B*I/2*((a.1.1:ℂ)*b.1.1+(a.2.1:ℂ)*b.2.1)))).congr
  fun⟨m1,m2⟩ => ?_
 simp only[Function.comp_apply,j4,Equiv.coe_fn_mk,bH,j9,bk,aL,ax,dotProduct,Matrix.mulVec,gramZ,
  Fin.sum_univ_one,Matrix.map_apply,Int.cast_one,one_mul,<-exp_add];congr 1;ring1
open Complex MvPolynomial in
private lemma jC (a b : Fin 2 × Fin 2) {Z : ao} (hΩ : af Z) :
 jA a b Z ^ 2 = eval (fun i => ae i Z) (au a b) := by
 have A:=jB a b hΩ
 let l:ℤ × ℤ ≃ Fin 2 × ℤ × ℤ:=⟨fun mn=>let r:=j8 (mn.1+mn.2);(r.1,r.2,(mn.1-mn.2-r.1.1)/2),
   fun c=>(c.2.1+c.2.2+c.1.1,c.2.1-c.2.2),
   fun⟨m,n⟩=>by
    have hm:((j8 (m+n)).1.1:ℤ)=(m+n) % 2:=Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
    have hd:(j8 (m+n)).2=(m+n)/2:=rfl
    ext<;>dsimp only<;>rw[hm,hd]<;>omega,
   fun⟨c,r,s⟩=>by
    have hr:j8 (r+s+c.1+(r-s))=(c,r):=by
     rw[show r+s+(c.1:ℤ)+(r-s)=2*r+c.1 by ring1];exact j8.right_inv (c,r)
    dsimp only;rw[hr];ext<;>dsimp only;omega⟩
 let o:(ℤ × ℤ) × (ℤ × ℤ) ≃ (Fin 2 × Fin 2) × (ℤ × ℤ) × (ℤ × ℤ) :=
  ⟨fun pq=>let J:=l (pq.1.1,pq.2.1);let z2:=l (pq.1.2,pq.2.2)
   ((J.1,z2.1),(J.2.1,z2.2.1),(J.2.2,z2.2.2)),
   fun t=>let P:=l.symm (t.1.1,t.2.1.1,t.2.2.1)
    let Q:=l.symm (t.1.2,t.2.1.2,t.2.2.2);((P.1,Q.1),(P.2,Q.2)),
   fun⟨⟨m1,m2⟩,⟨n1,n2⟩⟩=>by dsimp only;rw[l.symm_apply_apply (m1,n1),l.symm_apply_apply (m2,n2)],
   fun⟨⟨c1,c2⟩,⟨r1,r2⟩,⟨s1,s2⟩⟩=>by
    dsimp only;rw[l.apply_symm_apply (c1,r1,s1),l.apply_symm_apply (c2,r2,s2)]⟩
 have q:Summable (fun t=>j9 a b Z (o.symm t).1*j9 a b Z (o.symm t).2) :=
  (o.symm.summable_iff (f:=fun pq:(ℤ × ℤ) × (ℤ × ℤ) =>
   j9 a b Z pq.1*j9 a b Z pq.2)).mpr (Summable.of_norm
   ((A.norm.mul_of_nonneg A.norm (fun _=>norm_nonneg _)
    (fun _=>norm_nonneg _)).congr fun _=>(norm_mul _ _).symm))
 rw[sq,jA,tsum_mul_tsum_of_summable_norm A.norm A.norm,<-o.symm.tsum_eq,
  q.tsum_prod' q.prod_factor,tsum_fintype,au,map_sum]
 refine ag rfl fun c _ => ?_;simp only[ar,aA,be,mul_assoc]
 have z0:∀ (x y:Fin 2) (r:ℤ),(r:ℂ)+((x.1+y.1)/2:ℕ)+(((x.1+y.1) % 2:ℕ):ℂ)/2 =
  r+((x.1:ℂ)+y.1)/2:=fun x y r=>by
  have:(2:ℂ)*((x.1+y.1)/2:ℕ)+((x.1+y.1) % 2:ℕ)=(x.1:ℂ)+y.1:=by
   exact_mod_cast Nat.div_add_mod (x.1+y.1) 2
  linear_combination this/2
 have v:∀ d:Fin 2 × Fin 2,ce (fh d)=d:=fun | (0,0) | (0,1) | (1,0) | (1,1)=>rfl
 let H:ℤ × ℤ ≃ ℤ × ℤ:=⟨fun r=>(r.1+((a.1.1+c.1.1)/2:ℕ),r.2+((a.2.1+c.2.1)/2:ℕ)),
   fun r=>(r.1-((a.1.1+c.1.1)/2:ℕ),r.2-((a.2.1+c.2.1)/2:ℕ)),
   fun⟨_,_⟩=>by simp,fun⟨_,_⟩=>by simp⟩
 have ht:∀ rs:(ℤ × ℤ) × (ℤ × ℤ),j9 a b Z (o.symm (c,rs)).1*j9 a b Z (o.symm (c,rs)).2 =
  (-1:ℂ)^(b.1.1*c.1.1+b.2.1*c.2.1) *
   (aQ (eT a c) Z (H rs.1)*aQ c Z rs.2):=fun⟨⟨r1,r2⟩,⟨s1,s2⟩⟩=>by
  have M:(-1:ℂ)^(b.1.1*c.1.1+b.2.1*c.2.1)=exp (B*I*((b.1.1:ℂ)*(2*r1+c.1.1:ℤ) +
    (b.2.1:ℂ)*(2*r2+c.2.1:ℤ))):=by
   rw[<-exp_pi_mul_I,<-exp_nat_mul,<-one_mul (exp _),<-bW (b.1.1*r1+b.2.1*r2),
    <-exp_add];congr 1;push_cast;ring1
  simp only[j9,o,l,H,Equiv.coe_fn_symm_mk,Equiv.coe_fn_mk,aQ,eT,Int.cast_add,
   Int.cast_natCast,z0,M,<-exp_add];congr 1;push_cast;ring1
 simp_rw[ht,bZ];congr 1;have N:=H.summable_iff.mpr (eC (eT a c) hΩ)
 rw[ae,ae,v,v,<-H.tsum_eq];exact (tsum_mul_tsum_of_summable_norm N.norm (eC c hΩ).norm).symm
private lemma eD {Z : ao} (hΩ : af Z) :
 aw gramZ Z ^ 2 = MvPolynomial.eval (fun i => ae i Z) ac := by
 have c:aw gramZ Z=jA (0,0) (0,0) Z:=by
  rw[aw,jA,<-j4.tsum_eq]
  exact aC fun⟨_,_⟩=>by simp[j4,j9,dotProduct,Matrix.mulVec,gramZ,sq,mul_assoc]
 rw[c,jC (0,0) (0,0) hΩ,(dc _).2.1,ac,cW.1]
open Matrix in
private lemma jD (M : ℕ) : aR (1:Matrix (Fin M) (Fin M) ℤ):=⟨isSymm_one,by
  rw[show (1:Matrix (Fin M) (Fin M) ℤ).map (Int.cast:ℤ->ℝ)=1 by
   ext i j;simp[one_apply,apply_ite (Int.cast:ℤ->ℝ)]]
  exact PosDef.of_dotProduct_mulVec_pos isHermitian_one fun x hx=>by
   obtain⟨i,hi⟩:=Function.ne_iff.mp hx
   simp only[one_mulVec,dotProduct,star_trivial,<-sq]
   exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _=>sq_nonneg (x j)) (Finset.mem_univ i)),det_one⟩
open Complex Finset MvPolynomial Equiv in
private lemma fS (k : ℕ) (c : 2 ≤ k) (l : Even k) {Z : ao} (hΩ : af Z) :
 aw (bV k) Z = MvPolynomial.eval (fun i => ae i Z) (dv k) := by
 let H:Fin (2*k):=⟨0,by omega⟩;let A:Fin (2*k):=⟨2*k-1,by omega⟩
 have a0:H≠A:=fun h=>by have:=Y Fin.val h;change 0=2*k-1 at this;omega
 let o:Finset (Fin (2*k)):=(univ.erase A).erase H
 have N:∀ r:Fin (2*k),r∈o↔r.1≠0∧r.1+1≠2*k:=fun r=>by
  have:=r.2;simp only[o,mem_erase,mem_univ,and_true,ne_eq,bS,H,A];omega
 have z1:∀ g:Fin (2*k)->ℤ,∑ j,g j=g H+g A+∑ r∈o,g r:=fun g=>by
  rw[<-add_sum_erase _ g (mem_univ A),<-add_sum_erase _ g (mem_erase.mpr ⟨a0,mem_univ H⟩)];ring1
 have a3:(o.card:ℤ)=2*k-2:=by
  have:o.card=2*k-2:=by
   simp only[o,card_erase_of_mem (mem_erase.mpr ⟨a0,mem_univ _⟩),card_erase_of_mem (mem_univ _),
    card_univ,c9];omega
  rw[this];omega
 let z2:={am:Fin 2 × (Fin (2*k)->ℤ) // Even (∑ j,am.2 j)}
 let J:(Fin (2*k)->ℤ)->z2:=fun v=>let p:=j8 (v A)
  ⟨(p.1,fun j=>if j.1=0 then 2*v H+p.2+∑ r∈o,v r
   else if j.1+1=2*k then p.2 else v j+p.2),by
   rw[z1];dsimp only
   have hmr:(∑ r∈o,if r.1=0 then 2*v H+p.2+∑ x∈o,v x
    else if r.1+1=2*k then p.2 else v r+p.2)=∑ r∈o,(v r+p.2) :=
    ag rfl fun r hr=>by rw[ad ((N r).mp hr).1,ad ((N r).mp hr).2]
   rw[ai (rfl:H.1=0),ad (show A.1≠0 by change 2*k-1≠0;omega),
    ai (show A.1+1=2*k by change 2*k-1+1=2*k;omega),hmr,
    sum_add_distrib,sum_const,nsmul_eq_mul,a3]
   exact⟨v H+∑ r∈o,v r+k*p.2,by ring1⟩⟩
 have z3:A.1≠0:=by change 2*k-1≠0;omega
 have z4:A.1+1=2*k:=by change 2*k-1+1=2*k;omega
 let r0:(Fin (2*k)->ℤ)->ℤ:=fun m=>m H-m A-∑ r∈o,(m r-m A)
 let P:z2 ≃ (Fin (2*k)->ℤ):=⟨fun⟨⟨a,m⟩,_⟩ i=>if i.1=0 then r0 m/2
   else if i.1+1=2*k then 2*m A+a.1 else m i-m A,J,
   fun⟨⟨a,m⟩,hmv⟩=>by
    apply Subtype.ext;dsimp only[J]
    obtain⟨t,ht⟩:Even (r0 m):=by
     rcases hmv with⟨S,hS⟩;rw[z1] at hS;simp only[r0,sum_sub_distrib,sum_const,nsmul_eq_mul,a3]
     exact⟨S-∑ r∈o,m r+(k-2)*m A,by linarith⟩
    have a6:2*(r0 m/2)=r0 m:=by rw[ht];omega
    rw[ad z3,ai z4,show j8 (2*m A+a.1)=(a,m A) from j8.right_inv (a,m A),ai (rfl:H.1=0)]
    refine Prod.ext rfl (funext fun j => ?_);dsimp only
    rw[show (∑ r∈o,if r.1=0 then r0 m/2 else if r.1+1=2*k then 2*m A+a.1
     else m r-m A)=∑ r∈o,(m r-m A) from ag rfl fun r hr=>by
      rw[ad ((N r).mp hr).1,ad ((N r).mp hr).2]]
    split_ifs with h0 Q
    · rw[a6,show j=H from Fin.ext h0];simp only[r0];ring1
    · exact (Y m (Fin.ext (by change j.1=2*k-1;omega))).symm
    · ring1,
   fun v=>funext fun i=>by
    dsimp only[J,r0];set q:=(j8 (v A)).2;simp only[ad z3,ai z4]
    by_cases h0:i.1=0
    · have hmr:(∑ r∈o,((if r.1=0 then 2*v H+q+∑ x∈o,v x
       else if r.1+1=2*k then q else v r+q)-q))=∑ r∈o,v r :=
       ag rfl fun r hr=>by rw[ad ((N r).mp hr).1,ad ((N r).mp hr).2,add_sub_cancel_right]
      rw[ai h0,ai (rfl:H.1=0),hmr,show 2*v H+q+(∑ r∈o,v r)-q-∑ r∈o,
       v r=2*v H by ring1,
       Int.mul_ediv_cancel_left _ (by omega),show i=H from Fin.ext h0]
    · rw[ad h0];by_cases Q:i.1+1=2*k
      · rw[ai Q]
        exact (j8.symm_apply_apply (v A)).trans
         (Y v (Fin.ext (by change 2*k-1=i.1;omega)))
      · rw[ad Q,ad h0,ad Q,add_sub_cancel_right]⟩
 have a7:∀ (v:Fin (2*k)->ℤ) (j:Fin (2*k)),
  (bG k).transpose.mulVec (fun i=>(v i:ℝ)) j =
   ((J v).1.2 j:ℝ)+((J v).1.1.1:ℝ)/2:=fun v j=>by
  have hp:(v A:ℝ)=2*((j8 (v A)).2:ℝ)+(j8 (v A)).1.1:=by exact_mod_cast (j8.left_inv (v A)).symm
  simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,J]
  rw[<-add_sum_erase _ _ (mem_univ A),<-add_sum_erase _ _ (mem_erase.mpr ⟨a0,mem_univ H⟩)]
  change bG k A j*v A+(bG k H j*v H+∑ r∈o,bG k r j*v r)=_
  simp only[bG,H,A,show 2*k-1≠0 by omega,show 2*k-1+1=2*k by omega,if_true,if_false,hp]
  by_cases h0:j.1=0
  · rw[ai h0,ai h0,ag rfl (g:=fun r=>(v r:ℝ)) fun r hr=>by
     simp[((N r).mp hr).1,((N r).mp hr).2,h0]];push_cast;ring1
  · by_cases Q:j.1+1=2*k
    · rw[ad h0,ad h0,ai Q,sum_eq_zero fun r hr=>by
       simp[((N r).mp hr).1,((N r).mp hr).2,h0,show j≠r from fun e=>((N r).mp hr).2 (e▸Q)]];ring1
    · rw[ad h0,ad h0,ad Q,sum_eq_single j
       (fun r hr b3=>by simp[((N r).mp hr).1,((N r).mp hr).2,h0,b3.symm])
       (fun h=>absurd ((N j).mpr ⟨h0,Q⟩) h)]
      simp only[h0,Q,if_false,if_true,false_or,one_mul];push_cast;ring1
 have z5:∀ x y:z2,((dotProduct (P x) ((bV k).mulVec (P y)):ℤ):ℂ) =
  ∑ j,((x.1.2 j:ℂ)+(x.1.1.1:ℂ)/2)*((y.1.2 j:ℂ)+(y.1.1.1:ℂ)/2):=by
  intro x y
  have hR:((dotProduct (P x) ((bV k).mulVec (P y)):ℤ):ℝ) =
   ∑ j,((x.1.2 j:ℝ)+(x.1.1.1:ℝ)/2)*((y.1.2 j:ℝ)+(y.1.1.1:ℝ)/2):=by
   rw[show ((dotProduct (P x) ((bV k).mulVec (P y)):ℤ):ℝ) =
    dotProduct (fun i=>(P x i:ℝ)) (((bV k).map (Int.cast:ℤ->ℝ)).mulVec
     fun i=>(P y i:ℝ)) by simp[dotProduct,Matrix.mulVec],
    <-gj k c l,<-Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    <-Matrix.mulVec_transpose,dotProduct]
   simp_rw[a7,show J (P x)=x from P.left_inv x,show J (P y)=y from P.left_inv y]
  simpa only[ofReal_sum,ofReal_mul,ofReal_add,ofReal_intCast,ofReal_div,ofReal_natCast,
   ofReal_ofNat,ofReal_intCast] using Y (fun z:ℝ=>(z:ℂ)) hR
 have z6:∀ (M:ℕ) {g:ℤ × ℤ->ℂ},Summable g ->
  HasSum (fun p:(Fin M->ℤ) × (Fin M->ℤ)=>∏ j,g (p.1 j,p.2 j)) ((∑' m,g m)^M) :=
  fun M {g} hg=>by
   induction M with
   | zero =>
    rw[pow_zero];simpa using hasSum_single (f:=fun p:(Fin 0->ℤ) × (Fin 0->ℤ) =>
     ∏ j,g (p.1 j,p.2 j)) (0,0) fun p hp=>absurd (Subsingleton.elim _ _) hp
   | succ r ih =>
    let ef:(ℤ × ℤ) × ((Fin r->ℤ) × (Fin r->ℤ)) ≃
     (Fin (r+1)->ℤ) × (Fin (r+1)->ℤ) :=
     ⟨fun q=>(Fin.cons q.1.1 q.2.1,Fin.cons q.1.2 q.2.2),fun p=>((p.1 0,p.2 0),(Fin.tail p.1,
      Fin.tail p.2)),
      fun⟨⟨_,_⟩,⟨_,_⟩⟩=>by simp,
      fun⟨_,_⟩=>Prod.ext (Fin.cons_self_tail _) (Fin.cons_self_tail _)⟩
    have hs:Summable fun q:(ℤ × ℤ) × ((Fin r->ℤ) × (Fin r->ℤ)) =>
     g q.1*∏ j,g (q.2.1 j,q.2.2 j):=Summable.of_norm
     ((hg.norm.mul_of_nonneg ih.summable.norm (fun _=>norm_nonneg _)
      (fun _=>norm_nonneg _)).congr fun _=>(norm_mul _ _).symm)
    rw[pow_succ',<-ih.tsum_eq,tsum_mul_tsum_of_summable_norm hg.norm ih.summable.norm,
     <-ef.hasSum_iff]
    exact hs.hasSum.congr_fun fun⟨_,_⟩=>by simp[ef,Fin.prod_univ_succ]
 have z7:∀ ab:(Fin 2 × Fin 2) × (Fin 2 × Fin 2),
  er ab=false->jA ab.1 ab.2 Z=0:=fun⟨⟨a1,a2⟩,⟨b1,b2⟩⟩ ho=>by
  let en:ℤ × ℤ ≃ ℤ × ℤ:=⟨fun m=>(-m.1-a1.1,-m.2-a2.1),fun m=>(-m.1-a1.1,-m.2-a2.1),fun⟨_,
   _⟩=>by ext<;>dsimp<;>omega,fun⟨_,_⟩=>by ext<;>dsimp<;>omega⟩
  have Q:jA (a1,a2) (b1,b2) Z = -1*jA (a1,a2) (b1,b2) Z:=by
   conv_lhs=>rw[jA,<-en.tsum_eq]
   rw[jA,<-bZ];refine aC fun⟨m1,m2⟩ => ?_
   have hm:(a1.1*b1.1+a2.1*b2.1) % 2=1:=by simp only[er,beq_eq_false_iff_ne] at ho;omega
   have h1:(-1:ℂ)=exp (-(B*I)*((a1.1*b1.1+a2.1*b2.1:ℕ):ℂ)):=by
    rw[mul_comm,exp_nat_mul,exp_neg,show exp (B*I) = -1 from exp_pi_mul_I,inv_neg,inv_one,
     (Nat.odd_iff.mpr hm).neg_one_pow]
   simp only[j9,en,coe_fn_mk,h1]
   rw[<-mul_one (exp (-(B*I)*_)),<-bW (-(b1.1*m1+b2.1*m2)),<-exp_add,<-exp_add]
   congr 1;push_cast;ring1
  linear_combination Q/2
 rw[dv,map_mul,eval_C,map_sum,
  ag rfl fun ab _=>by rw[map_pow,<-jC ab.1 ab.2 hΩ,<-pow_mul],
  sum_subset (subset_univ _) fun ab _ h=>by
   simp only[bn,mem_filter,mem_univ,true_and,Bool.not_eq_true] at h
   rw[z7 ab h,zero_pow (by omega)],Fintype.sum_prod_type,mul_sum]
 let Gf:(Fin 2 × Fin 2) × ((Fin (2*k)->ℤ) × (Fin (2*k)->ℤ))->ℂ:=fun t =>
  exp (B*I*((∑ j,((t.2.1 j:ℂ)+(t.1.1.1:ℂ)/2)^2)*Z.1 +
   2*(∑ j,((t.2.1 j:ℂ)+(t.1.1.1:ℂ)/2)*((t.2.2 j:ℂ)+(t.1.2.1:ℂ)/2))*Z.2.1 +
   (∑ j,((t.2.2 j:ℂ)+(t.1.2.1:ℂ)/2)^2)*Z.2.2))
 let Ff:(Fin 2 × Fin 2) × ((Fin (2*k)->ℤ) × (Fin (2*k)->ℤ))->ℂ:=fun t =>
  if Even (∑ j,t.2.1 j)∧Even (∑ j,t.2.2 j) then Gf t else 0
 have a8:∀ a:Fin 2 × Fin 2,Summable fun m=>‖Gf (a,m)‖ := fun a =>
  (dU (jD (2*k)) (fun _=>a.1) (fun _=>a.2) 0 0 hΩ).norm.congr
   fun⟨m1,m2⟩=>by
    have a9:(1:Matrix (Fin (2*k)) (Fin (2*k)) ℤ).map (Int.cast:ℤ->ℂ)=1:=by
     ext i j;simp[Matrix.one_apply,apply_ite (Int.cast:ℤ->ℂ)]
    simp only[Gf,bH,bk,Pi.zero_apply,bw,cz,zero_div,aL,ax,a9,Matrix.one_mulVec,dotProduct,mul_zero,
     sum_const_zero,add_zero,sq]
 have z8:∀ s:ℤ,(1:ℂ)+exp (B*I*s)=if Even s then 2 else 0:=fun s=>by
  by_cases hs:Even s
  · rw[ai hs,kZ hs];norm_num1
  · rcases Int.not_even_iff_odd.mp hs with⟨q,rfl⟩
    rw[ad hs,show (B:ℂ)*I*(2*q+1:ℤ)=2*B*I*q+B*I by push_cast;ring1,exp_add,
     bW,one_mul,exp_pi_mul_I];simp
 have bd:∀ a:Fin 2 × Fin 2,(1/4:ℂ)*(∑ b:Fin 2 × Fin 2,jA a b Z^(2*k))=∑' m,Ff (a,
  m):=fun a=>by
  simp only[jA];rw[<-((hasSum_sum fun b (_:b∈univ)=>z6 (2*k) (jB a b hΩ)).mul_left (1/4:ℂ)).tsum_eq]
  refine aC fun⟨m1,m2⟩ => ?_
  have b0:∀ b:Fin 2 × Fin 2,(∏ j,j9 a b Z (m1 j,m2 j))=Gf (a,(m1,m2)) *
   (exp (B*I*((b.1.1:ℂ)*(∑ j,m1 j:ℤ))) *
    exp (B*I*((b.2.1:ℂ)*(∑ j,m2 j:ℤ)))):=fun b=>by
   simp only[j9,Gf,<-exp_sum,<-exp_add];congr 1
   simp only[Int.cast_sum,mul_add,sum_mul,mul_sum,<-sum_add_distrib];exact ag rfl fun _ _=>by ring1
  simp only[b0,Fintype.sum_prod_type,<-mul_sum,<-sum_mul,Fin.sum_univ_two,bw,aZ,cz,Nat.cast_one,
   zero_mul,mul_zero,one_mul,exp_zero,z8,Ff]
  by_cases h1:Even (∑ j,m1 j)<;>by_cases h2:Even (∑ j,m2 j) <;>
   [rw[ai h1,ai h2,ai ⟨h1,h2⟩];
    rw[ai h1,ad h2,ad fun h=>h2 h.2];
    rw[ad h1,ai h2,ad fun h=>h1 h.1];
    rw[ad h1,ad h2,ad fun h=>h1 h.1]]<;>ring1
 simp_rw[bd]
 have a4:Summable Ff:=Summable.of_norm ((summable_prod_of_nonneg fun _=>norm_nonneg _).mpr
  ⟨fun a=>Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
   (fun m=>by dsimp only[Ff];split_ifs;exacts[le_rfl,norm_zero.trans_le (norm_nonneg _)])
   (a8 a),(hasSum_fintype _).summable⟩)
 let a5:z2 × z2->(Fin 2 × Fin 2) × ((Fin (2*k)->ℤ) × (Fin (2*k)->ℤ)) :=
  fun pq=>((pq.1.1.1,pq.2.1.1),(pq.1.1.2,pq.2.1.2))
 have z9:Function.Injective a5:=fun⟨⟨⟨_,_⟩,_⟩,⟨⟨_,_⟩,_⟩⟩ ⟨⟨⟨_,_⟩,_⟩,⟨⟨_,_⟩,_⟩⟩ h=>by
  simp only[a5,cn] at h;rcases h with⟨⟨rfl,rfl⟩,rfl,rfl⟩;rfl
 rw[<-tsum_fintype (L:=SummationFilter.unconditional _),<-a4.tsum_prod' a4.prod_factor,
  <-z9.tsum_eq fun t ht=>by
   simp only[Function.mem_support,Ff,ne_eq,ite_eq_right_iff,Classical.not_imp] at ht
   exact⟨(⟨(t.1.1,t.2.1),ht.1.1⟩,⟨(t.1.2,t.2.2),ht.1.2⟩),rfl⟩,
  aw,<-(prodCongr P P).tsum_eq]
 refine aC fun⟨p,q⟩ => ?_;symm;change Ff ((p.1.1,q.1.1),(p.1.2,q.1.2))=_
 simp only[Ff,ai (And.intro p.2 q.2),Gf,Equiv.prodCongr_apply,Prod.map_apply,z5,sq]
private noncomputable def bI (z2 : ℂ) : ℂ :=
 ∑' m:ℤ,Complex.exp (2*B*Complex.I*((m:ℂ)^2*z2))
private noncomputable def cq (z2 : ℂ) : ℂ :=
 ∑' m:ℤ,Complex.exp (2*B*Complex.I*(((m:ℂ)+1/2)^2*z2))
private lemma jE (a : Fin 2) {y : ℝ} (hy : 0 < y) :
 Summable fun m : ℤ=>aa (-2*B*y*((m:ℝ)+(a.1:ℝ)/2)^2) :=
 c_ (by simpa using
  (eA (mul_pos aS hy) 0).mul_left (aa (2*B*y)))
  fun m=>by
  rw[Real.norm_of_nonneg (bb _).le,<-Real.exp_add];apply bq
  linarith only[aE (kV m a) (ah aS.le hy.le)]
open Complex Filter Set in
private lemma iq {z2 : ℂ} (c : 0 < z2.im) :
 let s : ℂ:=(Real.sqrt 2:ℂ)⁻¹
 let L:Fin 4->ℂ :=
  ![s*bI z2,s*cq z2,s*(Complex.I*bI z2),s*(Complex.I*cq z2)]
 ∀ i:Fin 4,Filter.Tendsto
   (fun η : ℝ=>(η : ℂ)^(1/2:ℂ)*ae i (1+Complex.I*(η : ℂ),0,z2))
   (nhdsWithin 0 (Set.Ioi 0)) (nhds (L i)) := by
 intro s L
 have l:∀ {r:ℝ},0≤r->(r:ℂ)^(1/2:ℂ)=Real.sqrt r:=fun {r} hr=>by
  rw[show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast;rfl,<-ofReal_cpow hr,Real.sqrt_eq_rpow]
 have o:Tendsto (fun η : ℝ=>(η : ℂ)^(1/2:ℂ)*∑' m:ℤ,exp (-2*B * η * (m:ℂ)^2))
  (nhdsWithin 0 (Ioi 0)) (nhds s):=by
  have hp:∀ {η : ℝ},0 < η -> (η : ℂ)^(1/2:ℂ)*(∑' m:ℤ,exp (-2*B * η * (m:ℂ)^2)) =
   s*∑' k:ℤ,exp (-(B/(2 * η))*(k:ℂ)^2):=fun {η} hη => by
   have h1:=kT (a:=2*(η : ℂ)) (by simp[hη]) 0
   simp only[mul_zero,add_zero,sub_zero,show -(B:ℂ)*(2 * η) = -2*B * η by
    ring1] at h1
   rw[h1,show (2:ℂ)*η=((2*η:ℝ):ℂ) by
     rw[ofReal_mul,ofReal_ofNat],l (mul_pos two_pos hη).le,l hη.le,
    Real.sqrt_mul zero_le_two,ofReal_mul,mul_inv,<-mul_assoc,
    mul_left_comm ((Real.sqrt η : ℂ)),mul_inv_cancel₀
     (cD (Real.sqrt_pos.mpr hη).ne'),mul_one]
  have hg:Summable fun k:ℤ=>aa (-(B/4)*(k:ℝ)^2):=by
   simpa only[zero_mul,add_zero] using eA (div_pos aS (by norm_num1:(0:ℝ)<4)) 0
  have ab:Tendsto
   (fun η : ℝ=>(∑' k:ℤ,exp (-(B/(2 * η))*(k:ℂ)^2))-1)
   (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
   tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _=>norm_nonneg _)
    (g:=fun η => (∑' k:ℤ,aa (-(B/4)*(k:ℝ)^2))*aa (-(B/4) * η⁻¹))
    (by
     filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with η hη hη1
     have H:1 ≤ η⁻¹ := (one_div η)▸((one_lt_div hη).mpr hη1).le
     let A:ℤ->ℂ:=fun k=>exp (-(B/(2 * η))*(k:ℂ)^2)
     have J:∀ k:ℤ,‖if k=0 then (0:ℂ) else A k‖ ≤
      aa (-(B/4) * η⁻¹)*aa (-(B/4)*(k:ℝ)^2) :=
      fun k=>by
       by_cases hk:k=0
       · rw[ai hk,norm_zero];exact ah (bb _).le (bb _).le
       · have M:(1:ℝ)≤(k:ℝ)^2:=by
          exact_mod_cast (d4 (a:=1) (by omega) (by omega):(1:ℤ)≤k^2)
         rw[ad hk,show A k=(aa (-(B/(2 * η))*(k:ℝ)^2):ℂ) by
          simp only[A,ofReal_exp];congr 1;push_cast;ring1,
          norm_real,Real.norm_of_nonneg (bb _).le,<-Real.exp_add]
         apply bq
         have h2:η⁻¹+(k:ℝ)^2≤2*(η⁻¹*(k:ℝ)^2):=by
          have p0:=ah (sub_nonneg.mpr H) (sub_nonneg.mpr M)
          have p1:2*(η⁻¹*(k:ℝ)^2)-(η⁻¹+(k:ℝ)^2)=
           2*((η⁻¹-1)*((k:ℝ)^2-1))+(η⁻¹-1)+((k:ℝ)^2-1):=by ring1
          linarith only[p0,p1,H,M]
         rw[show -(B/(2 * η))*(k:ℝ)^2 = -(B/4)*(2*(η⁻¹*(k:ℝ)^2)) by ring1]
         linarith only[aE h2 (div_nonneg aS.le (by norm_num1:(0:ℝ)≤4))]
     have am:Summable A:=((c_ (hg.mul_left _) J).add
      (hasSum_ite_eq (0:ℤ) (A 0)).summable).congr fun k=>by
       by_cases hk:k=0<;>[simp only[hk,↓reduceIte,zero_add];simp only[ad hk,add_zero]]
     rw[am.tsum_eq_add_tsum_ite 0,show A 0=1 by
       simp only[A,Int.cast_zero,zero_pow (by norm_num1:2≠0),
        mul_zero,exp_zero],add_sub_cancel_left,mul_comm]
     exact k3 hg J)
    (k2 (div_pos aS (by norm_num1:(0:ℝ)<4)) _))
  have a0:Tendsto (fun η : ℝ=>s*∑' k:ℤ,exp (-(B/(2 * η))*(k:ℂ)^2))
   (nhdsWithin 0 (Ioi 0)) (nhds s):=by
   simpa only[sub_add_cancel,zero_add,mul_one] using (ab.add_const (1:ℂ)).const_mul s
  exact a0.congr' (by filter_upwards [self_mem_nhdsWithin] with η hη using (hp hη).symm)
 have N:Tendsto (fun η : ℝ=>(η : ℂ)^(1/2:ℂ)*∑' m:ℤ,exp (-2*B * η * ((m:ℂ)+1/2)^2))
  (nhdsWithin 0 (Ioi 0)) (nhds s):=by
  have a3:Tendsto (fun η : ℝ => η / 4) (nhdsWithin 0 (Ioi 0))
   (nhdsWithin 0 (Ioi 0)):=tendsto_nhdsWithin_iff.mpr
   ⟨by
    simpa using ((continuous_id.div_const (4:ℝ)).continuousAt (x:=0)).tendsto.mono_left
     nhdsWithin_le_nhds,
    by filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η) using div_pos hη four_pos⟩
  have ha:Tendsto (fun η : ℝ=>(η : ℂ)^(1/2:ℂ)*∑' m:ℤ,exp (-2*B*((η / 4:ℝ):ℂ)*(m:ℂ)^2))
   (nhdsWithin 0 (Ioi 0)) (nhds (2*s)):=((o.comp a3).const_mul 2).congr' (by
   filter_upwards [self_mem_nhdsWithin] with η hη
   dsimp only[Function.comp_apply];rw[<-mul_assoc];congr 1
   rw[l (div_pos hη four_pos).le,l hη.le,Real.sqrt_div hη.le,
    show Real.sqrt 4=2 by rw[show (4:ℝ)=2^2 by norm_num1,Real.sqrt_sq zero_le_two],
    ofReal_div,ofReal_ofNat];ring1)
  rw[show s=2*s-s by ring1];exact (ha.sub o).congr' (by
   filter_upwards [self_mem_nhdsWithin] with η hη
   let v:ℤ->ℂ:=fun k=>exp (-2*B*((η / 4:ℝ):ℂ)*(k:ℂ)^2)
   have P:Summable (v∘j8.symm):=j8.symm.summable_iff.mpr
    (c_ (by simpa using jE 0 (div_pos hη four_pos)) fun k=>by
     rw[show v k=(aa (-2*B*(η / 4)*(k:ℝ)^2):ℂ) by
      simp only[v,ofReal_exp];push_cast;rfl,norm_real,
      Real.norm_of_nonneg (bb _).le]
     exact le_of_eq (Y aa (by ring1)))
   rw[Function.comp_def] at P
   rw[<-mul_sub,<-j8.symm.tsum_eq v,P.tsum_prod,tsum_fintype,Fin.sum_univ_two,show (∑' m:ℤ,
    v (j8.symm (0,m))) =
     ∑' m:ℤ,exp (-2*B * η * (m:ℂ)^2) from aC fun m=>by
      simp only[v,j8,Equiv.coe_fn_symm_mk,bw];congr 1;push_cast;ring1,
    show (∑' m:ℤ,v (j8.symm (1,m)))=∑' m:ℤ,exp (-2*B * η * ((m:ℂ)+1/2)^2) from
     aC fun m=>by simp only[v,j8,Equiv.coe_fn_symm_mk,aZ];congr 1;push_cast;ring1,
    add_sub_cancel_left])
 have q:∀ (a1 a2:Fin 2) {η : ℝ},0 < η -> (∑' m,aQ (a1,a2) (I * η,0,z2) m) =
  (∑' m1:ℤ,exp (-2*B * η * ((m1:ℂ)+(a1.1:ℂ)/2)^2)) *
   if a2=0 then bI z2 else cq z2:=fun a1 a2 {η} hη => by
  have a4:Summable fun m:ℤ=>‖exp (-2*B * η * ((m:ℂ)+(a1.1:ℂ)/2)^2)‖ :=
   (jE a1 hη).congr fun m=>by
    rw[show exp (-2*B * η * ((m:ℂ)+(a1.1:ℂ)/2)^2) =
     (aa (-2*B * η * ((m:ℝ)+(a1.1:ℝ)/2)^2):ℂ) by rw[ofReal_exp];push_cast;rfl,
     norm_real,Real.norm_of_nonneg (bb _).le]
  have a5:Summable fun m:ℤ=>‖exp (2*B*I*(((m:ℂ)+(a2.1:ℂ)/2)^2*z2))‖ :=
   (jE a2 c).congr fun m=>by
    rw[norm_exp,show 2*(B:ℂ)*I*(((m:ℂ)+(a2.1:ℂ)/2)^2*z2) =
     ((2*B*((m:ℝ)+(a2.1:ℝ)/2)^2:ℝ):ℂ)*(I*z2) by push_cast;ring1,
     mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero];simp;ring1
  rw[show (if a2=0 then bI z2 else cq z2) =
   ∑' m:ℤ,exp (2*B*I*(((m:ℂ)+(a2.1:ℂ)/2)^2*z2)) by
    rcases bD a2 with rfl|rfl<;>[simp only[↓reduceIte,bw,Nat.cast_zero,zero_div,add_zero];
     simp only[one_ne_zero,↓reduceIte,aZ,Nat.cast_one]]<;>rfl,
   tsum_mul_tsum_of_summable_norm a4 a5]
  exact aC fun⟨m1,_⟩=>by
   simp only[aQ,<-exp_add,mul_zero,add_zero];congr 1
   linear_combination
    2*(B:ℂ) * η * ((m1:ℂ)+(a1.1:ℂ)/2)^2*I_sq
 have Q:∀ (i:Fin 4) {η : ℝ},0 < η -> ae i (1+I * η,0,z2) =
  ![ae 0 (I * η,0,z2),ae 1 (I * η,0,z2),I*ae 2 (I * η,0,z2),I*ae 3 (I * η,0,
   z2)] i:=fun i {η} hη => by
  simpa only[add_comm (1:ℂ)] using
   congrFun (dx (I*η,0,z2) (by
     simp only[af,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_im,
      zero_pow (by norm_num1:2≠0),zero_mul,one_mul,zero_add]
     exact⟨hη,c,mul_pos hη c⟩)).1 i
 have h0:ce 0=(0,0):=rfl;have h1:ce 1=(0,1):=rfl;have h2:ce 2=(1,0):=rfl;have h3:ce 3=(1,1):=rfl
 rintro ⟨_|_|_|_|i,hi⟩;on_goal 5=>omega
 · exact (o.mul_const _).congr' (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    change _=_*ae 0 _;rw[Q 0 hη,aB];unfold ae;rw[h0,q 0 0 hη,ai rfl,mul_assoc]
    simp only[bw,cz,zero_div,add_zero])
 · exact (o.mul_const _).congr' (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    change _=_*ae 1 _;rw[Q 1 hη,aH,aB];unfold ae;rw[h1,q 0 1 hη,ad one_ne_zero,mul_assoc]
    simp only[bw,cz,zero_div,add_zero])
 · change Tendsto _ _ (nhds (L 2))
   rw[show L 2=I*(s*bI z2) by dsimp[L];ring1]
   exact ((N.mul_const _).const_mul I).congr' (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    change _=_*ae 2 _;rw[Q 2 hη];change _=_*(I*ae 2 _)
    unfold ae;rw[h2,q 1 0 hη,ai rfl];simp only[aZ,Nat.cast_one];ring1)
 · change Tendsto _ _ (nhds (L 3))
   rw[show L 3=I*(s*cq z2) by dsimp[L];ring1]
   exact ((N.mul_const _).const_mul I).congr' (by
    filter_upwards [self_mem_nhdsWithin] with η hη
    change _=_*ae 3 _;rw[Q 3 hη];change _=_*(I*ae 3 _);unfold ae;rw[h3,q 1 1 hη,ad one_ne_zero]
    simp only[aZ,Nat.cast_one];ring1)
section
open Complex Finset Filter
private lemma ir :
 (Set.range (fun y : {y : ℝ // 0 < y} =>
  cq (Complex.I * (y.1 : ℂ)) / bI (Complex.I * (y.1 : ℂ)))).Infinite := by
 let f:Fin 2->ℝ->ℝ:=fun a y=>∑' m:ℤ,aa (-2*B*y*((m:ℝ)+a.1/2)^2)
 have c:∀ y:ℝ,bI (I*y)=f 0 y∧cq (I*y)=f 1 y:=fun y=>⟨by
    rw[bI,ofReal_tsum];refine aC fun m => ?_
    simp only[ofReal_exp,bw,Nat.cast_zero,zero_div,add_zero]
    congr 1;push_cast;linear_combination 2*(B:ℂ)*y*(m:ℂ)^2*I_sq,
    by
     rw[cq,ofReal_tsum];refine aC fun m => ?_
     simp only[ofReal_exp,aZ,Nat.cast_one];congr 1;push_cast
     linear_combination 2*(B:ℂ)*y*((m:ℂ)+1/2)^2*I_sq⟩
 have o:∀ {y:ℝ},0<y->1≤f 0 y:=fun {y} hy=>by
  simpa[f] using (jE 0 hy).le_tsum (0:ℤ) fun _ _=>(bb _).le
 have q:∀ {y:ℝ},0<y->0<(cq (I*y)/bI (I*y)).re:=fun {y} hy=>by
   rw[(c y).1,(c y).2,<-ofReal_div,ofReal_re]
   exact div_pos (lt_of_lt_of_le (bb _) ((jE 1 hy).le_tsum (0:ℤ)
    fun _ _=>(bb _).le)) (zero_lt_one.trans_le (o hy))
 have N:Summable fun m:ℤ=>aa (-B*((m:ℝ)+1/2)^2) :=
  (jE 1 (half_pos one_pos)).congr fun _ =>
   Y aa (by simp only[aZ,Nat.cast_one];ring1)
 have A:Tendsto (fun y:ℝ=>(cq (I*y)/bI (I*y)).re)
  atTop (nhds 0):=squeeze_zero'
  (by filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy using (q hy).le)
  (g:=fun y=>(∑' m:ℤ,aa (-B*((m:ℝ)+1/2)^2))*aa (-(B/4)*y))
  (by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy;have l:0<y:=zero_lt_one.trans_le hy
   rw[(c y).1,(c y).2,<-ofReal_div,ofReal_re]
   refine (div_le_self (tsum_nonneg fun _=>(bb _).le) (o l)).trans
    (by
     conv_rhs=>rw[mul_comm]
     refine (Summable.tsum_le_tsum (fun m => ?_) (jE 1 l)
      (N.mul_left _)).trans_eq tsum_mul_left
     rw[<-Real.exp_add];apply bq;simp only[aZ,Nat.cast_one]
     nlinarith[k5 m,aS,mul_le_mul_of_nonneg_right hy (ah aS.le
       (sq_nonneg ((m:ℝ)+1/2))),
      aE (show (1/4:ℝ)≤((m:ℝ)+1/2)^2 by
       linarith only[k5 m]) (mul_pos aS l).le]))
  (k1 (div_pos aS (by norm_num1:(0:ℝ)<4)) (∑' m:ℤ,aa (-B*((m:ℝ)+1/2)^2)))
 intro hf
 let S:=(hf.toFinset.image Complex.re).filter (0 < ·)
 have v:∀ {ε : ℝ},0 < ε -> ∃ r∈S,r < ε := fun {ε} hε => by
  obtain⟨zY,P⟩:=eventually_atTop.mp (A.eventually (gt_mem_nhds hε))
  exact⟨_,mem_filter.mpr ⟨mem_image.mpr
   ⟨_,hf.mem_toFinset.mpr ⟨⟨max 1 zY,lt_max_of_lt_left one_pos⟩,rfl⟩,rfl⟩,
    q (lt_max_of_lt_left one_pos)⟩,
   P _ (le_max_right _ _)⟩
 obtain⟨r0,H,_⟩:=v one_pos;obtain⟨r1,J,M⟩:=v (mem_filter.mp (S.min'_mem ⟨r0,H⟩)).2
 exact lt_irrefl _ ((S.min'_le r1 J).trans_lt M)
private lemma jF (N : ℕ) (l : 1 ≤ N) (x : ℝ) :
 let Z : ℝ->ao:=fun T=>(I*(N*T),x,I*T)
 let q:ℝ->ℝ:=fun T=>aa (-(B/2)*T)
 Tendsto (fun T=>ae 0 (Z T)) atTop (nhds 1) ∧
 Tendsto (fun T=>(q T:ℂ)⁻¹*ae 1 (Z T)) atTop (nhds 2) ∧
 Tendsto (fun T=>((q T^N:ℝ):ℂ)⁻¹*ae 2 (Z T)) atTop (nhds 2) ∧
 Tendsto (fun T=>((q T^(N+1):ℝ):ℂ)⁻¹*ae 3 (Z T)) atTop
  (nhds (4*cos (B*x))) := by
 intro Z q;have o:(1:ℝ)≤N:=by exact_mod_cast l
 have v:∀ (i:Fin 4) (a:Fin 2 × Fin 2),ce i=a->∀ (S:Finset (ℤ × ℤ)) (E:ℕ) (L:ℂ),
  (∀ T,((q T^E:ℝ):ℂ)⁻¹*(∑ m∈S,aQ a (Z T) m)=L) ->
  (∀ m,m∉S->(E:ℝ)+1≤N*(2*(m.1:ℝ)+a.1.1)^2+(2*(m.2:ℝ)+a.2.1)^2) ->
  Tendsto (fun T=>((q T^E:ℝ):ℂ)⁻¹*ae i (Z T))
   atTop (nhds L):=fun i ⟨a1,a2⟩ hia S E L hl hgp=>by
  let Qm:ℤ × ℤ->ℝ:=fun m=>N*(2*(m.1:ℝ)+a1.1)^2+(2*(m.2:ℝ)+a2.1)^2
  have a3:∀ T m,‖aQ (a1,a2) (Z T) m‖=aa (-(B/2)*T*Qm m):=fun T ⟨m1,m2⟩=>by
    simp only[aQ,Z,Qm,norm_exp];congr 1
    rw[show (m1:ℂ)+(a1.1:ℂ)/2=(((m1:ℝ)+(a1.1:ℝ)/2:ℝ):ℂ) by simp,
     show (m2:ℂ)+(a2.1:ℂ)/2=(((m2:ℝ)+(a2.1:ℝ)/2:ℝ):ℂ) by simp,
     show (N:ℂ)*T=((N*T:ℝ):ℂ) by simp]
    simp only[<-ofReal_pow,mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,I_re,I_im,re_ofNat,
     im_ofNat];ring1
  let g0:ℤ × ℤ->ℝ:=fun m=>aa (-(B/4)*Qm m)
  have h1:∀ c:Fin 2,Summable fun m:ℤ=>aa (-(B/4)*(2*(m:ℝ)+c.1)^2) :=
   fun c=>(jE c (by norm_num1:(0:ℝ)<1/2)).congr fun _=>Y aa (by ring1)
  have ab:Summable g0:=Summable.of_nonneg_of_le (fun _=>(bb _).le)
   (fun m=>by rw[<-Real.exp_add];exact bq (by
    linarith only[aE (mul_le_mul_of_nonneg_right o (sq_nonneg (2*(m.1:ℝ)+a1.1))) aS.le]))
   ((h1 a1).mul_of_nonneg (h1 a2) (fun _=>(bb _).le) (fun _=>(bb _).le))
  have h0:Tendsto (fun T=>((q T^E:ℝ):ℂ)⁻¹ *((∑' m,aQ (a1,a2) (Z T) m)-∑ m∈S,aQ (a1,a2) (Z T) m))
   atTop (nhds 0):=tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
   (Eventually.of_forall fun _=>norm_nonneg _)
   (g:=fun T=>(∑' m,g0 m)*aa (-(B/4)*T))
   (by
    filter_upwards [eventually_ge_atTop (2*((E:ℝ)+1))] with T hT
    have Q:0<T:=by linarith only[hT,aT E]
    have am:0<(N:ℝ)*T:=mul_pos (by linarith) Q
    have a4:=eC (a1,a2) (Z:=Z T) (by
     simp only[Z,af,show (N:ℂ)*T=((N*T:ℝ):ℂ) by simp,mul_im,I_re,I_im,ofReal_re,ofReal_im,
      mul_zero,one_mul,
      zero_add,zero_pow two_ne_zero];exact⟨am,Q,mul_pos am Q⟩)
    rw[<-a4.sum_add_tsum_subtype_compl S,add_sub_cancel_left,<-tsum_mul_left,mul_comm]
    refine (k3 (ab.subtype _) (C:=aa (-(B/4)*T))
     fun⟨m,hm⟩ => ?_).trans (aE
      (ab.tsum_subtype_le g0 _ fun _=>(bb _).le) (bb _).le)
    dsimp only[g0,Function.comp_apply]
    rw[norm_mul,norm_inv,norm_real,Real.norm_of_nonneg (pow_nonneg (bb _).le _),a3]
    simp only[<-Real.exp_nat_mul,<-Real.exp_neg,<-Real.exp_add];apply bq
    have:T+Qm m≤2*T*(Qm m-E):=by
     have p0:=ah (show 0≤2*T-1 by linarith only[hT])
      (show 0≤Qm m-E-1 by linarith only[hgp m hm])
     have p1:2*T*(Qm m-E)-(T+Qm m)=(2*T-1)*(Qm m-E-1)+(T-1)-E:=by ring1
     linarith only[p0,p1,hT,aT E]
    linarith only[aE this (div_nonneg aS.le (by norm_num1:(0:ℝ)≤4))])
   (k1 (div_pos aS (by norm_num1:(0:ℝ)<4)) _))
  have hL:=h0.add_const L;simp only[mul_sub,hl,sub_add_cancel,zero_add] at hL;unfold ae;rwa [hia]
 have A:∀ {m:ℤ},m≠0->m ≠ -1->(9:ℝ)≤(2*(m:ℝ)+1)^2:=fun {m} a b=>by
  exact_mod_cast show 9≤(2*m+1)^2 by exact d4 (a:=3) (by omega) (by omega)
 have H:∀ {m:ℤ},m≠0->(4:ℝ)≤(2*(m:ℝ))^2:=fun {m} a=>by
  exact_mod_cast (d4 (a:=2) (by omega) (by omega):(4:ℤ)≤(2*m)^2)
 have J:∀ m:ℤ,(1:ℝ)≤(2*(m:ℝ)+1)^2:=fun m=>by
  exact_mod_cast (d4 (a:=1) (by omega) (by omega):(1:ℤ)≤(2*m+1)^2)
 have M:(0:ℝ)≤N:=zero_le_one.trans o;have a0 {u:ℝ} (hu:0≤u):u≤N*u:=le_mul_of_one_le_left hu o
 have P:∀ (a1 a2:Fin 2) (m1 m2:ℤ) (E:ℕ) (s:ℂ) (T:ℝ),(N:ℂ)*(2*m1+a1.1)^2+(2*m2+a2.1)^2=E ->
  (2*(m1:ℂ)+a1.1)*(2*m2+a2.1)=s ->
  ((q T^E:ℝ):ℂ)⁻¹*aQ (a1,a2) (Z T) (m1,m2) =
   exp (s*(B*x)*I):=fun a1 a2 m1 m2 E s T hE hs=>by
  rw[show aQ (a1,a2) (Z T) (m1,m2)=((q T^E:ℝ):ℂ)*exp (s*(B*x)*I) by
   rw[aQ,show ((q T^E:ℝ):ℂ)=exp (-((B:ℂ)/2*E*T)) by
    simp only[q,<-Real.exp_nat_mul,ofReal_exp];congr 1;push_cast;ring1,
    <-exp_add];congr 1;simp only[Z]
   linear_combination (B:ℂ)/2*((N:ℂ)*(2*m1+a1.1)^2+(2*m2+a2.1)^2)*T*I_sq-B/2*T*hE +B*I*x*hs,
   inv_mul_cancel_left₀ (cD (pow_ne_zero E (bb _).ne'))]
 refine⟨?_,?_,?_,?_⟩
 · simpa only[pow_zero,ofReal_one,inv_one,one_mul] using
   v 0 (0,0) rfl {(0,0)} 0 1 (fun _=>by simp[aQ]) fun⟨m1,m2⟩ h=>by
    simp only[mem_singleton,cn,not_and_or,bw,cz,add_zero] at h ⊢;rcases h with h | h
    · have h4:=H h
      linarith only[h4,a0 (by linarith only[h4]:0≤(2*(m1:ℝ))^2),sq_nonneg (2*(m2:ℝ))]
    · have h4:=H h;have s1:=ah (by linarith only[o]:(0:ℝ)≤N) (sq_nonneg (2*(m1:ℝ)))
      linarith only[h4,s1]
 · simpa only[pow_one] using v 1 (0,1) rfl {(0,0),(0,-1)} 1 2 (fun T=>by
     rw[sum_pair (fun h=>by have:=Y Prod.snd h;omega),mul_add,
      P 0 1 0 0 1 0 T (by dsimp only[bw,aZ];push_cast;ring1)
       (by dsimp only[bw,aZ];push_cast;ring1),
      P 0 1 0 (-1) 1 0 T (by dsimp only[bw,aZ];push_cast;ring1)
       (by dsimp only[bw,aZ];push_cast;ring1)];simp only[zero_mul,exp_zero];norm_num1)
     fun⟨m1,m2⟩ h=>by
     simp only[mem_insert,mem_singleton,cn,not_or,bw,aZ,cz,Nat.cast_one,add_zero] at h ⊢
     by_cases e:m1=0
     · subst e;have h9:=A (fun r=>h.1 ⟨rfl,r⟩) (fun r=>h.2 ⟨rfl,r⟩);norm_num1;linarith only[h9]
     · have h4:=H e;linarith only[h4,a0 (by linarith only[h4]:0≤(2*(m1:ℝ))^2),J m2]
 · exact v 2 (1,0) rfl {(0,0),(-1,0)} N 2 (fun T=>by
   rw[sum_pair (fun h=>by have:=Y Prod.fst h;omega),mul_add,
    P 1 0 0 0 N 0 T (by dsimp only[bw,aZ];push_cast;ring1)
     (by dsimp only[bw,aZ];push_cast;ring1),
    P 1 0 (-1) 0 N 0 T (by dsimp only[bw,aZ];push_cast;ring1)
     (by dsimp only[bw,aZ];push_cast;ring1)];simp only[zero_mul,exp_zero];norm_num1)
    fun⟨m1,m2⟩ h=>by
    simp only[mem_insert,mem_singleton,cn,not_or,bw,aZ,cz,Nat.cast_one,add_zero] at h ⊢
    by_cases e:m2=0
    · subst e
      have h9:=A (fun r=>h.1 ⟨r,rfl⟩) (fun r=>h.2 ⟨r,rfl⟩)
      norm_num1;linarith only[aE h9 M,o]
    · linarith only[aE (J m1) M,H e]
 · exact v 3 (1,1) rfl {(0,0),(0,-1),(-1,0),(-1,-1)} (N+1) _ (fun T=>by
   rw[sum_insert (by simp only[mem_insert,mem_singleton,cn];omega),
    sum_insert (by simp only[mem_insert,mem_singleton,cn];omega),
    sum_insert (by simp only[mem_singleton,cn];omega)]
   rw[sum_singleton];simp only[mul_add,
    P 1 1 0 0 (N+1) 1 T
     (by dsimp only[aZ];push_cast;ring1) (by dsimp only[aZ];push_cast;ring1),
    P 1 1 0 (-1) (N+1) (-1) T
     (by dsimp only[aZ];push_cast;ring1) (by dsimp only[aZ];push_cast;ring1),
    P 1 1 (-1) 0 (N+1) (-1) T
     (by dsimp only[aZ];push_cast;ring1) (by dsimp only[aZ];push_cast;ring1),
    P 1 1 (-1) (-1) (N+1) 1 T
     (by dsimp only[aZ];push_cast;ring1) (by dsimp only[aZ];push_cast;ring1),
    cos,one_mul,neg_one_mul];ring1) fun⟨m1,m2⟩ h=>by
    simp only[mem_insert,mem_singleton,cn,not_or,aZ,Nat.cast_one,Nat.cast_add] at h ⊢
    by_cases e:m1=0∨m1 = -1
    · have e2:m2≠0∧m2 ≠ -1:=by omega
      linarith only[aE (J m1) M,A e2.1 e2.2]
    · have h9:=A (fun r=>e (Or.inl r)) (fun r=>e (Or.inr r));linarith only[aE h9 M,o,J m2]
end
open Complex Finset Filter MvPolynomial in
private lemma dy {d : ℕ} {P : U} (l : P.IsHomogeneous d)
 (c : ∀ Z : ao, af Z -> MvPolynomial.eval (fun i => ae i Z) P = 0) :
 P = 0 := by
 by_contra hne
 let N:=d+2
 let o:(Fin 4 →₀ ℕ)->ℕ:=fun m=>m 1+N*m 2+(N+1)*m 3
 obtain⟨m0,r,A⟩:=P.support.exists_min_image o (support_nonempty.mpr hne)
 let E:=o m0;let Sm:=P.support.filter fun m=>o m=E
 have H:∀ {m},m∈P.support->m 0+m 1+m 2+m 3=d:=fun {m} hm=>by
  simpa[Finsupp.weight_apply,Finsupp.sum_fintype,Fin.sum_univ_four] using l (mem_support_iff.mp hm)
 have z0:∀ m∈Sm,m 3=m0 3->m=m0:=fun m hm h3=>by
  rcases mem_filter.mp hm with⟨a4,b2⟩;have b8:=H a4;have b9:=H r
  have M:m 1+m 3+N*(m 2+m 3)=m0 1+m0 3+N*(m0 2+m0 3):=by simp only[o,E] at b2;linarith
  have ab:∀ {v},v∈P.support->(v 1+v 3+N*(v 2+v 3))/N=v 2+v 3 :=
   fun {v} hv=>by have:=H hv;rw[Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_zero_iff.mpr (Or.inr (by omega)),zero_add]
  have am:m 2=m0 2:=by have:=(ab a4).symm.trans (M▸ab r);omega
  have a5:m 1=m0 1:=by rw[am,h3] at M;omega
  have a0:m 0=m0 0:=by omega
  exact Finsupp.ext fun | 0=>a0 | 1=>a5 | 2=>am | 3=>h3
 have a6:∀ x:ℝ,∑ m∈Sm,P.coeff m*(2:ℂ)^(m 1+m 2)*(4*cos (B*x))^m 3=0:=fun x=>by
  rcases jF N (by omega) x with⟨b3,b4,b5,b6⟩
  let Z:ℝ->ao:=fun T=>(I*(N*T),x,I*T)
  let q:ℝ->ℝ:=fun T=>aa (-(B/2)*T)
  have a1:∀ m:Fin 4 →₀ ℕ,Tendsto (fun T=>((q T^o m:ℝ):ℂ)⁻¹ *
   (ae 0 (Z T)^m 0*ae 1 (Z T)^m 1*ae 2 (Z T)^m 2*ae 3 (Z T)^m 3)) atTop
   (nhds ((2:ℂ)^(m 1+m 2)*(4*cos (B*x))^m 3)):=fun m=>by
   have ht:=(((b3.pow (m 0)).mul (b4.pow (m 1))).mul (b5.pow (m 2))).mul (b6.pow (m 3))
   rw[one_pow,one_mul,<-pow_add] at ht;refine ht.congr fun T => ?_
   have a7:((q T^o m:ℝ):ℂ)⁻¹=((q T:ℂ)⁻¹)^m 1 *
    (((q T^N:ℝ):ℂ)⁻¹)^m 2*(((q T^(N+1):ℝ):ℂ)⁻¹)^m 3:=by
    simp only[o,pow_add,pow_mul,ofReal_mul,ofReal_pow,mul_inv,inv_pow];ring1
   rw[a7];simp only[mul_pow];ring1
  have a8:Tendsto (fun T=>((q T^E:ℝ):ℂ)⁻¹*eval (fun i=>ae i (Z T)) P) atTop
   (nhds (∑ m∈P.support,if o m=E then
    P.coeff m*(2:ℂ)^(m 1+m 2)*(4*cos (B*x))^m 3 else 0)):=by
   have hex:∀ T,((q T^E:ℝ):ℂ)⁻¹*eval (fun i=>ae i (Z T)) P =
    ∑ m∈P.support,P.coeff m*(((q T^E:ℝ):ℂ)⁻¹ *
     (ae 0 (Z T)^m 0*ae 1 (Z T)^m 1*ae 2 (Z T)^m 2*ae 3 (Z T)^m 3)):=fun T=>by
    conv_lhs=>rw[P.as_sum]
    rw[map_sum,mul_sum];refine ag rfl fun m _ => ?_
    rw[eval_monomial,Finsupp.prod_of_support_subset _ (subset_univ _) _
     (fun _ _=>pow_zero _),Fin.prod_univ_four];ring1
   simp_rw[hex];refine tendsto_finsetSum _ fun m hm => ?_
   by_cases hw:o m=E
   · rw[ai hw,<-hw,mul_assoc];exact (a1 m).const_mul _
   · rw[ad hw]
     have hk:0<((o m-E:ℕ):ℝ) :=
      Nat.cast_pos.mpr (Nat.sub_pos_of_lt (lt_of_le_of_ne (A m hm) (Ne.symm hw)))
     have a9:Tendsto (fun T=>q T^(o m-E)) atTop (nhds 0) :=
      (k1 (mul_pos hk (half_pos aS)) 1).congr fun T=>by
       simp only[q,one_mul,<-Real.exp_nat_mul];congr 1;ring1
     have a2:=((continuous_ofReal.continuousAt.tendsto.comp a9).mul
      (a1 m)).const_mul (P.coeff m)
     simp only[ofReal_zero,zero_mul,mul_zero] at a2
     refine a2.congr fun T => ?_;dsimp only[Function.comp_apply]
     have bd:q T^o m=q T^E*q T^(o m-E):=by rw[<-pow_add,Nat.add_sub_of_le (A m hm)]
     have hne':((q T^(o m-E):ℝ):ℂ)≠0:=cD (pow_ne_zero _ (bb _).ne')
     rw[bd,ofReal_mul,mul_inv,mul_comm ((q T^E:ℝ):ℂ)⁻¹,mul_assoc ((q T^(o m-E):ℝ):ℂ)⁻¹,
      mul_inv_cancel_left₀ hne']
  rw[sum_filter];refine tendsto_nhds_unique a8 (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have b0:(0:ℝ)<N:=by exact_mod_cast (show 0<N by omega)
  have a3:0<(N:ℝ)*T:=mul_pos b0 hT
  rw[c (Z T) (by
   simp only[Z,af,show (N:ℂ)*T=((N*T:ℝ):ℂ) by simp,mul_im,I_re,I_im,ofReal_re,ofReal_im,
    mul_zero,one_mul,
    zero_add,zero_pow two_ne_zero];exact⟨a3,hT,mul_pos a3 hT⟩),mul_zero]
 let Q:Polynomial ℂ:=∑ m∈Sm,aV (P.coeff m*(2:ℂ)^(m 1+m 2))*aX^m 3
 have z1:Function.Injective (fun x:Set.Icc (0:ℝ) 1=>4*cos (B*x.1)) :=
  fun x y h=>Subtype.ext (mul_left_cancel₀ aS.ne' (Real.injOn_cos
   ⟨ah aS.le x.2.1,mul_le_of_le_one_right aS.le x.2.2⟩
   ⟨ah aS.le y.2.1,mul_le_of_le_one_right aS.le y.2.2⟩
   (by simpa only[<-ofReal_mul,<-ofReal_cos,ofReal_re] using
        Y Complex.re (mul_left_cancel₀ (by norm_num1:(4:ℂ)≠0) h))))
 have:Infinite (Set.Icc (0:ℝ) 1):=Set.infinite_coe_iff.mpr (Set.Icc_infinite zero_lt_one)
 have b1:Q=0:=Classical.not_not.mp fun b7=>((Set.infinite_range_of_injective z1).mono (by
   rintro _ ⟨x,rfl⟩;simpa[Q,Polynomial.eval_finsetSum] using a6 x.1 :
    _ ⊆ {z | Q.eval z=0}))
   (Q.roots.finite_toSet.subset fun _ hz=>(Polynomial.mem_roots b7).mpr hz)
 have J:=Y (fun p:Polynomial ℂ=>p.coeff (m0 3)) b1
 simp only[Q,Polynomial.finsetSum_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,
  mul_one,mul_zero,Polynomial.coeff_zero] at J
 rw[sum_eq_single_of_mem m0 (show m0∈Sm from mem_filter.mpr ⟨r,rfl⟩)
  (fun m hm hne'=>ad fun h=>hne' (z0 m hm h.symm)),ai rfl] at J
 exact mem_support_iff.mp r
  ((mul_eq_zero.mp J).resolve_right (pow_ne_zero _ two_ne_zero))
section
open Finset MvPolynomial intervalIntegral MeasureTheory Module
open Matrix (vandermonde det_vandermonde dotProduct_mulVec)
open Matrix (mulVec_transpose SpecialLinearGroup)
open MeasureTheory (volume volume_pi Measure)
open Filter (Eventually Tendsto tendsto_id)
open Submodule (subset_span span span_le mem_span_range_iff_exists_fun finrank_le)
open Submodule (finrank_mono span_induction)
open Function (Injective Periodic comp_apply)
open UpperHalfPlane (ofComplex ofComplex_apply_of_im_pos ofComplex_apply_of_im_nonpos)
open Complex (ofRealCLM normSq_pos exp_add exp_zero exp_re exp_nat_mul exp_int_mul exp_pi_mul_I)
open Complex (norm_exp norm_real ofReal_one ofReal_zero ofReal_pow ofReal_exp ofReal_re)
open Complex (I_sq I_ne_zero add_im mul_re mul_im cpow_nat_mul reCLM re_add_im)
open Complex (normSq neg_im inv_im I_re I_im ofReal_im zero_im I_mul_I re_ofNat im_ofNat)
open Real (exp_nonneg exp_pos exp_le_exp pi_pos pi_ne_zero norm_of_nonneg norm_eq_abs sq_sqrt)
open Real (sqrt_pos sqrt)
open Fin (sum_univ_five prod_univ_three val_zero val_one isValue elim0)
open Nat (cast_nonneg cast_one)
open Int (cast_add cast_neg cast_mul cast_natCast toNat_of_nonneg castRingHom)
open Equiv (prodComm coe_fn_mk)
open Fintype (sum_sum_type sum_option card_coe)
open CuspForm (discriminantEquiv)
open AddCircle (equivIoc)
open UnitAddTorus (mFourierCoeff mFourier)
open Summable (of_nonneg_of_le of_norm_bounded)
open Set (Ioc Ioo)
open Bool (false_eq_true and_eq_true)
open Option (elim'_none elim'_some)
open QuotientAddGroup (mk_surjective)
private abbrev dz {a b : ℝ} (r : ℂ) (f : ℝ -> ℂ) := integral_const_mul (μ :=
 volume) (a := a) (b := b) r f
private abbrev dq := oeis_a097913_generators_unimodular
private lemma cw {a b c : ℝ} (h : a ≤ b) (o : 0 ≤ c) : a*c ≤ b*c :=
 mul_le_mul_of_nonneg_right h o
private noncomputable abbrev eY := strictlyOddPoincareSeq
private noncomputable abbrev cP := strictlyOddThetaSpace
private lemma dr {α : Type*} {l : Filter α} {p : α -> Prop} (h : ∀ x, p x) : ∀ᶠ x in l,p x :=
 Eventually.of_forall h
private lemma ds {a : Prop} (h : ¬¬a) : a:=Classical.not_not.mp h
private lemma ei : ac≠0:=fG.ne_zero
private abbrev dA := FiniteDimensional
private abbrev cx := UpperHalfPlane
private abbrev bc {a b : ℝ} {f g : ℝ -> ℂ} := integral_congr (μ := volume) (a := a) (b := b) (f :=
 f) (g := g)
private lemma cZ {r : ℝ} (h : 0 ≤ r) : ‖r‖=r:=norm_of_nonneg h
private lemma ck {α : Type*} {p : α -> Prop} [DecidablePred p] {s : Finset α} {a : α} : a ∈
 s.filter p->a∈s∧p a:=mem_filter.mp
private abbrev dW := UnitAddCircle
private lemma df {G : Type*} [CommSemigroup G] (a b c : G) : a*(b*c)=b*(a*c) :=
 mul_left_comm a b c
private lemma bJ (x y : ℝ) : aa (x+y)=aa x*aa y:=Real.exp_add x y
private abbrev dB := UnitAddTorus
private noncomputable abbrev cl {n : ℕ} := @genus2Theta n
private lemma aU {E : Type*} [SeminormedAddCommGroup E] (x : E) : 0 ≤ ‖x‖ := norm_nonneg x
private lemma ct {R : Type*} [Mul R] (a b : R) : a•b=a*b:=smul_eq_mul a b
private lemma cf {α : Type*} {p : α -> Prop} {a b : Subtype p} : a.1=b.1->a=b:=Subtype.ext
private noncomputable abbrev cA := thetaSpace
private abbrev bl {X zY : Type*} [TopologicalSpace X] [TopologicalSpace zY] := @Continuous X zY _ _
private lemma aI (x : ℝ) : 0 ≤ aa x:=exp_nonneg x
private lemma c5 : ((1:ℝ):ℂ)=1:=ofReal_one
private lemma aW {G : Type*} [Semigroup G] (a b c : G) : a*b*c=a*(b*c) :=
 mul_assoc a b c
private lemma cG (x : ℝ) : ‖(x:ℂ)‖=‖x‖ := norm_real x
private lemma cI (y : ℝ) : (Complex.I*(y:ℂ)).im=y := by
 simp only[mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,zero_add]
private lemma dg (x y : ℝ) : ((x:ℂ)+Complex.I*y).im=y := by
 rw[add_im,ofReal_im,zero_add,cI]
private lemma bg {α β : Type*} {p q : α × β} : p.1=q.1->p.2=q.2->p=q:=Prod.ext
private abbrev cJ (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
private abbrev bQ := ℤ × ℤ × ℤ
private abbrev cy := ℝ × ℝ × ℝ
private noncomputable abbrev aq := Complex.exp
private noncomputable abbrev O := Complex.I
private noncomputable abbrev aM := Periodic.qParam 1
private noncomputable abbrev dC := UpperHalfPlane.qExpansion 1
private noncomputable abbrev c6 (l : ao) : Fin 4->ℂ:=fun i=>ae i l
private noncomputable abbrev ak (P : U) (l : ao) : ℂ:=eval (c6 l) P
private abbrev eZ : Subgroup (GL (Fin 2) ℝ) :=
 MonoidHom.range (SpecialLinearGroup.mapGL ℝ : SpecialLinearGroup (Fin 2) ℤ →* GL (Fin 2) ℝ)
private lemma fr {d : ℕ} {P : U} (h : P.IsHomogeneous d) (c : ℂ) (x : Fin 4 -> ℂ) : eval (c •
 x) P=c^d*eval x P := by
 simp only[eval_eq',mul_sum];refine ag rfl fun m o=>?_
 simp only[Pi.smul_apply,ct,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
 have l:=h (mem_support_iff.mp o)
 rw[Finsupp.weight_apply,Finsupp.sum_fintype _ _ (fun _=>zero_mul _)] at l
 rw[show(∑ i:Fin 4,m i)=d by simpa only[Pi.one_apply,smul_eq_mul,mul_one] using l];ring1
private def bL (k : ℕ) (F : ao -> ℂ) : Prop :=
 cY F ∧
 (∀ c,0 < c->∃ M,0 ≤ M∧∀ l,bO c l->‖F l‖ ≤ M) ∧
 (∀ l,af l->F (l.1+1,l.2.1,l.2.2)=F l∧F (l.1,l.2.1+1,l.2.2)=F l ∧F (l.2.2,l.2.1,
  l.1)=F l∧F (l.1,-l.2.1,l.2.2)=F l ∧
  F (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1)=l.1^(2*k)*F l)
private lemma ft {k1 k2 : ℕ} {F G : ao -> ℂ} (q : bL k1 F) (r : bL k2 G) : bL (k1+k2) (fun
 o=>F o*G o) := by
 refine⟨fun o V l=>(q.1 o V l).mul (r.1 o V l),fun c M=>?_,fun o l=>?_⟩
 · rcases q.2.1 c M with⟨A,v,D⟩;rcases r.2.1 c M with⟨zB,N,E⟩
   exact⟨A*zB,ah v N,fun o h =>(norm_mul _ _).trans_le (mul_le_mul (D o h) (E o h) (aU _)
    v)⟩
 · rcases q.2.2 o l with⟨a1,a2,a3,H,J⟩;rcases r.2.2 o l with⟨b1,b2,b3,K,L⟩
   dsimp only;exact⟨by rw[a1,b1],by rw[a2,b2],by rw[a3,b3],by
    rw[H,K],
    by rw[J,L,mul_add,pow_add];ring1⟩
private lemma eE (x y z : ℝ) : af ((x:ℂ)+O,(y:ℂ),(z:ℂ)+O) := by
 simp only[af,Complex.add_im,Complex.ofReal_im,Complex.I_im,zero_add,ne_eq,
  OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_one,zero_lt_one,and_self]
private lemma fU : af (O,0,O) := by
 simpa only[ofReal_zero,zero_add] using eE 0 0 0
private lemma gu (x y z : ℝ) :
  af ((x : ℂ) + O * (1 : ℝ), (y : ℂ) + O * (1 : ℝ), (z : ℂ) + O * (2 : ℝ)) := by
 simp only[af,Complex.add_im,Complex.mul_im,ofReal_re,Complex.ofReal_im,
  Complex.I_re,Complex.I_im,one_mul,mul_zero,zero_add];norm_num1;trivial
private lemma fV {w : ao} (h : af w) : af (w.1+1,w.2.1,w.2.2) := by
 simpa only[af,Complex.add_im,Complex.one_im,add_zero] using h
private lemma gv {w : ao} (h : af w) : af (w.1,w.2.1+1,w.2.2) := by
 simpa only[af,Complex.add_im,Complex.one_im,add_zero] using h
private lemma it {w : ao} (h : af w) : af (w.1,w.2.1,w.2.2+1) := by
 simpa only[af,Complex.add_im,Complex.one_im,add_zero] using h
private lemma iu {w : ao} (h : af w) : af (w.1+2,w.2.1,w.2.2) := by
 simpa only[af,Complex.add_im,Complex.im_ofNat,add_zero] using h
private lemma fW {w : ao} (h : af w) : af (w.1,-w.2.1,w.2.2) := by
 simpa only[af,Complex.neg_im,neg_sq] using h
private lemma fu (n : ℕ) : bk (0:Fin n->Fin 2)=0 :=
 funext fun _=>by simp only[bk,Pi.zero_apply,val_zero,cz,zero_div]
private lemma fX (a p : ℕ) : (0:ℝ) ≤ ((a:ℝ)+1)^p:=pow_nonneg (dJ a) p
private lemma ej (a p : ℕ) (x : ℝ) : (0:ℝ) ≤ ((a:ℝ)+1)^p*aa x:=ah (fX a p) (aI x)
private lemma iv (x : ℝ) (h : 0 ≤ x) : (0:ℝ) < 8*(x+1):=by linarith only[h]
private lemma fv : (0:ℝ) < 2*B:=mul_pos two_pos pi_pos
private lemma iw {k : ℕ} {F : ao -> ℂ} (c : bL k F) {Ω : ao} (o : af Ω) : F (Ω.1,Ω.2.1 -
 Ω.1,Ω.2.2-2 * Ω.2.1 + Ω.1)=F Ω := by
 have E:Ω.1≠0:=fun h=>o.1.ne' (by simp[h]);have l:=fW o
 let W1:ao:=(-1/Ω.1,-Ω.2.1/Ω.1,Ω.2.2-Ω.2.1^2/Ω.1)
 have q:af W1:=(by simpa[W1,neg_sq] using kK l);let W2:ao:=(W1.1,W1.2.1+1,W1.2.2)
 have D:af W2:=by simpa[W2,af] using q
 have v:(-1/W2.1,W2.2.1/W2.1,W2.2.2-W2.2.1^2/W2.1) =(Ω.1,Ω.2.1-Ω.1,Ω.2.2-2*Ω.2.1+Ω.1):=by
  have r:-1/Ω.1≠0:=div_ne_zero (by norm_num1) E
  have M:-1/(-1/Ω.1)=Ω.1:=(div_eq_iff r).mpr
   (by rw[mul_comm,div_mul_cancel₀ _ E])
  have H:(-Ω.2.1/Ω.1+1)/(-1/Ω.1)=Ω.2.1-Ω.1:=(div_eq_iff r).mpr
   (by rw[sub_mul,mul_div_cancel₀ _ E];ring1)
  exact bg M (bg H (by
   dsimp only[W2,W1];rw[sq (_+1),mul_div_assoc,H]
   linear_combination div_mul_cancel₀ (-Ω.2.1) E))
 have A:W2.1^(2*k)*Ω.1^(2*k)=1:=by
  rw[<-mul_pow,show W2.1*Ω.1 = -1 from div_mul_cancel₀ _ E,pow_mul,neg_one_sq,one_pow]
 have J:=(c.2.2 (Ω.1,-Ω.2.1,Ω.2.2) l).2.2.2.2;simp only[neg_sq] at J
 rw[<-v,(c.2.2 W2 D).2.2.2.2,(c.2.2 W1 q).2.1,show W1=_ from rfl,J,(c.2.2 Ω o).2.2.2.1,<-aW,A,
  one_mul]
private lemma fw {F : ℂ × ℂ × ℂ -> ℂ} (h1 : cY F) (h : ∀ c, 0 < c -> ∃ M, 0 ≤ M ∧ ∀ P,
 bO c P -> ‖F P‖ ≤ M) : ContinuousOn F {P:ℂ × ℂ × ℂ | af P} := fun l K=>by
 obtain⟨zY,G,hfl,_⟩:=fo K
 have ho:IsOpen {W:ℂ × ℂ × ℂ | bO (zY/2) W} := by
  have c1:bl fun W:ℂ × ℂ × ℂ=>W.1.im:=Complex.continuous_im.comp continuous_fst
  have am:bl fun W:ℂ × ℂ × ℂ=>W.2.1.im:=
   Complex.continuous_im.comp (continuous_fst.comp continuous_snd)
  have c2:bl fun W:ℂ × ℂ × ℂ=>W.2.2.im:=
   Complex.continuous_im.comp (continuous_snd.comp continuous_snd)
  exact(isOpen_lt av c1).inter ((isOpen_lt av c2).inter (isOpen_lt
   (am.pow 2) ((c1.sub av).mul (c2.sub av))))
 have g2:=half_lt_self G;obtain⟨r,hr,D⟩:=Metric.isOpen_iff.mp ho l ⟨g2.trans hfl.1,g2.trans hfl.2.1,
  hfl.2.2.trans (mul_lt_mul' (by linarith only[g2]) (by linarith only[g2])
   (sub_pos.2 hfl.2.1).le (sub_pos.2 (g2.trans hfl.1)))⟩
 have q:0<r/4:=div_pos hr (by norm_num1);rcases h (zY/2) (half_pos G) with⟨M,hM,zU⟩
 refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun Q zO=>?_)
 refine⟨min (r/4) (Q*r/(8*(M+1))),lt_min q
  (div_pos (mul_pos zO hr) (iv M hM)),fun zB a0=>?_⟩
 by_cases hW:zB=l
 · simpa[hW] using zO
 set d:=‖zB-l‖;have v:0<d:=norm_pos_iff.mpr (sub_ne_zero.mpr hW)
 have L:d< min (r/4) (Q*r/(8*(M+1))):=by simpa[d,dist_eq_norm] using a0
 let V:ℂ × ℂ × ℂ:=(d⁻¹ : ℂ)•(zB-l)
 have Z:‖V‖=1:=by rw[norm_smul,norm_inv,cG,cZ v.le,inv_mul_cancel₀ v.ne']
 let A:ℂ->ℂ:=fun t=>F (l+t•V)
 have E:∀ t:ℂ,‖t‖<r->bO (zY/2) (l+t•V):=fun t ht =>
  D (by simpa[dist_eq_norm,norm_smul,Z] using ht)
 have o:∀ s∈Set.Icc (0:ℝ) d,∀ t:ℂ,‖t-(s:ℂ)‖≤r/4->‖t‖<r:=fun s hs t ht=>by
   have h1:=norm_add_le (t-(s:ℂ)) (s:ℂ);rw[sub_add_cancel,cG,cZ hs.1] at h1
   linarith only[h1,ht,q,hs.2.trans_lt (L.trans_le (min_le_left _ _))]
 have H:∀ s∈Set.Icc (0:ℝ) d,‖deriv A (s:ℂ)‖≤4*M/r:=fun s hs=>by
  have R:DiffContOnCl ℂ A (Metric.ball (s:ℂ) (r/4)):=DifferentiableOn.diffContOnCl fun t ht =>
    have T:‖t-(s:ℂ)‖≤r/4:=by
     simpa[dist_eq_norm] using Metric.mem_closedBall.mp (Metric.closure_ball_subset_closedBall ht)
    (fq h1 l V (fm (half_pos G).le (E t (o s hs t T)))).differentiableWithinAt
  have N:=circleIntegral.norm_integral_le_of_norm_le_const q.le (f:=fun
   z=>(1/(z-(s:ℂ))^2)•A z) (C:=M/(r/4)^2) fun t ht=>by
    have ab:‖t-(s:ℂ)‖=r/4:=by simpa[dist_eq_norm] using ht
    rw[ct,norm_mul,one_div,norm_inv,norm_pow,ab,div_eq_inv_mul M]
    exact aE (zU _ (E t (o s hs t ab.le))) (inv_nonneg.mpr (sq_nonneg _))
  rw[R.deriv_eq_smul_circleIntegral q,ct,norm_mul,show ‖2*(B:ℂ)*O‖=2*B
   by simp[abs_of_pos pi_pos],
   show 2*B*(r/4)*(M/(r/4)^2)=2*B*(4*M/r) by
    rw[aW (2*B),sq,<-div_div,mul_div_cancel₀ _ (div_ne_zero hr.ne' (by norm_num1)),
     div_div_eq_mul_div];ring1] at N
  exact le_of_mul_le_mul_left N (mul_pos two_pos pi_pos)
 have J:‖A (d:ℂ)-A 0‖≤4*M/r*d:=by
  simpa[A,ofReal_zero,zero_smul,add_zero,cZ v.le] using
   Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun s:ℝ=>F (l+(s:ℂ)•V))
   (fun s hs=>by
    have hc:=(fq h1 l V (fm (half_pos G).le (E _ (o s hs s
     (by simp only[sub_self,norm_zero];exact q.le))))).hasDerivAt.comp s
     (ofRealCLM.hasDerivAt (x:=s))
    rw[Complex.ofRealCLM_apply,c5,mul_one] at hc
    exact hc.hasDerivWithinAt)
   H (convex_Icc 0 d) ⟨le_rfl,v.le⟩ ⟨v.le,le_rfl⟩
 rw[dist_eq_norm,show F zB=A (d:ℂ) by simp[A,V,smul_smul,<-Complex.ofReal_inv,
  mul_inv_cancel₀ v.ne'],show F l=A 0 by simp[A]]
 exact J.trans_lt<|(aE (L.trans_le (min_le_right _ _)).le
  (div_nonneg (ah (by norm_num1:(0:ℝ)≤4) hM) hr.le)).trans_lt<|by
   rw[show 4*M/r*(Q*r/(8*(M+1)))=Q*(M/(2*(M+1))) by
     rw[div_mul_div_comm,show 4*M*(Q*r)=Q*M*(4*r) by ring1,
      show r*(8*(M+1))=2*(M+1)*(4*r) by ring1,
      mul_div_mul_right _ _ (mul_ne_zero (by norm_num1) hr.ne'),mul_div_assoc]]
   exact mul_lt_of_lt_one_right zO ((div_lt_one (by linarith only[hM])).mpr (by linarith only[hM]))
private lemma gw {g : ℂ → ℂ} {a b : ℝ} (A : ∀ z : ℂ, a < z.im → z.im < b → DifferentiableAt ℂ g z)
  (r : ∀ z : ℂ, a < z.im -> z.im < b -> g (z + 1) = g z) (n : ℤ)
  {y1 y2 : ℝ} (c : y1 ∈ Ioo a b) (q : y2 ∈ Ioo a b) :
  aq (2 * B * n * y1) *(∫ x in 0..1, g (x + O * y1) * aq (-2 * B * O * n * x)) =
  aq (2 * B * n * y2) *(∫ x in 0..1, g (x + O * y2) * aq (-2 * B * O * n * x)) := by
 let h:ℂ->ℂ:=fun z=>g z*aq (-2*B*O*n*z)
 have l:=Complex.integral_boundary_rect_eq_zero_of_differentiableOn h (O*y1) (1+O*y2) fun z
  J=>((A z ((lt_min c.1 q.1).trans_le (by simpa[Set.mem_uIcc] using J.2.1))
  ((by simpa[Set.mem_uIcc] using J.2.2:z.im≤_).trans_lt (max_lt c.2 q.2))).mul
  (Complex.differentiable_exp.comp
   (differentiable_id.const_mul _)).differentiableAt).differentiableWithinAt
 have o:(∫ y in y1..y2,h (1+(y:ℂ)*O))=∫ y in y1..y2,h (0+(y:ℂ)*O):=bc fun y P=>by
   have H:y∈Ioo a b:=by
    rcases Set.mem_uIcc.mp P with⟨_,_⟩ | ⟨_,_⟩ <;>
     exact⟨by linarith[c.1,q.1],by linarith[c.2,q.2]⟩
   have M:aq (-2*B*O*(n:ℂ))=1:=by simpa only[Int.cast_neg,mul_neg,neg_mul] using bW (-n)
   have N:=r ((y:ℂ)*O) (by rw[mul_comm,cI];exact H.1) (by rw[mul_comm,cI];exact H.2)
   simp only[h,zero_add,add_comm (1:ℂ),N,mul_add,mul_one,exp_add,M]
 have D:∀ y:ℝ,(∫ x in 0..1,h ((x:ℂ)+(y:ℂ)*O))=aq (2*B*n*y) *∫ x in 0..1,g (x+O*y)*aq
   (-2*B*O*n*x):=fun y=>by
  rw[<-dz];refine bc fun x _=>?_;simp only[h,aq,mul_comm (y:ℂ) O];rw[df,<-exp_add];congr 2
  linear_combination (-2*(B:ℂ)*n*y)*I_sq
 have v:(O*(y1:ℂ)).re=0∧(1+O*(y2:ℂ)).re=1 ∧(O*(y1:ℂ)).im=y1∧(1+O*(y2:ℂ)).im=y2:=by simp
 simp only[v.1,v.2.1,v.2.2.1,v.2.2.2,ofReal_zero,c5,o,D] at l
 exact sub_eq_zero.mp (add_right_cancel (b:=O • ∫ y in y1..y2,h (0+(y:ℂ)*O)) (by simpa using l))
private lemma dX (p : ℕ) {α : ℝ} (l : 0 < α) : Summable fun n:ℕ=>((n:ℝ)+1)^p*aa (-α *
 n) := by
 refine of_nonneg_of_le (fun n=>ej n p _) (fun n=>?_) (((summable_geometric_of_lt_one (aI _)
  (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (half_pos l)))).congr fun n =>(Real.exp_nat_mul _
  n).symm).mul_left ((p.factorial:ℝ)*(2/α)^p*aa (α/2)))
 have c:=Real.pow_div_factorial_le_exp (α/2*(n+1)) (ah (half_pos l).le (dJ n)) p
 rw[mul_pow,div_le_iff₀ (Nat.cast_pos.mpr p.factorial_pos)] at c
 have h:(α/2)^p*(2/α)^p=1:=by rw[<-mul_pow,div_mul_div_cancel₀ two_ne_zero,div_self l.ne',one_pow]
 have o:((n:ℝ)+1)^p≤p.factorial*(2/α)^p*aa (α/2*(n+1)):=by
  rw[show((n:ℝ)+1)^p=(α/2)^p*(n+1)^p*(2/α)^p by
   rw[mul_right_comm,h,one_mul]]
  exact(cw c (pow_nonneg (div_nonneg zero_le_two l.le) p)).trans_eq (by ring1)
 refine(cw o (aI _)).trans_eq ?_;dsimp only[aa]
 rw[aW _ (Real.exp _),<-bJ,show α/2*((n:ℝ)+1) + -α*n =α/2+(n:ℝ) * -(α/2) by ring1,bJ];ring1
private noncomputable def bX (F : ao -> ℂ) (y : cy) (t : bQ) : ℂ :=
 aq (2*B*(t.1*y.1+t.2.1*y.2.1+t.2.2*y.2.2)) *∫ x0 in 0..1,∫ x1 in 0..1,∫ x2 in
  0..1,F (x0+O*y.1,x1+O*y.2.1,x2+O*y.2.2) *aq (-2*B*O*(t.1*x0 +
  t.2.1*x1+t.2.2*x2))
private noncomputable def aJ (F : ao -> ℂ) (t : bQ) : ℂ:=bX F (1,0,1) t
private lemma ix (φ : C(dB (Fin 3), ℂ)) : (∫ u,φ u) = ∫ x0 in 0..1,∫ x1 in 0..1,∫ x2 in 0..1,
   φ fun i=>(![x0,x1,x2] i:dW) := by
 have c:∀{n:ℕ}(z:dW),bl fun v:dB (Fin n) =>(Fin.cons z v:dB (Fin (n+1))):=fun {n} z =>
   continuous_pi (Fin.cases av fun j=>continuous_apply j)
 have l:∀{n:ℕ}(o:C(dB (Fin (n+1)),ℂ)),(∫ u,o u)=∫ x in 0..1,∫ v:dB (Fin n),o (Fin.cons (x:dW)
   v):=fun {n} o=>by
  let e:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>dW) 0).symm
  have h:=(volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>dW) 0).symm
  have A:bl (o ∘ e):=o.continuous.comp (continuous_pi (Fin.cases continuous_fst fun
   j=>(continuous_apply j).comp continuous_snd))
  rw[<-h.integral_comp'];refine(integral_prod _ (A.integrable_of_hasCompactSupport
   (HasCompactSupport.of_compactSpace _))).trans ?_
  have q:=AddCircle.integral_preimage (T:=(1:ℝ)) (0:ℝ) fun z:dW =>∫ v:dB (Fin n),o (e (z,v))
  rw[zero_add,<-intervalIntegral.integral_of_le zero_le_one] at q
  exact q.symm.trans (bc fun x _=>integral_congr_ae (dr fun v=>Y o (funext fun
   i=>Fin.cases rfl (fun _=>rfl) i)))
 rw[l φ];refine bc fun x0 _=>?_
 refine(l (n:=1) ⟨_,φ.continuous.comp (c x0)⟩).trans (bc fun x1 _=>?_)
 refine(l (n:=0) ⟨_,(φ.continuous.comp (c x0)).comp (c x1)⟩).trans ?_;refine bc fun x2 _=>?_
 refine(integral_congr_ae (dr fun u:dB (Fin 0)=>Y (fun w=>φ (Fin.cons ↑x0 (Fin.cons ↑x1
  (Fin.cons ↑x2 w)))) (Subsingleton.elim u elim0))).trans ?_
 rw[MeasureTheory.integral_const,measureReal_def,volume_pi,Measure.pi_univ,univ_eq_empty,prod_empty,
  ENNReal.toReal_one,one_smul]
 exact Y φ (funext fun | 0 | 1 | 2=>rfl)
private lemma e_ {x0 x1 x2 y0 y1 y2 : ℝ} (h : 0 < y0 ∧ 0 < y2 ∧ y1 ^ 2 < y0 * y2) :
  af ((x0 : ℂ) + O * y0, (x1 : ℂ) + O * y1, (x2 : ℂ) + O * y2) := by
 simpa only[af,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
  Complex.I_re,Complex.I_im,one_mul,mul_zero,zero_add] using h
private lemma iy {k : ℕ} {F : ao -> ℂ} (l : bL k F)
  (Q : ∀ z0 z1 z2, af (z0, z1, z2) -> F (z0, z1, z2 + 1) = F (z0, z1, z2)) :
  (∀ y : cy, 0 < y.1 ∧ 0 < y.2.2 ∧ y.2.1 ^ 2 < y.1 * y.2.2 -> ∀ t, bX F y t = aJ F t) ∧
  (∀ t : bQ, aJ F (t.2.2, t.2.1, t.1) = aJ F t) := by
 let v (y:cy) (t:bQ) (x0 x1 x2:ℝ):=F (x0+O*y.1,x1+O*y.2.1,x2+O*y.2.2) *aq
  (-2*B*O*(t.1*x0+t.2.1*x1+t.2.2*x2))
 have J (x0 x1 x2:ℝ) {y:cy} (hy:0<y.1∧0<y.2.2∧y.2.1^2<y.1*y.2.2) :
   af ((x0:ℂ)+O*y.1,(x1:ℂ)+O*y.2.1,(x2:ℂ)+O*y.2.2):=by
  simpa only[O,af,add_im,Complex.ofReal_im,mul_im,Complex.I_re,Complex.I_im,ofReal_re,zero_mul,
   one_mul,zero_add,add_zero] using hy
 have Z:∀ y:cy,0<y.1∧0<y.2.2∧y.2.1^2<y.1*y.2.2->∀ t,bl fun p:cy=>v y t p.1 p.2.1 p.2.2:=fun y
   hy t =>
  let r0:bl fun p:cy=>(p.1:ℂ):=bM.comp continuous_fst
  let r1:bl fun p:cy=>(p.2.1:ℂ):=bM.comp continuous_snd.fst
  let r2:bl fun p:cy=>(p.2.2:ℂ):=bM.comp continuous_snd.snd
  ((fw l.1 l.2.1).comp_continuous ((r0.add av).prodMk
   ((r1.add av).prodMk (r2.add av))) fun p=>J p.1 p.2.1 p.2.2 hy).mul
   (cV.comp (av.mul
    (((av.mul r0).add (av.mul r1)).add (av.mul r2))))
 have E:∀{φ:ℝ->ℝ->ℂ},bl φ.uncurry ->(∫ a in 0..1,∫ b in 0..1,φ a b) =∫ b in 0..1,∫ a in 0..1,φ a
   b:=fun u7 =>
  intervalIntegral_intervalIntegral_swap ((u7.continuousOn.integrableOn_compact (isCompact_uIcc.prod
   isCompact_uIcc)).mono_set (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))
 have h4:∀(p d:ℂ × ℂ × ℂ) (z:ℂ),af p → DifferentiableAt ℂ (fun w=>F (p+(w-z)•d)) z:=fun p d z h =>
   DifferentiableAt.comp (f:=fun y:ℂ=>y-z) (g:=fun t:ℂ=>F (p+t•d)) z
   (by rw[sub_self];exact l.1 p d h) (differentiableAt_id.sub_const z)
 have G:∀ a b c1 c2:ℝ,0<a->0<c1->0<c2->b^2<a*c1->b^2<a*c2 ->∀ t,bX F (a,b,c1) t=bX F (a,b,c2)
   t:=fun a b c1 c2 ha _ _ h1 h2 t=>by
  have hrw:∀ c:ℝ,bX F (a,b,c) t=aq (2*B*(t.1*a+t.2.1*b)) *∫ x0 in 0..1,∫ x1 in 0..1,aq
    (-2*B*O*(t.1*x0+t.2.1*x1)) *(aq (2*B*t.2.2*c)*∫ x2 in 0..1,F (x0+O*a,x1+O*b,x2+O*c)
    *
       aq (-2*B*O*t.2.2*x2)):=fun c=>by
   rw[bX];dsimp only[aq]
   rw[show(2:ℂ)*B*(t.1*a+t.2.1*b+t.2.2*c) =2*B*(t.1*a+t.2.1*b)+2*B*t.2.2*c by ring1,exp_add,aW,<-dz]
   refine Y _ (bc fun x0 _=>?_);rw[<-dz];refine bc fun x1 _=>?_;simp_rw[<-dz];refine bc fun x2 _=>?_
   rw[show -2*(B:ℂ)*O*(t.1*x0+t.2.1*x1+t.2.2*x2) = -2*B*O*(t.1*x0+t.2.1*x1) +
    -2*B*O*t.2.2*x2 by ring1,
    exp_add];ring1
  have h5:∀ x0 x1:ℝ,∀ z:ℂ,b^2/a<z.im->af ((x0:ℂ)+O*a,(x1:ℂ)+O*b,z):=fun _ _ _ hz=>by
   have H:=(div_lt_iff₀' ha).mp hz
   exact⟨(dg _ a).symm▸ha,pos_of_mul_pos_right ((sq_nonneg b).trans_lt H) ha.le,
    by dsimp only;rw[dg,dg];exact H⟩
  rw[hrw c1,hrw c2];refine Y _ (bc fun x0 _=>bc fun x1 _=>Y _ <|
    gw (a:=b^2/a) (b:=max c1 c2+1) (g:=fun z=>F (x0+O*a,x1+O*b,z)) (fun z hz _=>(h4
     ((x0:ℂ)+O*a,(x1:ℂ)+O*b,z) (0,0,1) z (h5 x0 x1 z hz)).congr_of_eventuallyEq (dr fun _=>Y
     F (by simp only[Prod.mk_add_mk,Prod.smul_mk,ct,mul_zero,mul_one,add_zero,add_sub_cancel])))
     (fun z hz _=>Q _ _ _ (h5 x0 x1 z hz)) t.2.2
     ⟨(div_lt_iff₀' ha).mpr h1,lt_add_of_le_of_pos (le_max_left c1 c2) one_pos⟩
     ⟨(div_lt_iff₀' ha).mpr h2,lt_add_of_le_of_pos (le_max_right c1 c2) one_pos⟩)
 have o:∀ y:cy,0<y.1∧0<y.2.2∧y.2.1^2<y.1*y.2.2->∀ t,bX F (y.2.2,y.2.1,y.1) (t.2.2,t.2.1,
   t.1)=bX F y t:=fun y hy t=>by
  have hc:=Z y hy t;refine congrArg₂ (· * ·) (by dsimp only[aq];congr 2;ring1) (Eq.symm ?_)
  rw[bc fun x0 _=>E (φ:=fun x1 x2=>v y t x0 x1 x2) (hc.comp
    (av.prodMk continuous_id)),
   E (φ:=fun x0 x2=>∫ x1 in 0..1,v y t x0 x1 x2)
    (continuous_parametric_intervalIntegral_of_continuous' (f:=fun(p:ℝ×ℝ) x1=>v y t p.1 x1 p.2)
    (hc.comp ((continuous_fst.comp continuous_fst).prodMk
     (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))) 0 1),
   bc fun x2 _=>E (φ:=fun x0 x1=>v y t x0 x1 x2) (hc.comp
     (continuous_fst.prodMk (continuous_snd.prodMk av)))]
  exact bc fun x2 _=>bc fun x1 _=>bc fun x0 _=>by
    simp only[v,(l.2.2 ((x0:ℂ)+O*y.1,(x1:ℂ)+O*y.2.1,(x2:ℂ)+O*y.2.2) (e_ hy)).2.2.1];congr 2;ring1
 have zO:∀ a b1 b2:ℝ,0<a → b1^2<a^2 → b2^2<a^2→∀ t,bX F (a,b1,a) t=bX F (a,b2,a) t:=fun a b1 b2 ha
   h1 h2 t=>by
  have hrw:∀ b:ℝ,b^2<a^2->bX F (a,b,a) t=aq (2*B*(t.1*a+t.2.2*a))*∫ x0 in 0..1,∫ x2 in 0..1,
    aq (-2*B*O*(t.1*x0+t.2.2*x2))*(aq (2*B*t.2.1*b) *∫ x1 in 0..1,F (x0+O*a,x1+O*b,
    x2+O*a) *
       aq (-2*B*O*t.2.1*x1)):=fun b hb=>by
   have hc:=Z (a,b,a) ⟨ha,ha,by rw[<-sq];exact hb⟩ t;rw[bX];dsimp only[aq]
   rw[show(2:ℂ)*B*(t.1*a+t.2.1*b+t.2.2*a) =2*B*(t.1*a+t.2.2*a)+2*B*t.2.1*b by ring1,exp_add,aW,<-dz]
   refine Y _ (bc fun x0 _=>?_)
   rw[E (φ:=fun x1 x2=>v (a,b,a) t x0 x1 x2) (hc.comp (av.prodMk continuous_id)),<-dz]
   refine bc fun x2 _=>?_;simp_rw[<-dz];refine bc fun x1 _=>?_;dsimp only[v,aq]
   rw[show -2*(B:ℂ)*O*(t.1*x0+t.2.1*x1+t.2.2*x2) = -2*B*O*(t.1*x0+t.2.2*x2) +
    -2*B*O*t.2.1*x1 by ring1,
    exp_add];ring1
  rw[hrw b1 h1,hrw b2 h2];refine Y _ (bc fun x0 _=>bc fun x2 _=>Y _ <|
    gw (a:=-a) (b:=a) (g:=fun z=>F (x0+O*a,z,x2+O*a)) (fun z h1z h2z=>(h4 ((x0:ℂ)+O*a,z,
     (x2:ℂ)+O*a) (0,1,0) z
      ⟨(dg _ a).symm▸ha,(dg _ a).symm▸ha,by
       dsimp only;rw[dg,dg];nlinarith only[h1z,h2z]⟩).congr_of_eventuallyEq
      (dr fun _=>Y F (by
       simp only[Prod.mk_add_mk,Prod.smul_mk,ct,mul_zero,mul_one,add_zero,add_sub_cancel])))
     (fun z h1z h2z=>(l.2.2 ((x0:ℂ)+O*a,z,(x2:ℂ)+O*a)
      ⟨(dg _ a).symm▸ha,(dg _ a).symm▸ha,by
       dsimp only;rw[dg,dg];nlinarith only[h1z,h2z]⟩).2.1)
     t.2.1 (abs_lt.mp (abs_lt_of_sq_lt_sq h1 ha.le))
     (abs_lt.mp (abs_lt_of_sq_lt_sq h2 ha.le)))
 have r:∀ y:cy,0<y.1∧0<y.2.2∧y.2.1^2<y.1*y.2.2 →∀ t,bX F y t=aJ F t:=fun⟨y1,y12,y2⟩ ⟨h1,h2,
   h12⟩ t=>by
  let A:=max 1 (max (y12^2/y1+1) (|y12| + 1));have q:0<A:=lt_max_of_lt_left one_pos
  have L:y12^2<y1*A:=(div_lt_iff₀' h1).mp <|(lt_add_one _).trans_le ((le_max_left _ _).trans
   (le_max_right _ _))
  have u0:y12^2<A*A:=by
   have M:=abs_nonneg y12;have P:=sq_abs y12
   have ab:|y12| + 1≤A:=(le_max_right _ _).trans (le_max_right _ _);nlinarith only[M,P,ab]
  have N:∀ a1 a2 b c,0<a1→0<a2→0<c → b^2<a1*c → b^2<a2*c → bX F (a1,b,c) t=bX F (a2,b,c) t:=fun a1
    a2 b c p1 p2 pc q1 q2 =>
   (o (c,b,a1) ⟨pc,p1,by linarith only[q1]⟩ (t.2.2,t.2.1,t.1)).trans ((G c b a1 a2 pc p1 p2
    (by linarith only[q1]) (by linarith only[q2]) _).trans (o (c,b,a2) ⟨pc,p2,
    by linarith only[q2]⟩ (t.2.2,t.2.1,t.1)).symm)
  exact(G y1 y12 y2 A h1 h2 q h12 L t).trans <|(N y1 A y12 A h1 q q L u0).trans <|(zO A y12 0 q
   (by rwa[sq A]) (by simp[q]) t).trans <|
   (G A 0 A 1 q q one_pos (by rw[zero_pow (by norm_num1)];exact mul_pos q q)
    (by linarith only[q]) t).trans
   (N A 1 0 1 q one_pos one_pos (by linarith only[q]) (by norm_num1))
 exact⟨r,o (1,0,1) ⟨one_pos,one_pos,by norm_num1⟩⟩
private lemma eF {k : ℕ} {F : ao -> ℂ} (A : bL k F) : (∀ y:cy,0 < y.1∧0 < y.2.2∧y.2.1
 ^ 2 < y.1*y.2.2 -> ∀ t,bX F y t=aJ F t)∧(∀ t,aJ F t≠0 -> 0 ≤ t.1∧0 ≤ t.2.2∧t.2.1^2
 ≤ 4*t.1*t.2.2)∧(∀ t:bQ,aJ F (t.2.2,t.2.1,t.1)=aJ F t∧aJ F (t.1,-t.2.1,t.2.2) =
 aJ F t∧aJ F (t.1-t.2.1+t.2.2,t.2.1-2*t.2.2,t.2.2)=aJ F t)∧(∀ yO,af yO -> HasSum
 (fun t:bQ=>aJ F t*aq (2*B*O*(t.1 * yO.1+t.2.1 * yO.2.1+t.2.2 * yO.2.2))) (F yO))
 ∧ (∀ {y1 y2:ℝ},0 < y1 -> 0 < y2 -> ∃ M:ℝ,0 ≤ M∧∀ t:bQ,‖aJ F t‖ ≤ M*aa (2*B*(t.1
 * y1+t.2.2*y2))) := by
 have Q:∀ z0 z1 z2,af (z0,z1,z2)->F (z0,z1,z2+1)=F (z0,z1,z2):=fun z0 z1 z2 h=>((A.2.2 (z0,z1,
  z2+1) (it h)).2.2.1.symm.trans
   (A.2.2 (z2,z1,z0) ⟨h.2.1,h.1,by linarith only[h.2.2]⟩).1).trans (A.2.2 _ h).2.2.1
 have R:∀(x:ℂ) (m:ℤ),aq x=aq (x+2*B*O*m):=fun x m=>by dsimp only[aq];rw[exp_add,bW,mul_one]
 rcases iy A Q with⟨am,b4⟩
 have a5:∀(y:cy) {c M:ℝ},0<c → bO c (O*y.1,O*y.2.1,O*y.2.2) →(∀ yO,bO c yO→‖F
   yO‖≤M)->∀ t:bQ,
   ‖aJ F t‖≤M*aa (2*B*(t.1*y.1+t.2.1*y.2.1+t.2.2*y.2.2)) :=
  fun y {c M} hc a2 hbM t=>by
   rw[<-am y (by simpa[af] using fm hc.le a2) t,bX,norm_mul,norm_exp,mul_comm M,
    show(2*(B:ℂ)*(t.1*y.1+t.2.1*y.2.1+t.2.2*y.2.2)).re =2*B*(t.1*y.1+t.2.1*y.2.1+t.2.2*y.2.2)
    by simp]
   have h1:∀{g:ℝ->ℂ},(∀ x,‖g x‖≤M)->‖∫ x in 0..1,g x‖≤M:=fun hg=>by
    simpa using norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1) fun x _=>hg x
   refine aE (h1 fun N=>h1 fun x1=>h1 fun x2=>?_) (aI _)
   rw[norm_mul,norm_exp,show(-2*(B:ℂ)*O *
    (t.1*N+t.2.1*x1+t.2.2*x2)).re=0 by simp[mul_re,mul_im],
    Real.exp_zero,mul_one]
   exact hbM _ (by simpa only[bO,add_im,ofReal_im,zero_add] using a2)
 have J:∀{y1 y2:ℝ},0<y1->0<y2->∃ M:ℝ,0≤M∧∀ t:bQ,‖aJ F t‖≤M*aa (2*B*(t.1*y1+t.2.2*y2)):=fun {y1
   y2} h1 h2=>by
  let c:=min (min y1 y2) (y1*y2)/2;have hc:0<c:=half_pos (lt_min (lt_min h1 h2) (mul_pos h1 h2))
  rcases A.2.1 c hc with⟨M,hM,hb⟩
  have b0:c< min y1 y2:=
   (half_lt_self (lt_min (lt_min h1 h2) (mul_pos h1 h2))).trans_le (min_le_left _ _)
  have l1:=b0.trans_le (min_le_left _ _);have l2:=b0.trans_le (min_le_right _ _)
  exact⟨M,hM,fun t=>by
   simpa using a5 (y1,0,y2) hc
    ⟨(cI y1).symm▸l1,(cI y2).symm▸l2,by
      dsimp only;rw[cI 0,cI y1,cI y2,zero_pow two_ne_zero]
      exact mul_pos (sub_pos.2 l1) (sub_pos.2 l2)⟩
    hb t⟩
 have a4:∀ t:bQ,aJ F t≠0 ->0≤t.1∧0≤t.2.2∧t.2.1^2≤4*t.1*t.2.2:=fun t bd=>by
  rcases t with⟨n1,r,n2⟩;rcases A.2.1 (1/2) (by norm_num1) with⟨M,_,hbM⟩
  have a1:∀ u v:ℝ,0≤n1*u^2+r*u*v+n2*v^2:=fun u v=>by
   by_contra hn;set q:ℝ:=n1*u^2+r*u*v+n2*v^2
   refine bd (norm_eq_zero.mp<|le_antisymm (ge_of_tendsto (f:=fun s:ℝ=>M*aa (2*B*(n1+n2))*aa
    (2*B*q*s))
    (by
     simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
     (mul_neg_of_pos_of_neg fv (lt_of_not_ge hn))
     tendsto_id)).const_mul _) ?_) (aU _))
   filter_upwards [Filter.eventually_gt_atTop (0:ℝ)] with s hs
   refine(a5 (1+s*u^2,s*u*v,1+s*v^2) (by norm_num1) ?_ hbM _).trans_eq
    (by simp only[aa,aW,<-bJ,q];congr 2;ring1)
   simp only[bO,mul_im,Complex.I_re,Complex.I_im,ofReal_re,zero_mul,one_mul,zero_add]
   exact⟨by have h0:=ah hs.le (sq_nonneg u);linarith only[h0],
    by have h0:=ah hs.le (sq_nonneg v);linarith only[h0],
    by have h0:=ah hs.le (add_nonneg (sq_nonneg u) (sq_nonneg v))
       rw[show (1+s*u^2-1/2)*(1+s*v^2-1/2)=1/4+s*(u^2+v^2)/2+(s*u*v)^2 by ring1]
       linarith only[h0]⟩
  have hn1:0≤n1:=by exact_mod_cast(by linarith only[a1 1 0]:(0:ℝ)≤n1)
  refine⟨hn1,by exact_mod_cast(by linarith only[a1 0 1]:(0:ℝ)≤n2),?_⟩
  by_cases h0:n1=0
  · subst h0
    have b5:(r:ℝ)=0:=ds fun hr=>by
     have:=a1 (-((n2:ℝ)+1)/r) 1;simp[mul_div_cancel₀ _ hr] at this;linarith only[this]
    simp[show r=0 by exact_mod_cast b5]
  · have b2:(0:ℝ)<n1:=Int.cast_pos.mpr (by omega)
    exact_mod_cast show(r:ℝ)^2≤4*n1*n2 by
     have hq:0≤(n1:ℝ)*(4*n1*n2-r^2):=by have h1:=a1 (-r) (2*n1);linarith only[h1]
     exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hq b2)
 have o:∀(g:ℝ->ℂ) (d:ℝ),Periodic g 1 ->(∫ u in 0..1,g u)=∫ u in 0..1,g (u+d):=fun g d hg=>by
  rw[intervalIntegral.integral_comp_add_right,zero_add,add_comm (1:ℝ) d]
  simpa[zero_add] using (hg.intervalIntegral_add_eq d 0).symm
 have H:∀ n1 r n2:ℤ,aJ F (n1,-r,n2)=aJ F (n1,r,n2):=fun n1 r n2=>by
  simp only[aJ,bX,cast_neg,neg_mul,ofReal_zero,mul_zero,add_zero,c5,mul_one]
  refine Y _ (bc fun N _=>?_)
  rw[<-show ∀ g:ℝ->ℂ,(∫ u in 0..1,g (1-u))=∫ u in 0..1,g u from fun g =>
   by simp[intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) g 1]]
  refine bc fun x1 _=>bc fun x2 _=>?_
  rw[show((1-x1:ℝ):ℂ) = -(x1:ℂ)+1 by
   push_cast;ring1,
   (A.2.2 _ (fW (eE N x1 x2))).2.1,
   (A.2.2 _ (eE N x1 x2)).2.2.2.1]
  exact Y (_ * ·) ((R _ r).trans (by congr 1;ring1)).symm
 have W:∀ n1 r n2:ℤ,aJ F (n1+r+n2,r+2*n2,n2)=aJ F (n1,r,n2):=fun n1 r n2=>by
   rw[aJ,<-am (1,1,2) ⟨one_pos,two_pos,by norm_num1⟩ (n1,r,n2)]
   refine congrArg₂ (· * ·) (by congr 1;push_cast;ring1) (Eq.symm ?_);refine bc fun N _=>?_
   rw[o _ N fun u=>bc fun x2 _=>by
    rw[show((u+1:ℝ):ℂ)+O*(1:ℝ)=((u:ℂ)+O*(1:ℝ))+1 by
     push_cast;ring1,(A.2.2 _ (gu N u x2)).2.1]
    exact Y (_ * ·) ((R _ (-r)).trans (by congr 1;push_cast;ring1)).symm]
   refine bc fun x1 _=>?_
   rw[o _ (2*x1+N) fun v=>by
    rw[show((v+1:ℝ):ℂ)+O*(2:ℝ)=((v:ℂ)+O*(2:ℝ))+1 by
     push_cast;ring1,Q _ _ _ (gu _ _ _)]
    exact Y (_ * ·) ((R _ (-n2)).trans (by congr 1;push_cast;ring1)).symm]
   refine bc fun x2 _=>congrArg₂ (· * ·) ?_ (by push_cast;congr 1;ring1)
   simp only[c5,ofReal_zero,Complex.ofReal_ofNat,mul_one,mul_zero,add_zero]
   rw[show F ((N:ℂ)+O,((x1+N:ℝ):ℂ)+O,((x2+(2*x1+N):ℝ):ℂ)+O*2)=F ((N:ℂ)+O,
     (x1:ℂ)+N+O,(x2:ℂ)+2*x1+N+O*2) from
    Y F (bg rfl (bg (by push_cast;ring1) (by push_cast;ring1))),
    ← @iw _ _ A ((N:ℂ)+O,(x1:ℂ)+N+O,(x2:ℂ)+2*x1+N+O*2) (by norm_num[af])]
   exact Y F (bg rfl (bg (by ring1) (by ring1)))
 refine⟨am,a4,fun⟨n1,r,n2⟩ =>⟨b4 _,H n1 r n2,by
   rw[<-H _ (r-2*n2) _,show -(r-2*n2) = -r+2*n2 by
    ring1,
    show n1-r+n2=n1 + -r+n2 by ring1,W n1 (-r) n2,H]⟩,fun yO zB=>?_,J⟩
 let a0 (x:Fin 3->ℝ):dB (Fin 3):=fun i=>(x i:dW)
 let g (x:Fin 3->ℝ):ℂ:=F (x 0+O*yO.1.im,x 1+O*yO.2.1.im,x 2+O*yO.2.2.im)
 have D:∀ x y,a0 x=a0 y->g x=g y:=fun x y b9=>by
  choose m hm using fun i=>show ∃ m:ℤ,x i=y i+m by
   rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp (congrFun b9 i)) with⟨m,h⟩
   exact⟨-m,by rw[zsmul_eq_mul,mul_one] at h;push_cast;linarith⟩
  have zp:∀(φ:ℝ→ℂ),(∀ r:ℝ,φ (r+1)=φ r)→∀(a:ℤ) (r:ℝ),φ (r+a)=φ r:=fun φ hp a r=>Int.induction_on a
   (by simp) (fun n ih=>by rw[cast_add,Int.cast_one,<-add_assoc,hp,ih]) (fun n ih=>by
     rw[Int.cast_sub,Int.cast_one,<-hp (r+(_-1)),add_assoc,sub_add_cancel,ih])
  dsimp only[g]
  rw[hm 0,zp (fun r=>F (r+O*yO.1.im,x 1+O*yO.2.1.im,x 2+O*yO.2.2.im))
    (fun r=>by simpa[add_right_comm] using (A.2.2 ((r:ℂ)+O*yO.1.im,
     (x 1:ℂ)+O*yO.2.1.im,(x 2:ℂ)+O*yO.2.2.im) (e_ zB)).1) _ _,
   hm 1,zp (fun r=>F (y 0+O*yO.1.im,r+O*yO.2.1.im,x 2+O*yO.2.2.im))
    (fun r=>by simpa[add_right_comm] using (A.2.2 ((y 0:ℂ)+O*yO.1.im,
     (r:ℂ)+O*yO.2.1.im,(x 2:ℂ)+O*yO.2.2.im) (e_ zB)).2.1) _ _,
   hm 2,zp (fun r=>F (y 0+O*yO.1.im,y 1+O*yO.2.1.im,r+O*yO.2.2.im)) (fun r=>by
     have:=Q ((y 0:ℂ)+O*yO.1.im) ((y 1:ℂ)+O*yO.2.1.im)
      ((r:ℂ)+O*yO.2.2.im) (e_ zB)
     simpa[add_right_comm] using this) _ _]
 have a6:Topology.IsQuotientMap a0:=IsOpenMap.isQuotientMap (IsOpenMap.piMap (fun
  _=>QuotientAddGroup.isOpenMap_coe) (dr fun _=>mk_surjective))
  (continuous_pi fun i=>continuous_coinduced_rng.comp (continuous_apply i)) fun u=>⟨fun
  i=>(mk_surjective (u i)).choose,funext fun i=>(mk_surjective (u i)).choose_spec⟩
 let fT:C(dB (Fin 3),ℂ) :=⟨fun u=>g fun i=>(equivIoc 1 0 (u i)).1,a6.continuous_iff.mpr
  <|((fw A.1 A.2.1).comp_continuous
   (let r (i:Fin 3) (c:ℂ):bl fun x:Fin 3->ℝ=>(x i:ℂ)+c:=(bM.comp (continuous_apply i)).add av
    (r 0 _).prodMk ((r 1 _).prodMk (r 2 _))) fun _=>e_ zB).congr fun
  x=>D x _<|funext fun i =>((equivIoc 1 0).symm_apply_apply (x i:dW)).symm⟩
 have h6:∀ x,fT (a0 x)=g x:=fun _=>D _ _ (funext fun _=>(equivIoc 1 0).symm_apply_apply _)
 let zU:bQ ≃ (Fin 3->ℤ) :=⟨fun t=>![t.1,t.2.1,t.2.2],fun v=>(v 0,v 1,v 2),fun⟨_,_,_⟩=>rfl,
   fun _=>funext fun | 0 | 1 | 2=>rfl⟩
 have a7:∀ t,mFourierCoeff fT (zU t) =
   aJ F t*aq (-2*B*(t.1*yO.1.im+t.2.1*yO.2.1.im+t.2.2*yO.2.2.im)) :=
  fun t=>by
   rw[<-am (yO.1.im,yO.2.1.im,yO.2.2.im) zB t,bX,mul_right_comm];dsimp only[aq]
   rw[<-exp_add,neg_mul,neg_mul,add_neg_cancel,exp_zero,one_mul,mFourierCoeff]
   refine Eq.trans (by
    simp_rw[ct];exact Y (MeasureTheory.integral · _) (Y Measure.pi (funext fun _=>by
      have h:=AddCircle.volume_eq_smul_haarAddCircle (T:=(1:ℝ))
      rw[ENNReal.ofReal_one,one_smul] at h;exact h.symm)))
    ((ix (mFourier (-zU t)*fT)).trans <|bc fun N _=>bc fun x1 _=>bc fun x2 _=>?_)
   change mFourier (-zU t) (a0 ![N,x1,x2])*fT (a0 ![N,x1,x2])=_;rw[h6,mul_comm];refine Y (_ * ·) ?_
   simp only[mFourier,ContinuousMap.coe_mk,prod_univ_three,Pi.neg_apply,a0,fourier_coe_apply,c5,
    div_one,zU,coe_fn_mk,aB,aH,<-exp_add];congr 1;push_cast;ring1
 have P:Summable (mFourierCoeff fT):=by
  rw[<-zU.summable_iff]
  obtain⟨yD,h9,a2,hq⟩:=fo (Z:=(O*((yO.1.im/2:ℝ):ℂ),O*((yO.2.1.im/2:ℝ):ℂ),
   O*((yO.2.2.im/2:ℝ):ℂ))) ⟨(cI _).symm▸half_pos zB.1,(cI _).symm▸half_pos zB.2.1,
   by dsimp only;rw[cI,cI,cI,div_pow,div_mul_div_comm];linarith only[zB.2.2]⟩
  rcases A.2.1 yD h9 with⟨M,hM,hbM⟩;let V:=2*B*yD;have u8:0<V:=mul_pos (mul_pos two_pos pi_pos) h9
  let l (t:bQ):ℝ:=if 0≤t.1∧0≤t.2.2 ∧ |t.2.1| ≤ 2*(t.1+t.2.2) then M*aa (-V*(t.1+t.2.2)) else 0
  have a8 (t:bQ):0≤l t:=by dsimp only[l];split_ifs<;>[exact ah hM (aI _);exact le_rfl]
  have zY:Summable l:=by
   let ep:(ℤ×ℤ)×ℤ ≃ bQ:=⟨fun p=>(p.1.1,p.2,p.1.2),fun t=>((t.1,t.2.2),t.2.1),fun⟨⟨_,_⟩,_⟩=>rfl,
    fun⟨_,_,_⟩=>rfl⟩
   rw[<-ep.summable_iff]
   refine(summable_prod_of_nonneg fun _=>a8 _).mpr ⟨fun⟨a,
    b⟩=>(hasSum_sum_of_ne_finset_zero (f:=fun r=>l (a,r,b)) (s:=Icc (-2*(|a| + |b|)) (2*(|a| +
    |b|))) fun r hr=>ad fun h=>hr (mem_Icc.mpr<|by
       have:=abs_le.mp h.2.2;dsimp only at this
       have:=le_abs_self a;have:=le_abs_self b;omega)).summable,?_⟩
   have h1:=dX 1 u8
   have b3:Injective fun ab:ℕ×ℕ=>((ab.1:ℤ),(ab.2:ℤ)) :=
    fun⟨_,_⟩ ⟨_,_⟩ h=>by simp only[cn,Nat.cast_inj] at h;exact bg h.1 h.2
   refine(Injective.summable_iff b3 fun⟨u,v⟩ bd=>by
    by_cases h:0≤u∧0≤v
    · lift u to ℕ using h.1;lift v to ℕ using h.2;exact absurd ⟨(u,v),rfl⟩ bd
    · exact(aC fun _=>ad fun h'=>h ⟨h'.1,h'.2.1⟩).trans tsum_zero).mp <|
    of_nonneg_of_le (fun _=>tsum_nonneg fun _=>a8 _) (fun⟨a,b⟩=>?_)
     ((h1.mul_of_nonneg h1 (fun n=>ej n _ _) fun n=>ej n _ _).mul_left (5*M))
   let K:ℤ:=2*(a+b);change (∑' r:ℤ,l (a,r,b))≤_
   rw[tsum_eq_sum (s:=Icc (-K) K) fun r hr=>ad fun h=>hr (mem_Icc.mpr (abs_le.mp h.2.2))]
   refine((sum_le_sum fun r _=>show l (a,r,b)≤M*aa (-V*(a+b)) by
    dsimp only[l];split_ifs<;>[exact le_rfl;exact ah hM (aI _)]).trans_eq
    (by rw[sum_const,nsmul_eq_mul])).trans ?_
   rw[show aa (-V*((a:ℝ)+b))=aa (-V*a)*aa (-V*b) by
    dsimp only[aa];rw[<-bJ];congr 1;ring1]
   refine(cw (show((Icc (-K) K).card:ℝ) ≤5*(a+1)*(b+1) by
    rw[show(Icc (-K) K).card=4*(a+b)+1 by rw[Int.card_Icc];omega];push_cast
    have h0:=ah (aT a) (aT b)
    linarith only[h0,aT a,aT b]) (ah hM (ah (aI _) (aI _)))).trans_eq
    (by simp only[pow_one];ring1)
  refine of_norm_bounded zY fun⟨n1,r,n2⟩=>?_
  by_cases h0:aJ F (n1,r,n2)=0
  · simpa only[comp_apply,a7,h0,zero_mul,norm_zero] using a8 (n1,r,n2)
  rcases a4 _ h0 with⟨hn1,a3,a9⟩;dsimp only at hn1 a3 a9
  simp only[comp_apply,a7,norm_mul,norm_exp,l,ai (show 0≤n1∧0≤n2 ∧ |r| ≤ 2*(n1+n2) from⟨hn1,
   a3,abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith only[hn1,a3,a9]) (by omega))⟩)]
  refine(cw (a5 (yO.1.im/2,yO.2.1.im/2,yO.2.2.im/2) h9 a2 hbM _) (aI _)).trans ?_
  dsimp only[aa];rw[aW,<-bJ];refine aE (bq ?_) hM
  have h7:(0:ℝ)≤n1:=(by exact_mod_cast hn1);have u3:(0:ℝ)≤n2:=by exact_mod_cast a3
  have u4:(r:ℝ)^2≤4*n1*n2:=by exact_mod_cast a9
  have b6:yD*(n1+n2)≤n1*(yO.1.im/2)+r*(yO.2.1.im/2)+n2*(yO.2.2.im/2):=by
   by_cases hz:n1=0
   · subst hz;have u5:(r:ℝ)=0:=by
      have h1:=sq_nonneg (r:ℝ)
      have h2:(r:ℝ)^2≤0:=by simp only[Int.cast_zero,mul_zero,zero_mul] at u4;exact u4
      nlinarith only[h1,h2]
     have:=hq 0 (sqrt n2);simp[sq_sqrt u3,u5] at this ⊢;linarith only[this]
   · have b7:0< sqrt n1:=sqrt_pos.mpr (by exact_mod_cast show 0<n1 by omega)
     let b1:=(r:ℝ)/(2*sqrt n1)
     have u6:0≤(n2:ℝ)-b1^2:=sub_nonneg.mpr (by
      rw[div_pow,mul_pow,sq_sqrt h7,div_le_iff₀ (mul_pos (by norm_num1)
       (by exact_mod_cast show 0<n1 by omega))];linarith only[u4])
     have q1:=hq (sqrt n1) b1;have q2:=hq 0 (sqrt (n2-b1^2))
     simp only[mul_im,Complex.I_re,Complex.I_im,ofReal_re,zero_mul,one_mul,zero_add,sq_sqrt h7,
      sq_sqrt u6] at q1 q2
     have b8:2*(yO.2.1.im/2)*sqrt n1*b1=r*(yO.2.1.im/2):=by
      rw[show 2*(yO.2.1.im/2)*sqrt n1*b1=(yO.2.1.im/2)*(b1*(2*sqrt n1)) by ring1,
       div_mul_cancel₀ _ (mul_ne_zero two_ne_zero b7.ne'),mul_comm]
     linarith only[q1,q2,b8]
  rw[show(-2*(B:ℂ)*(n1*yO.1.im+r*yO.2.1.im+n2*yO.2.2.im)).re =
   -2*B*(n1*yO.1.im+r*yO.2.1.im+n2*yO.2.2.im) by simp]
  dsimp only[V];have hm:=aE b6 (ah two_pos.le pi_pos.le);linarith only[hm]
 let N:Fin 3->ℝ:=![yO.1.re,yO.2.1.re,yO.2.2.re]
 have h8:=zU.hasSum_iff.mpr (UnitAddTorus.hasSum_mFourier_series_apply_of_summable P (a0 N))
 rw[h6,show g N=F yO from Y F<|bg (by simp[N,mul_comm O,re_add_im])
  (bg (by simp[N,mul_comm O,re_add_im]) (by simp[N,mul_comm O,re_add_im]))] at h8
 refine h8.congr_fun fun t=>?_;simp only[comp_apply,ct,a7,aW (aJ F t)];refine Y (aJ F t * ·) ?_
 simp only[mFourier,ContinuousMap.coe_mk,prod_univ_three,a0,fourier_coe_apply,c5,div_one,zU,
  coe_fn_mk,N,aB,aH,Matrix.cons_val,aq,<-exp_add];congr 1
 conv_lhs=>rw[<-re_add_im yO.1,<-re_add_im yO.2.1,<-re_add_im yO.2.2]
 linear_combination 2*(B:ℂ)*(t.1*yO.1.im+t.2.1*yO.2.1.im+t.2.2*yO.2.2.im) *I_sq
private noncomputable def ba (F : ao -> ℂ) (j a b : ℕ) : ℂ :=
 ∑ r∈Icc (-2*((a:ℤ)+b)) (2*((a:ℤ)+b)),(r:ℂ)^(2*j)*aJ F (a,r,b)
private lemma gx {k : ℕ} {F : ao -> ℂ} (c : bL k F) (ν : ℕ) (q : ∀ j < ν, ∀ a b, ba F j a b =
 0) : ∀ a b,min a b < ν -> ∀ r,aJ F (a,r,b)=0 := by
 rcases eF c with⟨_,D,v,_,_⟩
 suffices hS:∀ S a b:ℕ,a+b=S->min a b<ν->∀ r,aJ F (a,r,b)=0 from fun a b=>hS (a+b) a b rfl
 intro S;induction S using Nat.strong_induction_on with
 | h S ih =>
  intro a b hab hmin
  wlog hle:a≤b generalizing a b
  · intro r;rw[<-(v (a,r,b)).1];exact this b a (by omega) (min_comm a b▸hmin) (by omega) r
  have G:a<ν:=min_eq_left hle▸hmin
  have H:∀ r:ℤ,(a:ℤ)<r->aJ F (a,r,b)=0:=fun r hr=>by
   rw[<-(v (a,r,b)).1,<-(v (b,r,a)).2.2];by_cases hn:(b:ℤ)-r+a<0
   · exact ds fun P=>by have:=(D _ P).1;dsimp at this;omega
   · rw[show(b:ℤ)-r+a=(((b:ℤ)-r+a).toNat:ℤ) from (toNat_of_nonneg (by omega)).symm]
     exact ih _ (by omega) _ a rfl (by omega) _
  let w:Fin (a+1)->ℂ:=fun i=>if i.1=0 then aJ F (a,0,b) else 2*aJ F (a,i.1,b)
  have A:(vandermonde fun i:Fin (a+1)=>(i.1:ℂ)^2).transpose.mulVec w=0:=by
   ext j;simp only[Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.vandermonde_apply,
    Pi.zero_apply,<-pow_mul]
   rw[<-q j.1 (by omega) a b,ba,<-sum_subset
    (s₁ := Icc (-(a:ℤ)) a) (fun r hr=>by rw[mem_Icc] at hr ⊢;omega)
    fun r _ hr=>by
     rw[mem_Icc,not_and_or] at hr;rcases hr with h | h
     · rw[<-(v (a,r,b)).2.1,H (-r) (by omega),mul_zero]
     · rw[H r (by omega),mul_zero],
    Fin.sum_univ_eq_sum_range (fun m=>(m:ℂ)^(2*j.1) *if m=0 then aJ F (a,0,b) else 2*aJ F (a,m,b))
     (a+1)]
   have Q:∀ n:ℕ,(∑ m∈range (n+1),(m:ℂ)^(2*j.1) *if m=0 then aJ F (a,0,b) else 2*aJ F (a,m,b)) =∑
     r∈Icc (-(n:ℤ)) n,(r:ℂ)^(2*j.1)*aJ F (a,r,b):=fun n=>by
    induction n with
    | zero=>simp
    | succ m ihm =>
     rw[show Icc (-((m+1:ℕ):ℤ)) (m+1:ℕ)=insert ((m+1:ℕ):ℤ) (insert (-((m+1:ℕ):ℤ)) (Icc (-(m:ℤ)) m))
       by
       ext;simp only[mem_Icc,mem_insert,Nat.cast_add,cast_one];omega,
      sum_insert (by
       simp only[mem_insert,mem_Icc,Nat.cast_add,cast_one];omega),
      sum_insert (by
       simp only[mem_Icc,Nat.cast_add,cast_one];omega),<-ihm,
      sum_range_succ,
      ad m.succ_ne_zero,cast_neg,Even.neg_pow ⟨j.1,two_mul j.1⟩,
      (v (a,(m+1:ℕ),b)).2.1,cast_natCast];ring1
   exact Q a
  have J:(vandermonde fun i:Fin (a+1)=>(i.1:ℂ)^2).transpose.det≠0:=by
   rw[Matrix.det_transpose,det_vandermonde]
   refine prod_ne_zero_iff.mpr fun i _=>prod_ne_zero_iff.mpr fun l hl=>sub_ne_zero.mpr fun he=>?_
   have N:i.1<l.1:=Fin.lt_def.mp (mem_Ioi.mp hl)
   have hR:l.1^2=i.1^2:=Nat.cast_injective (R:=ℂ) (by simpa using he)
   nlinarith only[N,hR,Nat.zero_le i.1]
  have E:=Matrix.eq_zero_of_mulVec_eq_zero J A
  have o:∀ r:ℤ,0≤r->aJ F (a,r,b)=0:=fun r hr=>by
   by_cases hra:r≤a
   · lift r to ℕ using hr;have M:=congrFun E ⟨r,by omega⟩
     simp only[w,Pi.zero_apply] at M;split_ifs at M with h0
     · subst h0;exact M
     · exact(mul_eq_zero.mp M).resolve_left two_ne_zero
   · exact H r (by omega)
  exact fun r=>if hr:0≤r then o r hr else (v (a,r,b)).2.1▸o (-r) (by omega)
private lemma iz (w : ℕ) (o : Even w) :
  let d := if w % 12 = 2 then w / 12 else w / 12 + 1
  d * (d + 1) / 2 =(Finset.filter (fun t : ℕ × ℕ × ℕ => 4 * t.1 + 6 * t.2.1 + 12 * t.2.2 = w) (range
   (w + 1) ×ˢ range (w + 1) ×ˢ range (w + 1))).card := by
 intro d;rcases o with⟨u0,H⟩
 have l:∀ u:ℕ,2*u≤w ->(Finset.filter (fun ab:ℕ×ℕ=>4*ab.1+6*ab.2=2*u) (range (w+1) ×ˢ range
   (w+1))).card =
   if(2*u)%12=2 then 2*u/12 else 2*u/12+1:=fun u J=>by
  let T:=(range (u+1)).filter fun b=>3*b≤u∧b%2=u%2
  rw[card_bij (t:=T) (fun ab _=>ab.2)
    (fun _ h=>by dsimp only[T];simp only[mem_filter,mem_product,mem_range] at h ⊢;omega)
    (fun⟨_,_⟩ r ⟨_,_⟩ v h=>by simp only[mem_filter] at r v;ext<;>dsimp at *<;>omega)
    fun b h=>⟨((u-3*b)/2,b),by
     dsimp only[T] at h;simp only[mem_filter,mem_product,mem_range] at h ⊢;omega,rfl⟩,
   <-card_range (if(2*u)%12=2 then 2*u/12 else 2*u/12+1)]
  exact card_bij (fun b _=>b/2)
   (fun _ h=>by dsimp only[T] at h;simp only[mem_filter,mem_range] at h ⊢;split_ifs<;>omega)
   (fun _ r _ v _=>by dsimp only[T] at r v;simp only[mem_filter] at r v;omega)
   fun j h=>⟨2*j+if(2*u)%12=2 then 1 else u%2,
    by dsimp only[T];simp only[mem_filter,mem_range] at h ⊢;split_ifs at h ⊢<;>omega,
    by split_ifs<;>omega⟩
 let q:=w/12
 have A:(Finset.filter (fun t:ℕ×ℕ×ℕ=>4*t.1+6*t.2.1+12*t.2.2=w) (range (w+1) ×ˢ range (w+1) ×ˢ
   range (w+1))).card =
   ∑ c∈range (q+1),if w%12=2 then q-c else q-c+1:=by
  rw[show(Finset.filter _ _).card=∑ c∈range (q+1),(Finset.filter (fun ab:ℕ×ℕ=>4*ab.1+6*ab.2=w-12*c)
     (range (w+1) ×ˢ range (w+1))).card by
   rw[<-card_sigma]
   exact card_bij (fun t _=>⟨t.2.2,(t.1,t.2.1)⟩) (fun t h=>by
     simp only[mem_filter,mem_product,mem_range,mem_sigma,q] at h ⊢;omega)
    (fun⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h=>by
     simp only[Sigma.mk.injEq,heq_eq_eq,cn] at h
     exact bg h.2.1 (bg h.2.2 h.1))
    (fun⟨c,a,b⟩ h=>⟨(a,b,c),by
     simp only[mem_sigma,mem_filter,mem_product,mem_range,q] at h ⊢;omega,rfl⟩)]
  refine ag rfl fun c hc=>?_;rw[mem_range] at hc
  rw[show w-12*c=2*(u0-6*c) by
   omega,l _ (by omega),
   show 2*(u0-6*c)%12=w%12 by omega,show 2*(u0-6*c)/12=q-c by omega]
 rw[A];simp only[d,show w/12=q from rfl];split_ifs with hr
 · rw[show(∑ c∈range (q+1),(q-c))=∑ i∈range (q+1),i by
    simpa using (sum_range_reflect (fun i=>i) (q+1)),
    sum_range_id,Nat.add_sub_cancel,mul_comm]
 · rw[show(∑ c∈range (q+1),(q-c+1))=∑ i∈range (q+2),i by
    symm;rw[sum_range_succ',add_zero,<-sum_range_reflect (fun i=>i+1) (q+1)]
    exact ag rfl fun c hc=>by rw[mem_range] at hc;omega,
    sum_range_id,show q+2-1=q+1 by omega,mul_comm]
private noncomputable def dh (l : cx) : cx :=
 ⟨-1/(l:ℂ),by
  rw[neg_div,neg_im,one_div,inv_im,neg_div,neg_neg]
  exact div_pos l.im_pos (normSq_pos.mpr l.ne_zero)⟩
private lemma dY (z : ℂ) (m : ℕ) : ‖aM z^m‖=aa (-2*B*z.im*m) := by
 dsimp only[aM,aa]
 rw[norm_pow,Periodic.qParam,c5,div_one,norm_exp,<-Real.exp_nat_mul];congr 1;simp[mul_re,
  mul_im];ring1
private lemma gy (z : ℂ) : aM (z+1)=aM z := by
 simp only[aM,Periodic.qParam,c5,div_one,mul_add,mul_one,exp_add,show Complex.exp (2*B*O)=1
  by simpa only[Int.cast_one,mul_one] using bW 1,
  mul_one]
private lemma fY (c : ℕ -> ℂ) (h : ∀ y, 0 < y -> Summable fun m => ‖c m‖ * aa (-2 * B * y * m))
 :
  let f : cx->ℂ:=fun l=>∑' m,c m*aM l^m
  (∀ l:cx,HasSum (fun m=>c m•aM l^m) (f l)) ∧
  Periodic (f ∘ ofComplex) 1 ∧
  MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f ∧
  UpperHalfPlane.IsBoundedAtImInfty f := by
 intro f
 have r:∀ l:cx,HasSum (fun m=>c m•aM l^m) (f l):=fun l =>(Summable.of_norm ((h l.im
  l.im_pos).congr fun m=>by
   rw[ct,norm_mul,dY];rfl)).hasSum
 have A:Periodic (f ∘ ofComplex) 1:=fun z=>by
  by_cases hz:0<z.im
  · have hz1:0<(z+1).im:=by
     simpa using hz
    simp only[comp_apply,ofComplex_apply_of_im_pos hz,ofComplex_apply_of_im_pos hz1,f]
    exact aC fun m=>by rw[gy]
  · have hz1:¬ 0<(z+1).im:=by
     simpa using hz
    simp[ofComplex_apply_of_im_nonpos (le_of_not_gt hz),ofComplex_apply_of_im_nonpos (le_of_not_gt
     hz1)]
 have H:MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ) f:=by
  rw[UpperHalfPlane.mdifferentiable_iff];intro z hz;change 0<z.im at hz
  let J:Set ℂ:={u | z.im/2<u.im};have q:IsOpen J:=isOpen_lt av Complex.continuous_im
  have o:z∈J:=half_lt_self hz
  have M:DifferentiableOn ℂ (fun u=>∑' m,c m*aM u^m) J :=
   Complex.differentiableOn_tsum_of_summable_norm (h (z.im/2) (half_pos hz))
    (fun m=>((differentiable_const _).mul ((Complex.differentiable_exp.comp
     ((differentiable_id.const_mul _).div_const _)).pow m)).differentiableOn) q fun m v N=>by
     rw[norm_mul,dY];refine aE (bq ?_) (aU _)
     linarith only[aE (show z.im/2≤v.im from N.le) (ah fv.le (aT m))]
  refine ((M.differentiableAt (q.mem_nhds o)).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [q.mem_nhds o] with u hu;simp[ofComplex_apply_of_im_pos ((half_pos hz).trans hu),f]
 exact⟨r,A,H,UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos r⟩
private lemma gz (w : ℕ) (c : ℕ -> ℂ) (h : ∀ l : cx, (∑' m, c m * aM (dh l) ^ m) = (l : ℂ) ^ w
 * ∑' m, c m * aM l ^ m) (A : SpecialLinearGroup (Fin 2) ℤ) : SlashAction.map (w:ℤ) A (fun l :
 cx=>∑' m,c m*aM l^m)=fun l:cx=>∑' m,c m*aM l^m := by
 refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ A
 · ext l;rw[ModularForm.SL_slash_apply,ModularGroup.denom_S,show ModularGroup.S•l=dh l from
    UpperHalfPlane.ext (by rw[UpperHalfPlane.modular_S_smul];simp[dh,neg_div,one_div]),
    h l,zpow_neg,zpow_natCast,mul_right_comm,mul_inv_cancel₀ (pow_ne_zero w l.ne_zero),
    one_mul]
 · ext l;have q:UpperHalfPlane.denom ModularGroup.T l=1:=by
    change ((ModularGroup.T.1 1 0:ℤ):ℂ)*l+(ModularGroup.T.1 1 1:ℤ)=1;simp[ModularGroup.T]
   have o:((ModularGroup.T•l:cx):ℂ)=(l:ℂ)+(1:ℝ):=by
    rw[UpperHalfPlane.modular_T_smul,UpperHalfPlane.coe_vadd,add_comm]
   simp only[ModularForm.SL_slash_apply,q,one_zpow,mul_one,o,c5,gy]
private noncomputable def fZ (w : ℕ) (c : ℕ -> ℂ) (hc : ∀ y, 0 < y -> Summable fun m => ‖c m‖ * aa
 (-2 * B * y * m)) (hS : ∀ l : cx, (∑' m, c m * aM (dh l) ^ m) = (l : ℂ) ^ w * ∑' m, c m * aM
 l ^ m) : ModularForm eZ (w:ℤ) where
 toFun l:=∑' m,c m*aM l^m
 slash_action_eq' _:=fun⟨A,o⟩=>by subst o;exact gz w c hS A
 holo':=(fY c hc).2.2.1
 bdd_at_cusps' h:=(OnePoint.isBoundedAt_iff_forall_SL2Z h).mpr fun A _=>by
  rw[gz w c hS A];exact (fY c hc).2.2.2
private lemma iA (w : ℕ) (c : ℕ -> ℂ) (hc : ∀ y, 0 < y -> Summable fun m => ‖c m‖ * aa (-2 * B *
 y * m)) (hS : ∀ l : cx, (∑' m, c m * aM (dh l) ^ m) = (l : ℂ) ^ w * ∑' m, c m * aM l ^ m) (m :
 ℕ) : (dC (fZ w c hc hS)).coeff m=c m :=
 (ModularFormClass.qExpansion_coeff_unique (f:=fZ w c hc hS) one_pos (by simp) (fY c hc).1
  m).symm
private noncomputable def di (k : ℤ) (m : ℕ) : ModularForm eZ k →ₗ[ℂ] ℂ where
 toFun f:=(dC f).coeff m
 map_add' f g := by
  change (UpperHalfPlane.qExpansion 1 (⇑f + ⇑g)).coeff m=_
  rw[ModularForm.qExpansion_add one_pos (by simp) f g,map_add]
 map_smul' a f:=by
  change (UpperHalfPlane.qExpansion 1 (a • ⇑f)).coeff m=_
  rw[ModularForm.qExpansion_smul one_pos (by simp) a f,map_smul];rfl
private noncomputable def eH (k : ℤ) (ν : ℕ) : Submodule ℂ (ModularForm eZ k) where
 carrier := {f | ∀ m < ν,(dC f).coeff m=0}
 zero_mem' m _:=map_zero (di k m)
 add_mem' {f g} hf hg m hm:=(map_add (di k m) f g).trans (by simp[di,hf m hm,hg m hm])
 smul_mem' a {f} hf m hm:=(map_smul (di k m) a f).trans (by simp[di,hf m hm])
private lemma gA : ∀ (ν : ℕ) (k:ℤ),finrank ℂ (eH k ν) ≤ finrank ℂ (ModularForm eZ (k-12 *
 ν))
 | 0,k=>by rw[Nat.cast_zero,mul_zero,sub_zero];exact finrank_le (eH k 0)
 | ν + 1,k=>by
    let l:eH k (ν + 1) →ₗ[ℂ] eH (k-12) ν :=
     { toFun:=fun f =>
        let h0:=f.2 0 ν.zero_lt_succ
        ⟨discriminantEquiv (ModularForm.toCuspForm f.1 h0),fun m hm=>by
         have ho:((ν + 1:ℕ):ℕ∞) ≤ (dC f.1).order:=PowerSeries.le_order _ _ fun i hi=>f.2
          i (by exact_mod_cast hi)
         dsimp only[dC] at ho
         rw[ModularForm.qExpansion_eq_qExpansion_discriminant_mul f.1 h0,PowerSeries.order_mul,
          ModularForm.discriminant_qExpansion_order,Nat.cast_add,cast_one,add_comm (ν : ℕ∞) 1] at ho
         exact PowerSeries.coeff_of_lt_order m ((show (m:ℕ∞) < ν by exact_mod_cast hm).trans_le
          ((ENat.add_le_add_iff_left (ENat.natCast_ne_top 1)).mp ho))⟩
       map_add':=fun f g=>cf (by
        change discriminantEquiv _=discriminantEquiv _+discriminantEquiv _
        rw[<-map_add];exact Y _ (CuspForm.ext fun _=>rfl))
       map_smul':=fun a g=>cf (by
        change discriminantEquiv _=a•discriminantEquiv _
        rw[<-map_smul];exact Y _ (CuspForm.ext fun _=>rfl)) }
    have hi:Injective l:=fun _ _ h=>cf (ModularForm.ext fun o=>Y (· o)
     (discriminantEquiv.injective (Y Subtype.val h)))
    rw[show k-12*((ν + 1:ℕ):ℤ)=k-12-12 * ν by push_cast;ring1]
    exact (LinearMap.finrank_le_finrank_of_injective hi).trans (gA ν (k-12))
private lemma iB (w : ℤ) (c : Even w) : finrank ℂ (ModularForm eZ w)=if w < 0 then 0 else if
 w.toNat % 12=2 then w.toNat/12 else w.toNat/12+1 := by
 by_cases hn:w<0
 · rw[ai hn];exact finrank_eq_zero_of_rank_eq_zero (ModularForm.levelOne_neg_weight_rank_zero hn)
 rw[ad hn];have l:Even w.toNat:=by rcases c with⟨m,o⟩;exact⟨m.toNat,by omega⟩
 have h:=ModularForm.dimension_level_one w.toNat l
 rw[toNat_of_nonneg (le_of_not_gt hn),<-finrank_eq_rank ℂ] at h
 change _=if w.toNat ≡ 2 [MOD 12] then _ else _
 split_ifs with h2<;>[rw[ai h2] at h;rw[ad h2] at h]<;>exact_mod_cast h
private lemma fx {k : ℕ} {F : ao -> ℂ} (h : bL k F) (j : ℕ) {y1 y2 : ℝ} (o : 0 < y1) (c : 0 <
 y2) : ∃ C:ℝ,0 ≤ C∧∀ a b:ℕ,‖ba F j a b‖ ≤ C*((a:ℝ)+1)^(2*j+1)*((b:ℝ)+1) ^
 (2*j+1)*aa (2*B*(a*y1+b*y2)) := by
 rcases (eF h).2.2.2.2 o c with⟨M,q,H⟩;refine⟨M*(5*2^(2*j)),
  ah q (ah (by norm_num1:(0:ℝ)≤5) (pow_nonneg zero_le_two _)),fun a b=>?_⟩
 let N:ℤ:=2*(a+b);have v:((Icc (-N) N).card:ℝ)≤5*((a+1)*(b+1)):=by
  rw[show(Icc (-N) N).card=4*(a+b)+1 by rw[Int.card_Icc];omega];push_cast
  linarith only[ah (aT a) (aT b),aT a,aT b]
 have A:(2*((a:ℝ)+b))^(2*j) ≤2^(2*j)*((a+1)^(2*j)*(b+1)^(2*j)):=by
  rw[mul_pow];refine aE ?_ (pow_nonneg zero_le_two _);rw[<-mul_pow]
  exact pow_le_pow_left₀
   (add_nonneg (aT a) (aT b)) (show(a:ℝ)+b≤(a+1)*(b+1) by
    linear_combination ah (aT a) (aT b)+(zero_le_one:(0:ℝ)≤1)) _
 let B0:ℝ:=(2*((a:ℝ)+b))^(2*j)*(M*aa (2*B*(a*y1+b*y2)))
 refine((norm_sum_le _ _).trans ((sum_le_sum fun(r:ℤ) (hr:r∈_)=>show ‖(r:ℂ)^(2*j)*aJ F (a,r,
  b)‖≤B0 from ?_).trans_eq
  (by rw[sum_const,nsmul_eq_mul]))).trans ?_
 · dsimp only[B0]
   rw[norm_mul,norm_pow,Complex.norm_intCast];have l : |(r:ℝ)| ≤ 2*(a+b):=by
    exact_mod_cast abs_le.mpr (by have:=mem_Icc.mp hr;exact⟨by omega,by omega⟩)
   exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) l _) (H _) (aU _)
    (pow_nonneg (ah zero_le_two (add_nonneg (aT a) (aT b))) _)
 · dsimp only[B0];rw[<-aW]
   exact(cw (mul_le_mul v A (pow_nonneg (ah zero_le_two (add_nonneg (aT a) (aT b))) _)
    (ah (by norm_num1) (ah (dJ a) (dJ b)))) (ah q (aI _))).trans_eq (by ring1)
private lemma iC {k ν : ℕ} {F : ao -> ℂ} (hF : bL k F) (h5 : ∀ j < ν, ∀ a b, ba F j a b = 0)
 (z1 z2 w α : ℂ) (c : 0 < z1.im) (v : 0 < z2.im) : Tendsto (fun t:ℝ=>((t:ℂ)^(2 * ν))⁻¹ *
 F (z1,t*w,z2+(t:ℂ)^2 * α)) (nhdsWithin 0 {(0:ℝ)}ᶜ) (nhds ((2*B*O*w)^(2 * ν)
 / (2 * ν).factorial*∑' p:ℕ × ℕ,ba F ν p.1 p.2*aM z1^p.1*aM z2^p.2)) := by
 rcases eF hF with⟨_,R,a7,h6,J⟩;set y1:=z1.im;set y2:=z2.im
 rcases J (half_pos c) (half_pos v) with⟨M,hM,u9⟩
 rcases fx hF ν (show 0<3*y1/4 by linarith only[c])
  (show 0<3*y2/4 by linarith only[v]) with⟨Cm,hCm,hCmb⟩
 have pw:0<‖w‖+1:=add_pos_of_nonneg_of_pos (aU w) one_pos
 have pa:0<8*(‖α‖+1):=mul_pos (by norm_num1) (add_pos_of_nonneg_of_pos (aU α) one_pos)
 have a3:0<8*(‖w‖+1):=mul_pos (by norm_num1) pw
 have a4:0<8*(‖w‖+1)^2:=mul_pos (by norm_num1) (pow_pos pw 2)
 have pm:0< min (y2/(8*(‖α‖+1))) (y1*y2/(8*(‖w‖+1)^2)):=
  lt_min (div_pos v pa) (div_pos (mul_pos c v) a4)
 let o:ℝ:=min 1 (min (min y1 y2/(8*(‖w‖+1))) (sqrt (min (y2/(8*(‖α‖+1))) (y1*y2/(8*(‖w‖+1)^2)))))
 have L:0 < o:=lt_min one_pos (lt_min (div_pos (lt_min c v) a3) (sqrt_pos.mpr pm))
 have h7:o≤1:=min_le_left _ _;have T:2*o*‖w‖≤ min y1 y2/4:=by
  have a8:o≤ min y1 y2/(8*(‖w‖+1)):=(min_le_right _ _).trans (min_le_left _ _)
  have h:=(le_div_iff₀ a3).mp a8;linarith[L.le]
 have G:o^2≤ min (y2/(8*(‖α‖+1))) (y1*y2/(8*(‖w‖+1)^2)) :=(pow_le_pow_left₀ L.le ((min_le_right _
  _).trans (min_le_right _ _)) 2).trans_eq (sq_sqrt pm.le)
 have zU:o^2*‖α‖≤y2/8:=by
  have h:=(le_div_iff₀ pa).mp (G.trans (min_le_left _ _));linarith[sq_nonneg o]
 have N:∀ t:ℝ,|t| ≤ o->7*y2/8≤(z2+(t:ℂ)^2*α).im:=fun t ht=>by
  have ht2:t^2 ≤ o^2:=sq_abs t▸pow_le_pow_left₀ (abs_nonneg t) ht 2
  have ha : |((t:ℂ)^2*α).im| ≤ y2/8:=((Complex.abs_im_le_norm _).trans
   (by rw[norm_mul,norm_pow,cG,norm_eq_abs,sq_abs])).trans
   ((cw ht2 (aU α)).trans zU)
  simp only[add_im];linarith[(abs_le.mp ha).1]
 have K:∀ t:ℝ,|t| ≤ o->af (z1,t*w,z2+(t:ℂ)^2*α):=fun t ht=>by
  have ht2:t^2 ≤ o^2:=sq_abs t▸pow_le_pow_left₀ (abs_nonneg t) ht 2
  have a9:((t:ℂ)*w).im^2≤t^2*‖w‖^2:=by
   have:=pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm ((t:ℂ)*w)).trans_eq
    (by rw[norm_mul,cG,norm_eq_abs])) 2
   rwa[sq_abs,mul_pow,sq_abs] at this
  have b8:=(le_div_iff₀ a4).mp (G.trans (min_le_right _ _))
  have bd:o^2*‖w‖^2≤y1*y2/8:=by
   have h1:o^2*‖w‖^2≤o^2*(‖w‖+1)^2:=aE
    (pow_le_pow_left₀ (aU w) (by linarith) 2) (sq_nonneg o)
   linarith
  have hN:=N t ht
  exact⟨c,by linarith,lt_of_le_of_lt (a9.trans ((cw ht2 (sq_nonneg ‖w‖)).trans bd))
   (lt_of_lt_of_le (by linarith[mul_pos c v]) (aE hN c.le))⟩
 let Iab (p:ℕ×ℕ):Finset ℤ:=Icc (-2*((p.1:ℤ)+p.2)) (2*((p.1:ℤ)+p.2))
 let A (p:ℕ×ℕ) (t:ℝ):ℂ:=∑ r∈Iab p,aJ F (p.1,r,p.2) *(aq (2*B*O*r*t*w)-∑ m∈range (2*ν+1),
  (2*B*O*r*t*w)^m/m.factorial)
 let E:ℂ:=(2*B*O*w)^(2*ν)/(2*ν).factorial
 have D:∀(p:ℕ×ℕ) (t:ℝ),(∑ r∈Iab p,aJ F (p.1,r,p.2) *aq (2*B*O*r*t*w)) =(t:ℂ)^(2*ν)*(E*ba F ν
   p.1 p.2)+A p t:=fun p t=>by
  have V:∀ m<2*ν,(∑ r∈Iab p,(r:ℂ)^m*aJ F (p.1,r,p.2))=0:=fun m hm=>by
    rcases Nat.even_or_odd' m with⟨j,rfl | rfl⟩
    · exact h5 j (by omega) p.1 p.2
    · have hn:(∑ r∈Iab p,(r:ℂ)^(2*j+1)*aJ F (p.1,r,p.2)) = -∑ r∈Iab p,(r:ℂ)^(2*j+1)*aJ F (p.1,r,
        p.2):=by
       rw[<-sum_neg_distrib];exact sum_bij (fun r _=>-r) (fun r hr=>by
                change r∈Icc _ _ at hr;change -r∈Icc _ _
                rw[mem_Icc] at hr ⊢;omega)
        (fun _ _ _ _ h=>neg_injective h)
        (fun r hr=>⟨-r,by
                   change r∈Icc _ _ at hr;change -r∈Icc _ _
                   rw[mem_Icc] at hr ⊢;omega,neg_neg r⟩)
        fun r _=>by rw[cast_neg,Odd.neg_pow ⟨j,rfl⟩,(a7 (p.1,r,p.2)).2.1,neg_mul,neg_neg]
      linear_combination (1/2:ℂ)*hn
  have hp:(∑ r∈Iab p,aJ F (p.1,r,p.2)*∑ m∈range (2*ν+1),(2*B*O*r*t*w)^m/m.factorial)
    =(t:ℂ)^(2*ν)*(E*ba F ν p.1 p.2):=by
   simp_rw[mul_sum];rw[sum_comm,sum_range_succ,sum_eq_zero fun m hm=>by
     rw[show(∑ r∈Iab p,_)=(2*B*O*t*w)^m/m.factorial *∑ r∈Iab p,(r:ℂ)^m*aJ F (p.1,r,p.2) by
      rw[mul_sum];exact ag rfl fun _ _=>by ring1,
      V m (mem_range.mp hm),mul_zero],zero_add,ba,
    mul_sum,mul_sum]
   exact ag rfl fun _ _=>by simp only[E];ring1
  simp only[A,mul_sub,sum_sub_distrib,hp];ring1
 have pq:0≤(4*B*(‖w‖+1))^(2*ν+1):=pow_nonneg (ah (ah (by norm_num1) pi_pos.le) pw.le) _
 let Cr:=M*5*(4*B*(‖w‖+1))^(2*ν+1)
 have a5:0≤Cr:=ah (ah hM (by norm_num1)) pq
 have ab (p:ℕ×ℕ):0≤((p.1:ℝ)+1)^(2*ν+2)*((p.2:ℝ)+1)^(2*ν+2):=
  ah (pow_nonneg (dJ p.1) _) (pow_nonneg (dJ p.2) _)
 have a1:0≤‖E‖*Cm+Cr:=add_nonneg (ah (aU E) hCm) a5
 let Ep (p:ℕ×ℕ):=((p.1:ℝ)+1)^(2*ν+2)*((p.2:ℝ)+1)^(2*ν+2) *aa (2*B*(p.1*(3*y1/4)+p.2*(3*y2/4)))
 have zO:∀ p t,|t| ≤ o->‖if t=0 then (0:ℂ) else ((t:ℂ)^(2*ν))⁻¹*A p t‖ ≤ |t| * (Cr*Ep p):=fun p t
   ht=>by
  split_ifs with h0
  · simp[h0]
  rw[norm_mul,norm_inv,norm_pow,cG,norm_eq_abs];have h8:0 < |t| := abs_pos.mpr h0
  have hc:((Iab p).card:ℝ)≤5*((p.1+1)*(p.2+1)):=by
   rw[show(Iab p).card=4*(p.1+p.2)+1 by simp only[Iab,Int.card_Icc];omega];push_cast
   have h0:=ah (aT p.1) (aT p.2);linarith only[h0,aT p.1,aT p.2]
  have u0:‖A p t‖ ≤ |t| ^ (2*ν+1)*(Cr*Ep p):=by
   let R0:ℝ:=M*aa (2*B*(p.1*(y1/2)+p.2*(y2/2))) *((|t| * (4*B*(‖w‖+1)*(p.1+p.2)))^(2*ν+1) *aa
    (2*B*(p.1*(y1/4)+p.2*(y2/4))))
   refine((norm_sum_le _ _).trans ((sum_le_sum fun r (hr:r∈_)=>show _≤R0 from ?_).trans_eq
    (by rw[sum_const,nsmul_eq_mul]))).trans ?_
   · dsimp only[R0]
     rw[norm_mul];refine mul_le_mul (u9 _) ((Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_)
      (aU _) (ah hM (aI _))
     have h9 : |(r:ℝ)| ≤ 2*(p.1+p.2):=by
      exact_mod_cast abs_le.mpr (by have:=mem_Icc.mp hr;exact⟨by omega,by omega⟩)
     have u3:‖2*(B:ℂ)*O*r*t*w‖=2*B * |(r:ℝ)| * |t| * ‖w‖ := by simp[abs_of_pos pi_pos]
     have h1:2*B * |(r:ℝ)| * ‖w‖≤4*B*(‖w‖+1)*(p.1+p.2):=by
      have hm:=aE (mul_le_mul h9 (le_add_of_nonneg_right zero_le_one) (aU w)
       (ah zero_le_two (add_nonneg (aT p.1) (aT p.2)))) (ah two_pos.le pi_pos.le)
      linarith only[hm]
     have h2 : |(r:ℝ)| * (|t| * ‖w‖)≤p.1*(y1/4)+p.2*(y2/4):=by
      have b0:2*o*‖w‖≤y1/4:=T.trans (by linarith only[min_le_left y1 y2])
      have b1:2*o*‖w‖≤y2/4:=T.trans (by linarith only[min_le_right y1 y2])
      exact(mul_le_mul h9 (cw ht (aU w)) (ah h8.le (aU w))
        (ah zero_le_two (add_nonneg (aT p.1) (aT p.2)))).trans (by
        have m1:=aE b0 (aT p.1);have m2:=aE b1 (aT p.2)
        linarith only[m1,m2])
     rw[u3]
     exact mul_le_mul (pow_le_pow_left₀
       (ah (ah (ah fv.le (abs_nonneg _)) h8.le) (aU w)) (by
      rw[show 2*B * |(r:ℝ)| * |t| * ‖w‖ = |t| * (2*B * |(r:ℝ)| * ‖w‖) by ring1]
      exact aE h1 h8.le) _)
      (bq (by have hm:=aE h2 (ah two_pos.le pi_pos.le);linarith only[hm]))
      (aI _) (pow_nonneg (ah h8.le (ah (ah (ah (by norm_num1:(0:ℝ)≤4) pi_pos.le) pw.le)
        (add_nonneg (aT p.1) (aT p.2)))) _)
   · have W:((p.1:ℝ)+p.2)^(2*ν+1) ≤(p.1+1)^(2*ν+1)*(p.2+1)^(2*ν+1):=by
      rw[<-mul_pow];exact pow_le_pow_left₀ (add_nonneg (aT p.1) (aT p.2)) (by
       have h0:=ah (aT p.1) (aT p.2);linarith only[h0]) _
     have hex:aa (2*B*(p.1*(y1/2)+p.2*(y2/2))) *aa (2*B*(p.1*(y1/4)+p.2*(y2/4))) =
       aa (2*B*(p.1*(3*y1/4)+p.2*(3*y2/4))):=by
      dsimp only[aa];rw[<-bJ];congr 1;ring1
     set Q:ℝ:=(4*B*(‖w‖+1))^(2*ν+1);have hm:=mul_le_mul hc W
       (pow_nonneg (add_nonneg (aT p.1) (aT p.2)) _)
       (ah (by norm_num1:(0:ℝ)≤5) (ah (dJ p.1) (dJ p.2)))
     refine(show(Iab p).card*R0 = |t| ^ (2*ν+1)*M*Q *aa (2*B*(p.1*(3*y1/4)+p.2*(3*y2/4))) *((Iab
      p).card*((p.1:ℝ)+p.2)^(2*ν+1)) by
       dsimp only[R0];rw[<-hex,mul_pow,mul_pow];ring1).trans_le
      ((aE hm (ah (ah (ah (pow_nonneg h8.le _) hM) pq) (aI _))).trans_eq
       (by simp only[Cr,Ep,pow_succ];ring1))
  exact(aE u0 (inv_nonneg.mpr (pow_nonneg h8.le _))).trans_eq
   (by rw[pow_succ,aW,inv_mul_cancel_left₀ (pow_ne_zero _ h8.ne')])
 let l (p:ℕ×ℕ) (t:ℝ):ℂ :=(E*ba F ν p.1 p.2+if t=0 then 0 else ((t:ℂ)^(2*ν))⁻¹*A p t) *aM
  z1^p.1*aM (z2+(t:ℂ)^2*α)^p.2
 let zB (p:ℕ×ℕ):=(‖E‖*Cm+Cr) *(((p.1:ℝ)+1)^(2*ν+2)*aa (-(B/4*y1)*p.1)) *(((p.2:ℝ)+1)^(2*ν+2)*aa
  (-(B/4*y2)*p.2))
 have u4:Summable zB:=(((dX (2*ν+2)
  (mul_pos (div_pos pi_pos (by norm_num1:(0:ℝ)<4)) c)).mul_of_nonneg (dX (2*ν+2)
  (mul_pos (div_pos pi_pos (by norm_num1:(0:ℝ)<4)) v))
  (fun _=>ej _ _ _) (fun _=>ej _ _ _)).mul_left (‖E‖*Cm+Cr)).congr fun p=>by
   change (‖E‖*Cm+Cr)*(_*_)=zB p;dsimp only[zB];ring1
 have zY:∀ p t,|t| ≤ o->‖l p t‖≤zB p:=fun p t ht=>by
  have b2:‖E*ba F ν p.1 p.2‖≤‖E‖*Cm*Ep p:=by
   rw[norm_mul];refine(aE (hCmb p.1 p.2) (aU E)).trans ?_
   have hm:=mul_le_mul (pow_le_pow_right₀ (a:=(p.1:ℝ)+1) (by linarith) (by omega:2*ν+1≤2*ν+2))
    (pow_le_pow_right₀ (a:=(p.2:ℝ)+1) (by linarith) (by omega:2*ν+1≤2*ν+2))
    (fX p.2 _) (fX p.1 _)
   exact((aE hm (ah (ah (aU E) hCm) (aI _))).trans_eq
    (by dsimp only[Ep];ring1)).trans_eq' (by ring1)
  have b3:‖if t=0 then (0:ℂ) else ((t:ℂ)^(2*ν))⁻¹*A p t‖≤Cr*Ep p :=(zO p t ht).trans
   (mul_le_of_le_one_left (ah a5 (ah (ab p) (aI _))) (ht.trans h7))
  have u5:‖aM (z2+(t:ℂ)^2*α)^p.2‖≤aa (-2*B*(7*y2/8)*p.2):=by
   rw[dY];refine bq ?_;have hm:=aE (N t ht) (ah fv.le (aT p.2));linarith only[hm]
  simp only[l,norm_mul,dY z1 p.1]
  refine(mul_le_mul (mul_le_mul ((norm_add_le _ _).trans ((add_le_add b2 b3).trans_eq (add_mul _ _
   _).symm)) le_rfl (aI _) (ah a1 (ah (ab p) (aI _)))) u5 (aU _)
   (ah (ah a1 (ah (ab p) (aI _))) (aI _))).trans ?_
  have hex:aa (2*B*(p.1*(3*y1/4)+p.2*(3*y2/4))) *aa (-2*B*y1*p.1)*aa (-2*B*(7*y2/8)*p.2) ≤
    aa (-(B/4*y1)*p.1)*aa (-(B/4*y2)*p.2):=by
   simp only[<-bJ];exact bq (by
     have m1:=aE (ah (aT p.1) c.le) pi_pos.le;have m2:=aE (ah (aT p.2) v.le) pi_pos.le
     linarith only[m1,m2])
  exact le_of_eq_of_le (by dsimp only[Ep,zB];ring1)
   ((cw hex (ah a1 (ab p))).trans_eq (by dsimp only[zB];ring1))
 have b4:∀ p,Tendsto (l p) (nhds 0) (nhds (l p 0)):=fun p=>by
  have b5:Tendsto (fun t:ℝ=>if t=0 then (0:ℂ) else ((t:ℂ)^(2*ν))⁻¹*A p t) (nhds 0) (nhds 0) :=
    squeeze_zero_norm' (by
               filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) L] with t ht
               exact zO p t (by simpa only[Metric.mem_closedBall,Real.dist_eq,sub_zero] using ht))
    (by
     simpa using
     (continuous_abs.continuousAt (x:=(0:ℝ))).tendsto.mul_const (Cr*Ep p))
  have b6:bl fun t:ℝ=>aM (z2+(t:ℂ)^2*α)^p.2:=
   (cV.comp ((av.mul (av.add
    ((bM.pow 2).mul av))).div_const _)).pow _
  simpa[l] using ((tendsto_const_nhds.add b5).mul tendsto_const_nhds).mul b6.continuousAt.tendsto
 have Z:=tendsto_tsum_of_dominated_convergence u4 b4 (by
    filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) L] with t ht p
    exact zY p t (by simpa only[Metric.mem_closedBall,Real.dist_eq,sub_zero] using ht))
 rw[show E*∑' p:ℕ×ℕ,ba F ν p.1 p.2*aM z1^p.1*aM z2^p.2 =∑' p:ℕ×ℕ,l p 0 by
  rw[<-bZ];exact aC fun p=>by simp[l];ring1]
 refine(Z.mono_left nhdsWithin_le_nhds).congr' ?_
 filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0:ℝ) L),self_mem_nhdsWithin] with t
  ht hne
 have u6 : |t| ≤ o:=by simpa only[Metric.mem_closedBall,Real.dist_eq,sub_zero] using ht
 have a6:t≠0:=hne;have u7:(t:ℂ)^(2*ν)≠0:=pow_ne_zero _ (cD a6)
 let am:=z2+(t:ℂ)^2*α;let H (q:bQ):ℂ:=aJ F q*aq (2*B*O*(q.1*z1+q.2.1*(t*w)+q.2.2*am))
 have P:=h6 (z1,t*w,am) (K t u6);let a2:(ℕ×ℕ)×ℤ->bQ:=fun u=>(u.1.1,u.2,u.1.2)
 have a0:Injective a2:=fun⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩ h=>by
  simp only[a2,cn,Int.natCast_inj] at h;exact bg (bg h.1 h.2.2) h.2.1
 have b7:(fun q:bQ=>aJ F q*aq (2*B*O *(q.1*z1+q.2.1*((t:ℂ)*w)+q.2.2*am)))=H:=rfl
 have u8:Summable (H ∘ a2):=(b7▸P.summable:Summable H).comp_injective a0
 have h4:(∑' q,H q)=∑' p:ℕ×ℕ,∑' r:ℤ,H (p.1,r,p.2):=by
  rw[<-a0.tsum_eq (f:=H) fun q hq=>by
   rcases R q (left_ne_zero_of_mul hq) with⟨h1,h2,_⟩
   exact⟨((q.1.toNat,q.2.2.toNat),q.2.1),bg (toNat_of_nonneg h1) (bg rfl (toNat_of_nonneg h2))⟩]
  exact u8.tsum_prod
 symm;rw[<-P.tsum_eq,show(∑' q:bQ,_)=∑' q,H q from rfl,h4,<-bZ];refine aC fun p=>?_
 rw[tsum_eq_sum (s:=Iab p) fun r hr=>by
   have:aJ F (p.1,r,p.2)=0:=ds fun h=>hr <|mem_Icc.mpr<|abs_le_of_sq_le_sq'
     (by
      have:=(R _ h).2.2;dsimp only at this
      linear_combination this+4*sq_nonneg (p.1:ℤ)+4*sq_nonneg (p.2:ℤ)+
       4*mul_nonneg (Int.natCast_nonneg p.1) (Int.natCast_nonneg p.2))
     (by omega:(0:ℤ)≤2*((p.1:ℤ)+p.2))
   simp[H,this],
  show(∑ r∈Iab p,H (p.1,r,p.2))=(∑ r∈Iab p,aJ F (p.1,r,p.2) *aq (2*B*O*r*t*w))*aM z1^p.1*aM
    am^p.2 by
   rw[sum_mul,sum_mul];refine ag rfl fun r _=>?_
   simp only[H,aM,aq,Periodic.qParam,c5,div_one,<-exp_nat_mul,aW,<-exp_add,cast_natCast];congr
    2;ring1,
  D p t]
 simp only[ad a6,mul_add,<-aW,inv_mul_cancel_left₀ u7];rfl
private lemma fy (k : ℤ) : (∫ x in 0..1,aq (2*B*O*k*x))=if k=0 then 1 else 0 :=
 by
 split_ifs with hk
 · simp[hk]
 let a:ℂ:=2*B*O*k;have ha:a≠0:=by simp[a,pi_ne_zero,I_ne_zero,hk]
 rw[show(fun x:ℝ=>aq (2*B*O*k*x))=fun x:ℝ=>aq (a*x) from rfl,
  integral_eq_sub_of_hasDerivAt (f:=fun t:ℝ=>aq (a*t)/a) (f':=fun x:ℝ=>aq (a*x))
   (fun x _=>by simpa[ha] using ((Complex.hasDerivAt_exp (a*x)).comp x
    ((ofRealCLM.hasDerivAt (x:=x)).const_mul a)).div_const a)
   (Continuous.intervalIntegrable
    (cV.comp (av.mul bM)) 0 1),
  show aq (a*(1:ℝ))=1 by simpa[a] using bW k];simp
private lemma iD {c d : ℕ -> ℂ} (q : ∀ y, 0 < y -> Summable fun m => ‖c m‖ * aa (-2 * B * y *
 m)) (r : ∀ y, 0 < y -> Summable fun m : ℕ => ‖d m‖ * aa (-2 * B * y * m)) (v : ∀ zB : cx, (∑'
 m, c m * aM zB ^ m) = ∑' m, d m * aM zB ^ m) (b : ℕ) : c b=d b := by
 let l (x:ℝ):cx:=⟨x+O,by simp⟩
 have o:∀ a:ℕ->ℂ,(∀ y,0<y->Summable fun m:ℕ=>‖a m‖*aa (-2*B*y*m)) ->(∫ x in 0..1,(∑' m,a m*aM (l
   x)^m)*aq (-2*B*O*b*x)) =
   a b*aa (-2*B*b):=fun a M=>by
  have J:Summable fun m:ℕ=>‖a m‖*aa (-2*B*m):=by simpa only[mul_one] using M 1 one_pos
  let g (m:ℕ) (x:ℝ):ℂ:=a m*aM (l x)^m*aq (-2*B*O*b*x)
  have H:∀ m x,‖g m x‖=‖a m‖*aa (-2*B*m):=fun m x=>by
   rw[norm_mul,show ‖aq (-2*B*O*b*x)‖=1 by
    simp[aq,norm_exp,mul_re,mul_im],mul_one,norm_mul,dY]
   simp[l]
  have A:∀ m,bl (g m):=fun _=>by
   exact (av.mul ((cV.comp ((av.mul
    (bM.add av)).div_const _)).pow _)).mul
    (cV.comp (av.mul bM))
  simpa only[g,tsum_mul_right] using tendsto_nhds_unique
   (tendsto_integral_filter_of_dominated_convergence (F:=fun N x=>∑ m∈range N,g m x) (fun _=>∑' m,‖a
   m‖*aa (-2*B*m)) (dr fun N =>(continuous_finsetSum _ fun m _=>A m).aestronglyMeasurable)
   (dr fun N=>dr fun x _ =>(norm_sum_le _ _).trans ((ag rfl fun m _=>H m x).trans_le
   (J.sum_le_tsum (range N) fun _ _=>ah (aU _) (aI _)))) intervalIntegrable_const (dr fun x _
   =>(Summable.of_norm (J.congr fun m=>(H m x).symm)).hasSum.tendsto_sum_nat))
   (tendsto_const_nhds.congr'<|by
    filter_upwards [Filter.eventually_gt_atTop b] with N hN
    symm;rw[intervalIntegral.integral_finsetSum fun m _=>(A m).intervalIntegrable 0 1,ag rfl fun m
     _=>show(∫ x in 0..1,g m x)=if m=b then a b*aa (-2*B*b) else 0 by
      rw[bc fun x _=>show g m x=a m *(aa (-2*B*m):ℂ)*aq (2*B*O*((m:ℤ)-b)*x) by
       simp only[g,aM,Periodic.qParam,aq,aa,l,c5,div_one,<-exp_nat_mul,ofReal_exp,aW,<-exp_add]
       congr 2;push_cast;linear_combination 2*(B:ℂ)*m*I_sq,
       dz,<-cast_natCast b,<-Int.cast_sub,fy]
      simp only[sub_eq_zero,Int.natCast_inj];split_ifs with h<;>[rw[h,mul_one];rw[mul_zero]],
     sum_ite_eq',ai (mem_range.mpr hN)])
 exact mul_right_cancel₀ (cD (exp_pos _).ne') ((o c q).symm.trans
  (by simp_rw[v];exact o d r))
private lemma fA {k ν : ℕ} {F : ao -> ℂ} (c : bL k F) (o : cx) : (∀ y,0 < y -> Summable fun b0
 : ℕ=>‖∑' a:ℕ,ba F ν a b0*aM o^a‖*aa (-2*B*y*b0))∧∀ l:cx,(∑' p:ℕ × ℕ,
 ba F ν p.1 p.2*aM o^p.1*aM l^p.2)=∑' b0:ℕ,(∑' a:ℕ,ba F ν a b0*aM o^a) *
 aM l^b0 := by
 refine⟨fun y r=>?_,fun l=>?_⟩
 · rcases fx c ν (half_pos o.im_pos) (half_pos r) with⟨C,_,hC⟩
   have v:=dX (2*ν+1) (show 0<B*o.im from mul_pos pi_pos o.im_pos)
   have h2:=dX (2*ν+1) (show 0<B*y from mul_pos pi_pos r)
   set S:ℝ:=∑' a:ℕ,((a:ℝ)+1)^(2*ν+1)*aa (-(B*o.im)*a)
   refine of_nonneg_of_le (fun _=>ah (aU _) (aI _)) (fun b0=>?_)
    ((h2.mul_left (C*S)).congr fun _=>(aW
    _ _ _).symm)
   have h:∀ a:ℕ,‖ba F ν a b0*aM o^a‖ ≤ C*((b0:ℝ)+1)^(2*ν+1)*(((a:ℝ)+1)^(2*ν+1) *
      aa (-(B*o.im)*a))*aa (B*y*b0):=fun a=>by
    rw[norm_mul,dY];refine(cw (hC a b0) (aI _)).trans_eq ?_
    dsimp only[aa];rw[aW (C*_*_),<-bJ,show 2*B*(a*(o.im/2)+b0*(y/2)) + -2*B*(o:ℂ).im*a =
      -(B*o.im)*a+B*y*b0 by rw[UpperHalfPlane.coe_im];ring1,
     bJ];ring1
   have A:=(v.mul_left (C*((b0:ℝ)+1)^(2*ν+1))).mul_right (aa (B*y*b0))
   have q:=of_nonneg_of_le (fun _=>aU _) h A
   refine(cw ((norm_tsum_le_tsum_norm q).trans (q.tsum_le_tsum h A)) (aI _)).trans_eq ?_
   rw[tsum_mul_right,tsum_mul_left,aW (C*_*S)]
   have H:aa (B*y*b0)*aa (-2*B*y*b0)=aa (-(B*y)*b0):=by dsimp only[aa];rw[<-bJ];congr 1;ring1
   rw[H,mul_right_comm C _ S]
 · rcases fx c ν (half_pos o.im_pos) (half_pos l.im_pos) with⟨C,_,hC⟩
   have J:Summable fun p:ℕ×ℕ=>ba F ν p.1 p.2*aM o^p.1*aM l^p.2:=of_norm_bounded (((dX
    (2*ν+1) (show 0<B*o.im from mul_pos pi_pos o.im_pos)).mul_of_nonneg (dX (2*ν+1) (show
    0<B*l.im from mul_pos pi_pos l.im_pos))
     (fun n=>ej n _ _) (fun n=>ej n _ _)).mul_left C) fun p=>by
     rw[norm_mul,norm_mul,dY,dY];refine(cw (cw (hC p.1 p.2) (aI _)) (aI _)).trans_eq ?_
     dsimp only[aa];rw[aW (C*_*_),aW (C*_*_),<-bJ,<-bJ,show 2*B*(p.1*(o.im/2)+p.2*(l.im/2)) +
       -2*B*(o:ℂ).im*p.1 + -2*B*(l:ℂ).im*p.2 =
       -(B*o.im)*p.1 + -(B*l.im)*p.2 by
       simp only[UpperHalfPlane.coe_im];ring1,bJ];ring1
   let D (p:ℕ×ℕ):ℂ:=ba F ν p.1 p.2*aM o^p.1*aM l^p.2
   have h2:Summable (D ∘ prodComm ℕ ℕ):=(prodComm ℕ ℕ).summable_iff.mpr J
   refine((prodComm ℕ ℕ).tsum_eq D).symm.trans (h2.tsum_prod.trans (aC fun _=>by
     dsimp only[comp_apply,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,D]
     exact tsum_mul_right))
private lemma iE {k ν : ℕ} {F : ao -> ℂ} (c : bL k F) (h : ∀ j < ν, ∀ a b, ba F j a b = 0) (b
 : ℕ) : ∃ g:eH ((2*k+2 * ν : ℕ):ℤ) ν,∀ a,(dC g.1).coeff a=ba F ν a b := by
 have E:=gx c ν h
 have D:∀(b0:ℕ) (y:ℝ),0<y->Summable fun a:ℕ=>‖ba F ν a b0‖*aa (-2*B*y*a):=fun b0 y hy=>by
  rcases fx c ν (half_pos hy) one_pos with⟨C,_,P⟩
  refine of_nonneg_of_le (fun _=>ah (aU _) (aI _)) (fun a =>(cw (P a b0) (aI _)).trans_eq (by
       dsimp only[aa];rw[aW (C*_*_),<-bJ,show 2*B*(a*(y/2)+b0*1) +
     -2*B*y*a=2*B*b0 + -(B*y)*a by ring1,bJ];ring1))
   ((dX (2*ν+1) (mul_pos pi_pos hy)).mul_left (C*(b0+1)^(2*ν+1)*aa (2*B*b0)))
 have A:=iC c h
 have G:∀ l o:cx,(∑' p:ℕ×ℕ,ba F ν p.1 p.2*aM (dh l)^p.1*aM o^p.2) =(l:ℂ)^(2*k+2*ν) *∑' p:ℕ×ℕ,
   ba F ν p.1 p.2*aM l^p.1*aM o^p.2:=fun l o=>by
  have M:=A (dh l) o 1 0 (dh l).im_pos o.im_pos
  have N:=(A l o l l l.im_pos o.im_pos).const_mul ((l:ℂ)^(2*k))
  have v:=tendsto_nhds_unique (M.congr'<|by
   filter_upwards [nhdsWithin_le_nhds ((fL.preimage (show bl fun t:ℝ=>
    ((l:ℂ),(t:ℂ)*l,(o:ℂ)+(t:ℂ)^2*l) from av.prodMk
    ((bM.mul av).prodMk
     (av.add ((bM.pow 2).mul av))))).mem_nhds
    (by simp[af,l.im_pos,o.im_pos,mul_pos l.im_pos o.im_pos]))] with t ht
   have H:=(c.2.2 _ ht).2.2.2.2;have:=l.ne_zero
   rw[show(-1/(l:ℂ),(t:ℂ)*l/l,(o:ℂ)+(t:ℂ)^2*l-(t*(l:ℂ))^2/l)=((dh l:ℂ),(t:ℂ)*1,(o:ℂ)+(t:ℂ)^2*0)
    from
    bg rfl (bg (by rw[mul_div_cancel_right₀ _ l.ne_zero,mul_one])
     (by linear_combination -(t:ℂ)^2*l*div_self l.ne_zero))] at H
   rw[H];ring1) N
  refine mul_left_cancel₀ (a:=(2*(B:ℂ)*O)^(2*ν)/(2*ν).factorial)
   (by simp[pi_ne_zero,I_ne_zero,Nat.factorial_ne_zero]) ?_
  rw[mul_one] at v;rw[v,mul_pow,pow_add];ring1
 have J:∀ l:cx,(∑' a:ℕ,ba F ν a b*aM (dh l)^a) =(l:ℂ)^(2*k+2*ν)*∑' a:ℕ,ba F ν a b*aM
   l^a:=fun l =>
  iD (d:=fun b0=>(l:ℂ)^(2*k+2*ν)*∑' a,ba F ν a b0*aM l^a) (fA c (dh l)).1 (fun y
   hy=>(((fA (ν:=ν) c l).1 y hy).mul_left
    ‖(l:ℂ)^(2*k+2*ν)‖).congr fun _=>by rw[norm_mul];exact(aW _ _ _).symm)
   (fun o=>by
          rw[<-(fA c _).2,G l o,(fA c l).2,<-bZ]
          exact aC fun _=>(aW _ _ _).symm) b
 let g:=fZ (2*k+2*ν) (fun a=>ba F ν a b) (D b) J
 have q:∀ a,(dC g).coeff a=ba F ν a b:=iA _ _ _ J
 exact⟨⟨g,fun a Q=>(q a).trans (sum_eq_zero fun r _=>by
  rw[E a b ((min_le_left a b).trans_lt Q) r,mul_zero])⟩,q⟩
private lemma fa {w : ℕ} {P Q0 Q1 Q2 Q3 : U} {ζ : ℂ} (c : P.IsHomogeneous (4 * w)) (h :
 b_ P = Q0) (q : ch P = Q1) (r : cL P = Q2) (v : ci P = ζ • Q3) (M : (-1 : ℂ) ^ w *
 ζ = 1) {l : ao} (D : af l) : ak P (l.1+1,l.2.1,l.2.2)=ak Q0 l∧ak P (l.1,l.2.1+1,
 l.2.2)=ak Q1 l∧ak P (l.2.2,l.2.1,l.1)=ak Q2 l∧ak P (l.1,-l.2.1,l.2.2)=ak P l
  ∧ak P (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1)=l.1^(2*w)*ak Q3 l := by
 rcases dx l D with⟨E,A,F,G,_,H⟩;have o:∀ R W,ak R W=eval (fun j=>ae j W) R:=fun _ _=>rfl
 refine⟨by
   rw[o _ (l.1+1,_,_),E,<-h,o,b_,bx];exact Y (eval · P) (bT (ae · l)).1.symm,by
   rw[o _ (l.1,l.2.1+1,_),A,<-q,o,ch,bx];exact Y (eval · P) (bT (ae · l)).2.1.symm,by
   rw[o _ (l.2.2,_,_),F,<-r,o,cL,bx];exact Y (eval · P) (bT (ae · l)).2.2.1.symm,
  by rw[o _ (l.1,-l.2.1,_),G],?_⟩
 let s:=(sqrt 2:ℂ)⁻¹
 let u:Fin 4->ℂ:=![s*(ae 0 l+ae 2 l),s*(ae 1 l+ae 3 l),s*(ae 0 l-ae 2 l),s*(ae 1 l-ae 3 l)]
 have J:(((-O*l.1)^(1/2:ℂ))^4)^w=(-1)^w*l.1^(2*w):=by
  rw[show(4:ℕ)=2*2 from rfl,pow_mul,<-cpow_nat_mul];norm_num
  rw[mul_pow,O,I_sq,neg_one_mul,<-neg_one_mul (l.1^2),mul_pow,<-pow_mul]
 rw[o _ (-1/l.1,_,_),show(fun j=>ae j (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1))
   =((-O*l.1)^(1/2:ℂ))•u by
     rw[H];ext ⟨_|_|_|_|_,_⟩;on_goal 5=>omega
     all_goals exact aW _ _ _,
  fr c,pow_mul,J,show eval u P=ζ*ak Q3 l by
   rw[show eval u P=ak (ci P) l by
    rw[o,ci,bx];exact Y (eval · P) ((bT (ae · l)).2.2.2.2.1 s).symm,
    v,ak,smul_eq_C_mul,map_mul,eval_C]]
 linear_combination l.1^(2*w)*ak Q3 l*M
private lemma gB {w : ℕ} {Q : U} (c : ∀ m ∈ Q.support, 2 * m 0 + 3 * m 1 + 5 * m 2 + 6 * m 3
 = w) : (aeval cj Q).IsHomogeneous (4*w) := by
 rcases eU with⟨_,l,o,A,zB,_⟩;rw[Q.as_sum,map_sum];refine dn _ _ fun m h=>?_
 have:=c m h;rw[aeval_monomial,algebraMap_eq,Finsupp.prod_of_support_subset m (subset_univ _) _
  fun _ _=>pow_zero _,
  Fin.prod_univ_four]
 exact bU ((show 8*m 0+12*m 1+20*m 2+24*m 3=4*w by omega) ▸(((l.pow (m 0)).mul (o.pow (m
  1))).mul (A.pow (m 2))).mul (zB.pow (m 3)))
private lemma iF (d : ℕ) : Fintype.card {l:Fin d × Fin d // l.1 ≤ l.2} = d*(d+1)/2 := by
 rw[Fintype.card_subtype];let c:=univ.filter fun x:Fin d × Fin d=>x.1<x.2
 have o:=card_filter_add_card_filter_not (fun x:Fin d × Fin d=>x.1≤x.2) (s:=univ)
 have q:(univ.filter fun x:Fin d × Fin d=>¬ x.1≤x.2).card=c.card:=card_bij (fun x _=>x.swap)
  (fun _ h=>by simpa[c] using h)
   (fun _ _ _ _ h=>Prod.swap_injective h) fun x h=>⟨x.swap,by simpa[c] using h,x.swap_swap⟩
 have r:(univ.filter fun x:Fin d × Fin d=>x.1≤x.2).card=c.card+d:=by
  rw[<-card_filter_add_card_filter_not (fun x:Fin d × Fin d=>x.1≠x.2)]
  refine congrArg₂ (· + ·) (Y card (by ext;simp[c,lt_iff_le_and_ne])) ((Y card (show
   _=univ.image fun i:Fin d=>(i,i) by
    ext⟨_,_⟩;simp[eq_comm];omega)).trans ?_)
  rw[card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).1];simp
 simp only[card_univ,Fintype.card_prod,c9] at o
 have:2*(univ.filter fun x:Fin d × Fin d=>x.1≤x.2).card=d*(d+1):=(by nlinarith only[o,q,r]);omega
private lemma iG {k : ℕ} {f g : ao -> ℂ} (c : bL k f) (h : bL k g) (t : bQ) : aJ (f+g) t
 = aJ f t+aJ g t := by
 have l:∀{o A:ℝ→ℂ},bl o → bl A →(∫ x in 0..1,(o x+A x))=(∫ x in 0..1,o x)+∫ x in 0..1,A x:=fun
   h1 h2=>integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)
 let q (u:ao->ℂ) (p:cy):=u (p.1+O,p.2.1,p.2.2+O) *aq
  (-2*B*O*(t.1*p.1+t.2.1*p.2.1+t.2.2*p.2.2))
 have v:∀{u},bL k u->bl (q u):=fun r =>
  let J:bl fun p:cy=>(p.1:ℂ):=bM.comp continuous_fst
  let M:bl fun p:cy=>(p.2.1:ℂ):=bM.comp continuous_snd.fst
  let N:bl fun p:cy=>(p.2.2:ℂ):=bM.comp continuous_snd.snd
  ((fw r.1 r.2.1).comp_continuous ((J.add av).prodMk
   (M.prodMk (N.add av))) fun p=>eE p.1 p.2.1 p.2.2).mul
   (cV.comp (av.mul
    (((av.mul J).add (av.mul M)).add (av.mul N))))
 have h2:∀{u},bL k u->bl fun p:ℝ×ℝ=>∫ z in 0..1,q u (p.1,p.2,z):=fun {u}
  r=>continuous_parametric_intervalIntegral_of_continuous' (f:=fun(p:ℝ×ℝ) z=>q u (p.1,p.2,z)) ((v
  r).comp ((continuous_fst.comp continuous_fst).prodMk
   ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) 0 1
 have h1:∀{u},bL k u->bl fun x=>∫ y in 0..1,∫ z in 0..1,q u (x,y,z):=fun {u}
  r=>continuous_parametric_intervalIntegral_of_continuous' (f:=fun x y=>∫ z in 0..1,q u (x,y,z))
  (h2 r) 0 1
 simp only[aJ,bX,c5,ofReal_zero,mul_one,mul_zero,add_zero]
 have H:∀ x y z:ℝ,(f+g) (x+O,y,z+O) *aq (-2*B*O*(t.1*x+t.2.1*y+t.2.2*z)) =
  q f (x,y,z)+q g (x,y,z):=fun _ _ _=>add_mul _ _ _
 simp_rw[H]
 exact(Y _ ((bc fun x _ =>
  have P:bl fun y:ℝ=>(x,y):=av.prodMk continuous_id
  (bc fun y _=>by
   have D:bl fun z:ℝ=>(x,y,z):=av.prodMk (av.prodMk continuous_id)
   exact l ((v c).comp D) ((v h).comp D)).trans
   (l ((h2 c).comp P) ((h2 h).comp P))).trans
  (l (h1 c) (h1 h)))).trans (mul_add _ _ _)
private noncomputable def dD (k : ℕ) : Submodule ℂ (ao->ℂ) :=
  { carrier := {f | bL k f∧∀ l,¬ af l->f l=0}
    zero_mem':=⟨⟨fun _ _ _=>differentiableAt_const 0,fun _ _=>⟨0,le_rfl,fun _ _ =>
     norm_zero.le⟩,
     fun _ _=>⟨rfl,rfl,rfl,rfl,(mul_zero _).symm⟩⟩,fun _ _=>rfl⟩
    add_mem':=fun {_ _} ⟨h1,z1⟩ ⟨h2,z2⟩=>⟨⟨fun l W h=>(h1.1 l W h).add (h2.1 l W h),fun c hc
     => by
      rcases h1.2.1 c hc with⟨A,hA,bA⟩;rcases h2.2.1 c hc with⟨zB,hB,o⟩
      exact⟨A+zB,add_nonneg hA hB,fun l h =>(norm_add_le _ _).trans (add_le_add (bA l h) (o l
       h))⟩,
     fun l h=>by
      rcases h1.2.2 l h with⟨a1,a2,a3,a4,a5⟩;rcases h2.2.2 l h with⟨b1,b2,b3,D,E⟩
      exact⟨congr_arg₂ (· + ·) a1 b1,congr_arg₂ (· + ·) a2 b2,congr_arg₂ (· + ·) a3 b3,
       congr_arg₂ (· + ·) a4 D,(congr_arg₂ (· + ·) a5 E).trans (mul_add _ _ _).symm⟩⟩,
     fun l h=>(congr_arg₂ (· + ·) (z1 l h) (z2 l h)).trans (add_zero 0)⟩
    smul_mem':=fun r {_} ⟨h1,z1⟩=>⟨⟨fun l W h=>(h1.1 l W h).const_mul r,fun c hc=>by
      rcases h1.2.1 c hc with⟨A,hA,bA⟩
      exact⟨‖r‖*A,ah (aU r) hA,fun l h =>
       (norm_mul r _).trans_le (aE (bA l h) (aU r))⟩,
     fun l h=>by
      rcases h1.2.2 l h with⟨a1,a2,a3,a4,a5⟩
      exact⟨Y (r * ·) a1,Y (r * ·) a2,Y (r * ·) a3,Y (r * ·) a4,(Y (r * ·) a5).trans
       (df _ _ _)⟩⟩,
     fun l h=>(Y (r * ·) (z1 l h)).trans (mul_zero r)⟩ }
private def cQ (k : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
 (range (k+1) ×ˢ range (k+1) ×ˢ range (k+1) ×ˢ range (k+1)).filter fun t=>2*t.1+3
  *t.2.1+5*t.2.2.1+6*t.2.2.2=k
private lemma iH (k : ℕ) (E : Submodule ℂ (dD k)) [dA ℂ E] : finrank ℂ E ≤ (cQ k).card := by
 let zO (t:bQ):dD k →ₗ[ℂ] ℂ :=
  { toFun:=fun f=>aJ f.1 t
    map_add':=fun f g=>iG f.2.1 g.2.1 t
    map_smul':=fun r f=>by
     change bX (fun T=>r*f.1 T) (1,0,1) t=r*bX f.1 (1,0,1) t
     simp only[bX,aW];simp_rw[dz];ring1 }
 let N (j a b:ℕ):dD k →ₗ[ℂ] ℂ :=∑ r∈Icc (-2*((a:ℤ)+b)) (2*((a:ℤ)+b)),((r:ℂ)^(2*j))•zO (a,r,b)
 have o:∀ j a b f,N j a b f=ba f.1 j a b:=fun _ _ _ _=>by
  dsimp only[N,zO,ba];rw[LinearMap.sum_apply];exact ag rfl fun _ _=>rfl
 let W (l:ℕ):Submodule ℂ (dD k) :=
  { carrier:={f | ∀ j<l,∀ a b,ba f.1 j a b=0}
    zero_mem':=fun j _ a b=>(o j a b 0).symm.trans (map_zero (N j a b))
    add_mem':=fun {f g} hf hg j hj a b=>by rw[<-o,map_add,o,o,hf j hj a b,hg j hj a b,add_zero]
    smul_mem':=fun r {f} hf j hj a b=>by
     rw[<-o,map_smul,o,hf j hj a b,ct,mul_zero] }
 let L (l:ℕ):=if 5*l≤k then if(2*k-10*l)%12=2 then (2*k-10*l)/12 else (2*k-10*l)/12+1 else 0
 have G:∀ l,∃(d:ℕ) (φ:W l →ₗ[ℂ] ({ij:Fin d × Fin d // ij.1 ≤ ij.2}->ℂ)),d≤L l∧∀ x,φ x=0->x.1∈W
   (l+1):=fun l=>by
  let zU:=eH ((2*k+2*l:ℕ):ℤ) l;let d:=finrank ℂ zU;have hd:d≤L l:=by
   have h1:=gA l ((2*k+2*l:ℕ):ℤ);rw[iB _ ⟨(k:ℤ)-5*l,by push_cast;ring1⟩] at h1
   dsimp only[d,zU,L];by_cases h5:5*l≤k
   · rw[ai h5];rwa[ad (by omega),show(((2*k+2*l:ℕ):ℤ)-12*l).toNat =2*k-10*l by omega] at h1
   · rw[ad h5];rwa[ai (by omega)] at h1
  let M:=(2*k+2*l)/12+1
  let J:zU →ₗ[ℂ] (Fin M→ℂ):=(LinearMap.pi fun m:Fin M=>di _ m.1).comp zU.subtype
  let zB:=finBasis ℂ zU
  obtain⟨u4,h6⟩:=J.exists_leftInverse_of_injective<|LinearMap.ker_eq_bot.mpr fun g1 g2
   h=>cf<|sub_eq_zero.mp<|ModularForm.sturm_bound_levelOne_nat<|by
    rw[<-ENat.add_one_le_iff (ENat.natCast_ne_top _),<-cast_one,<-Nat.cast_add]
    refine PowerSeries.le_order _ _ fun m hm=>?_;have:=congrFun h ⟨m,by exact_mod_cast hm⟩
    dsimp only[J,LinearMap.comp_apply,LinearMap.pi_apply,Submodule.coe_subtype,di,LinearMap.coe_mk,
     AddHom.coe_mk] at this
    change (di _ m) (g1.1-g2.1)=0;rw[map_sub];exact sub_eq_zero.mpr this
  let A (i:Fin d) (m:Fin M):=zB.coord i (u4 (Pi.single m 1))
  have P:∀ i (g:zU),zB.coord i g=∑ m:Fin M,A i m*(dC g.1).coeff m.1:=fun i g=>by
    conv_lhs=>rw[<-LinearMap.id_apply (R:=ℂ) g,<-h6,LinearMap.comp_apply,show J g=∑ m:Fin M,J g
     m•Pi.single m (1:ℂ) by
      ext x;rw[Finset.sum_apply,sum_eq_single x (fun m _ h=>by
       rw[Pi.smul_apply,Pi.single_eq_of_ne h.symm,smul_zero])
       (fun h=>absurd (mem_univ x) h),Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one],
     map_sum,map_sum]
    exact ag rfl fun _ _=>by rw[map_smul,map_smul,smul_eq_mul,mul_comm];rfl
  let K (i j:Fin d):W l →ₗ[ℂ] ℂ :=∑ a:Fin M,∑ b:Fin M,(A i a*A j b)•(N l a.1 b.1).comp (W l).subtype
  refine⟨d,LinearMap.pi fun p=>K p.1.1 p.1.2,hd,fun x hx j hj a b=>?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | hj
  · exact x.2 j hlt a b
  subst j
  have ab:∀ a0 b0,ba x.1.1 l a0 b0=ba x.1.1 l b0 a0:=fun a0 b0=>by
   simp only[ba,add_comm (a0:ℤ) b0];exact ag rfl fun r _=>by rw[((eF x.1.2.1).2.2.1 (a0,r,b0)).1]
  have H:∀ i j,K i j x=∑ a:Fin M,∑ b:Fin M,
    A i a*A j b*ba x.1.1 l a.1 b.1:=fun _ _=>by
   dsimp only[K];rw[LinearMap.sum_apply];exact ag rfl fun _ _=>by
    rw[LinearMap.sum_apply];exact ag rfl fun _ _=>by change _*_*N _ _ _ x.1=_;rw[o]
  have h7:∀ i j,K i j x=0:=fun i j=>(le_total i j).elim (fun h=>congrFun hx ⟨(i,j),h⟩) fun h=>by
    rw[H,sum_comm,<-show K j i x=0 from congrFun hx ⟨(j,i),h⟩,H]
    exact ag rfl fun _ _=>ag rfl fun _ _=>by rw[ab];ring1
  have hr:=iE x.1.2.1 x.2;let v (i:Fin d):zU:=∑ ma:Fin M,A i ma•(hr ma.1).choose
  have h8:∀ i b0,(dC (v i).1).coeff b0 =∑ ma:Fin M,A i ma*ba x.1.1 l ma.1 b0:=fun i b0=>by
   change di _ b0 (zU.subtype (v i))=_;simp only[v,map_sum,map_smul,Submodule.coe_subtype,ct]
   exact ag rfl fun ma _=>Y (_ * ·) (((hr ma.1).choose_spec b0).trans (ab b0 _))
  have a1:∀ i,v i=0:=fun i=>zB.ext_elem fun j=>by
   simp only[map_zero,Finsupp.zero_apply];change zB.coord j (v i)=0;rw[P,<-h7 i j,H]
   simp_rw[h8,mul_sum];rw[sum_comm];exact ag rfl fun _ _=>ag rfl fun _ _=>by ring1
  have V:(hr b).choose=0:=zB.ext_elem fun i=>by
   simp only[map_zero,Finsupp.zero_apply];change zB.coord i _=0;rw[P];simp_rw[(hr b).choose_spec]
   exact(h8 i b).symm.trans (by rw[a1 i];exact map_zero (di _ b))
  rw[<-(hr b).choose_spec a,V];exact map_zero (di _ a)
 let D:=k/5+1
 have zY:W D = ⊥ := eq_bot_iff.mpr fun f hf=>by
  have Z:∀ m,f∈W m:=fun m=>by
   induction m with
   | zero=>exact fun _ h=>absurd h (Nat.not_lt_zero _)
   | succ m ih =>
    refine(lt_or_ge m D).elim (fun hm j hj=>hf j (hj.trans_le hm)) fun hm=>?_
    rcases G m with⟨dm,_,u5,hker⟩;have h0:dm=0:=by
      dsimp only[L] at u5;rw[ad (show ¬ 5*m≤k by omega)] at u5;omega
    exact hker ⟨f,ih⟩ (funext fun p=>elim0 (h0▸p.1.1))
  refine cf (funext fun T=>?_);by_cases u0:af T
  · change f.1 T=0;rw[<-((eF f.2.1).2.2.2.1 T u0).tsum_eq]
    refine(aC fun⟨a,r,b⟩=>?_).trans tsum_zero
    by_cases h0:aJ f.1 (a,r,b)=0
    · simp[h0]
    rcases (eF f.2.1).2.1 _ h0 with⟨ha,hb,_⟩
    lift a to ℕ using ha;lift b to ℕ using hb
    simp[gx f.2.1 (min a b+1) (Z _) a b (Nat.lt_succ_self _) r]
  · exact f.2.2 T u0
 have Q:(∑ l∈range D,L l*(L l+1)/2)=(cQ k).card:=by
  rw[show(cQ k).card=∑ l∈range D,((cQ k).filter fun t=>t.2.2.1=l).card by
   rw[<-card_biUnion fun _ _ _ _ h=>disjoint_left.mpr fun _ a b=>h ((ck a).2.symm.trans (ck b).2)]
   exact Y card (by
    ext t;simp only[cQ,mem_biUnion,mem_range,mem_filter];exact⟨fun h=>⟨t.2.2.1,by omega,h,rfl⟩,
    fun⟨_,_,h,_⟩=>h⟩)]
  refine ag rfl fun l u6=>?_;have h5:5*l≤k:=by have:=mem_range.mp u6;omega
  simp only[L,ai h5];rw[iz (2*k-10*l) ⟨k-5*l,by omega⟩]
  have h9:∀ q,q∈cQ k↔((q.1<k+1∧q.2.1<k+1∧q.2.2.1<k+1∧q.2.2.2<k+1)
    ∧2*q.1+3*q.2.1+5*q.2.2.1+6*q.2.2.2=k):=fun _=>by
   simp only[cQ,mem_filter,mem_product,mem_range]
  exact card_bij (fun a _=>(a.1,a.2.1,l,a.2.2)) (fun⟨_,_,_⟩ h=>by
    rw[mem_filter,h9]
    simp only[mem_filter,mem_product,mem_range] at h;dsimp only;omega)
   (fun⟨_,_,_⟩ _ ⟨_,_,_⟩ _ h=>by simp only[cn] at h;simp only[h])
   fun⟨a,b,c,d⟩ h=>⟨(a,b,d),by
    rw[mem_filter,h9] at h;simp only[mem_filter,mem_product,mem_range];dsimp only at h ⊢;omega,
    by have:=(ck h).2;dsimp only at this;simp only[this]⟩
 let ι:=(dD k).subtype.comp E.subtype
 let F (l:ℕ):Submodule ℂ (ao->ℂ):=(E ⊓ W l).map (dD k).subtype
 have hF (m:ℕ):F m≤LinearMap.range ι:=by rintro _ ⟨x,h,rfl⟩;exact⟨⟨x,h.1⟩,rfl⟩
 have am (m:ℕ):dA ℂ (F m):=Submodule.finiteDimensional_of_le (hF m)
 have h4:∀ n,finrank ℂ (F 0) ≤ finrank ℂ (F n) +∑ l∈range n,L l*(L l+1)/2:=fun n=>by
  induction n with
  | zero=>simp
  | succ l ih =>
   rcases G l with⟨d,φ,hd,hker⟩;have mV {x:F l}:x.1∈dD k:=by rcases x.2 with⟨y,_,h⟩;exact h▸y.2
   let jw:F l →ₗ[ℂ] W l:={
    toFun:=fun x=>⟨⟨x.1,mV⟩,by
     rcases x.2 with⟨y,h,e⟩;exact(cf e.symm:⟨x.1,mV⟩=y)▸h.2⟩,
    map_add':=fun _ _=>rfl,map_smul':=fun _ _=>cf (cf rfl) }
   let ψ:=φ.comp jw
   let jk:LinearMap.ker ψ →ₗ[ℂ] F (l+1):={
    toFun:=fun x=>⟨x.1.1,⟨x.1.1,mV⟩,⟨by
     rcases x.1.2 with⟨y,h,e⟩;exact(cf e.symm:⟨x.1.1,mV⟩=y)▸h.1,hker (jw x.1) x.2⟩,rfl⟩,
    map_add':=fun _ _=>rfl,map_smul':=fun _ _=>cf rfl }
   have:=am l;have:=am (l+1)
   have a2:finrank ℂ (LinearMap.ker ψ) ≤ finrank ℂ (F (l+1)) :=
    LinearMap.finrank_le_finrank_of_injective (f:=jk) fun _ _ h=>cf (cf (Subtype.mk.inj h))
   have a3:finrank ℂ (LinearMap.range ψ)≤L l*(L l+1)/2 :=((finrank_le _).trans_eq ((finrank_pi
    _).trans (iF d))).trans (Nat.div_le_div_right (Nat.mul_le_mul hd (Nat.add_le_add_right hd 1)))
   have:=LinearMap.finrank_range_add_finrank_ker (K:=ℂ) (V:=F l) ψ;rw[sum_range_succ];omega
 have u3:=h4 D;have:=am D
 rwa[show F 0=LinearMap.range ι from le_antisymm (hF 0) (by
   rintro _ ⟨e,rfl⟩;exact⟨e.1,⟨e.2,fun _ h=>absurd h (Nat.not_lt_zero _)⟩,rfl⟩),
  (LinearEquiv.ofInjective ι (Subtype.val_injective.comp Subtype.val_injective)).finrank_eq.symm,
  (Submodule.finrank_eq_zero (S:=F D)).mpr (eq_bot_iff.mpr (by
   rintro _ ⟨x,h,rfl⟩;have:x∈W D:=h.2;rw[zY,Submodule.mem_bot] at this
   simp[this])),zero_add,Q] at u3
private lemma gC {k : ℕ} {G : ao -> ℂ} (r : bL k G) : ∃ v:dD k,∀ o,af o->v.1 o=G o
 := by
 let H:=Classical.decPred af
 exact⟨⟨fun o => @ite _ (af o) (H o) (G o) 0,⟨fun o W l=>(r.1 o W l).congr_of_eventuallyEq (by
     filter_upwards [(fL.preimage (av.add (continuous_id.smul av):bl fun t:ℂ=>o+t•W)).mem_nhds
      (show af (o+(0:ℂ)•W) by simpa only[zero_smul,add_zero] using l)]
      with _ ht;exact @if_pos _ (H _) ht _ _ _),
    fun c N=>by
     rcases r.2.1 c N with⟨M,P,Q⟩;exact⟨M,P,fun o h=>by
      dsimp only;rw[@if_pos _ (H o) (fm N.le h)];exact Q o h⟩,
    fun o l=>by
     have p:∀ W,af W -> @ite ℂ (af W) (H W) (G W) 0=G W:=fun W h => @if_pos _ (H W) h _ _ _
     have q:∀{W}{x},af W->G W=x -> @ite ℂ _ (H W) (G W) 0=x:=fun h e=>(p _ h).trans e
     have J:=(p o l).symm;rcases r.2.2 o l with⟨r1,r2,A,zB,D⟩
     exact⟨q (fV l) (r1.trans J),q (gv l) (r2.trans J),q
      ⟨l.2.1,l.1,by linarith only[l.2.2]⟩ (A.trans J),
      q (fW l) (zB.trans J),
      q (kK l) (D.trans (Y (_ * ·) J))⟩⟩,
   fun o h => @if_neg _ (H o) h _ _ _⟩,fun o h => @if_pos _ (H o) h _ _ _⟩
private lemma fB (i : Fin 4) : bL (![2,3,5,6] i) (ak (cj i)) := by
 rcases eU with⟨_,o,A,zB,D,c,j0,j1,j2,j3⟩
 exact⟨eh _,fun _=>gt _,fun _ l =>
  match i with
  | 0=>fa (w:=2) o (c 0).1 (c 0).2.1 (c 0).2.2.1 (j0.trans (one_smul ℂ _).symm) (by ring1) l
  | 1=>fa (w:=3) A (c 1).1 (c 1).2.1 (c 1).2.2.1 (j1.trans (neg_one_smul ℂ _).symm) (by ring1) l
  | 2=>fa (w:=5) zB (c 2).1 (c 2).2.1 (c 2).2.2.1 (j2.trans (neg_one_smul ℂ _).symm) (by ring1) l
  | 3=>fa (w:=6) D (c 3).1 (c 3).2.1 (c 3).2.2.1 (j3.trans (one_smul ℂ _).symm) (by ring1) l⟩
private lemma iI {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*} [Fintype ι] {b : ι -> V} (h
 : LinearIndependent ℂ b) (v : V) (l : ∀ (E : Submodule ℂ V) [dA ℂ E], finrank ℂ E ≤ Fintype.card
 ι) : ∃ c : ι -> ℂ,∑ t,c t•b t=v := by
 let S:=span ℂ (Set.range b)
 have:dA ℂ S:=FiniteDimensional.span_of_finite ℂ (Set.finite_range _);let E:=S ⊔ span ℂ {v}
 have:dA ℂ E:=Submodule.finiteDimensional_sup S _
 have o:S=E:=Submodule.eq_of_le_of_finrank_eq le_sup_left<|le_antisymm (finrank_mono le_sup_left)
  ((l E).trans_eq (finrank_span_eq_card h).symm)
 have q:v∈S:=by rw[o];exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
 exact(mem_span_range_iff_exists_fun ℂ).mp q
private lemma iJ (k : ℕ) (F : ao -> ℂ) (q : bL k F) : ∃ Q:U,(∀ m∈Q.support,2*m 0 +
 3*m 1+5*m 2+6*m 3=k)∧∀ o,af o->F o=ak (aeval cj Q) o := by
 let l (t:ℕ×ℕ×ℕ×ℕ):Fin 4 →₀ ℕ :=Finsupp.equivFunOnFinite.symm ![t.1,t.2.1,t.2.2.1,t.2.2.2]
 have zB:Injective l:=fun _ _ h=>by
  have e i:=Y (fun f:Fin 4 →₀ ℕ=>f i) h;exact bg (e 0) (bg (e 1) (bg (e 2) (e 3)))
 have A:∀{w G},bL w G->∀ e,bL (w*e) fun o=>G o^e:=fun hG e=>by
  induction e with
  | zero=>exact⟨fun _ _ _=>differentiableAt_const 1,
      fun _ _=>⟨1,zero_le_one,fun _ _=>by simp⟩,fun _ _=>by simp⟩
  | succ _ ih=>simpa[mul_add,pow_succ] using ft ih hG
 have J (t:cQ k):=gC (k:=k) (G:=ak (aeval cj (monomial (l t.1) 1))) (by
   have he:ak (aeval cj (monomial (l t.1) 1))=fun o=>ak (cj 0) o^t.1.1*ak (cj 1)
     o^t.1.2.1 *
      ak (cj 2) o^t.1.2.2.1*ak (cj 3) o^t.1.2.2.2:=funext fun _=>by
    rw[ak,aeval_monomial,map_one,one_mul,Finsupp.prod_of_support_subset _
     (subset_univ _) _ (fun _ _=>pow_zero _),Fin.prod_univ_four]
    simp only[map_mul,map_pow];rfl
   rw[he];have hm:∀{m G},m=k->bL m G->bL k G:=by rintro _ _ rfl h;exact h
   exact hm (ck t.2).2 (ft (ft (ft (A (fB 0) _) (A (fB 1) _)) (A (fB 2) _)) (A (fB 3)
    _)))
 let H (t:cQ k):dD k:=(J t).choose
 let r (c:cQ k->ℂ):U:=∑ t:cQ k,monomial (l t.1) (c t)
 have v:∀ c m,m∈(r c).support->2*m 0+3*m 1+5*m 2+6*m 3=k:=fun c m hm=>by
   rcases mem_biUnion.mp (support_sum hm) with⟨t,_,ht⟩
   obtain rfl:m=l t.1:=ds fun h=>by simp[coeff_monomial,Ne.symm h] at ht
   exact(ck t.2).2
 have K:∀ c o,af o->(∑ t:cQ k,c t•H t).1 o =
   ak (aeval cj (r c)) o:=fun c o D=>by
  simp only[r,ak,Submodule.coe_sum,
   Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,ct,map_sum]
  exact ag rfl fun t _=>by
   rw[(J t).choose_spec o D,ak,aeval_monomial,aeval_monomial,algebraMap_eq,map_one,one_mul,map_mul,
    eval_C]
 have L:LinearIndependent ℂ H:=Fintype.linearIndependent_iff.mpr fun c hc=>by
  have h0:r c=0:=eU.1<|by
   rw[map_zero]
   exact dy (gB (v c)) fun o D =>(K c o D).symm.trans (congrFun (Y Subtype.val
    hc) o)
  intro t;have h1:=Y (fun P:U=>P.coeff (l t.1)) h0
  simp only[r,coeff_sum,coeff_monomial,coeff_zero] at h1
  rwa[sum_eq_single t (fun b _ hb=>ad fun e=>hb (cf (zB e))) (fun h=>absurd (mem_univ t) h),
   ai rfl] at h1
 rcases gC q with⟨N,M⟩;rcases iI L N (fun E _=>(iH k E).trans_eq (card_coe (cQ k)).symm) with⟨c,hc⟩
 exact⟨r c,v c,fun o D =>((M o D).symm.trans (congrFun (Y Subtype.val hc) o).symm).trans (K c
  o D)⟩
private abbrev bR := (Fin 2 × Fin 2) × (Fin 2 × Fin 2)
private def cK (x : bR) : bR :=
 (x.1,(⟨(x.2.1.1+(1-x.1.1.1)) % 2,Nat.mod_lt _ (by omega)⟩,x.2.2))
private def dj (x : bR) : bR :=
 (x.1,(⟨(x.2.1.1+x.1.2.1) % 2,Nat.mod_lt _ (by omega)⟩,⟨(x.2.2.1+x.1.1.1) % 2,Nat.mod_lt _
  (by omega)⟩))
private def dk (x : bR) : bR:=((x.1.2,x.1.1),(x.2.2,x.2.1))
private def cB (x : bR) : bR:=((x.2.1,x.1.2),(x.1.1,x.2.2))
private lemma iK (x : bR) : cK (cK x)=x∧dj (dj x)=x∧dk (dk x)=x∧cB (cB x)=x
 ∧ (x∈bn->cK x∈bn∧dj x∈bn∧dk x∈bn∧cB x∈bn)
 := by
 rcases x with⟨⟨a,b⟩,⟨c,d⟩⟩
 rcases bD a with rfl|rfl<;>rcases bD b with rfl|rfl<;>
  rcases bD c with rfl|rfl<;>rcases bD d with rfl|rfl<;>
  exact⟨rfl,rfl,rfl,rfl,fun h=>by
   have l:=(mem_filter.mp h).2;dsimp only[er,val_zero,val_one] at l
   first | exact⟨mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,
    mem_filter.mpr ⟨mem_univ _,rfl⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩ |
     exact absurd l Bool.false_ne_true⟩
private noncomputable def bo (x : bR) : U:=au x.1 x.2^4
private lemma iL : (∀ x∈bn,(bo x).IsHomogeneous 8)∧(∀ x∈bn,b_ (bo x) =
 bo (cK x)∧ch (bo x)=bo (dj x)∧cL (bo x)=bo (dk x)∧ci (bo x)=bo (cB
 x))∧(∀ x∈bn,∀ y∈bn,x≠y -> eval ![7,3,2,(1:ℂ)] (bo x)≠eval ![7,3,2,
 (1:ℂ)] (bo y)) := by
 have M:∀ u v,(au u v).IsHomogeneous 2:=fun _ _=>dn _ _ fun _ _ =>(bU
  (isHomogeneous_X ℂ _)).mul (isHomogeneous_X ℂ _)
 refine⟨fun _ _=>(M _ _).pow 4,fun⟨⟨a0,a1⟩,⟨b0,b1⟩⟩ hab=>?_,fun u h1 v h2 am=>?_⟩
 · have o:∀(v:Fin 4->U) (u:bR) (Q:U) (D:ℂ),D^4=1 ->(∀ x:Fin 4->ℂ,eval (fun i=>eval x (v i))
     (au u.1 u.2)=D*eval x Q)->aG v (bo u)=Q^4 :=
    fun _ _ _ _ A h=>bz fun x=>by rw[bo,map_pow,map_pow,bx,h x,mul_pow,A,one_mul,map_pow]
   have l:∀ k:ℕ,((-1:ℂ)^k)^4=1:=fun _=>by rw[<-pow_mul,mul_comm,pow_mul];norm_num1;exact one_pow _
   have hT:∀ u:bR,(∀ x,eval ![x 0,x 1,O*x 2,O*x 3] (au u.1 u.2)=O^u.1.1.1*eval x (au (cK
     u).1 (cK u).2))->b_ (bo u)=bo (cK u) :=
    fun u h=>o _ u _ _ (by rw[<-pow_mul,mul_comm,pow_mul,show O^4=1 by
      dsimp only[O];linear_combination (Complex.I^2-1)*I_sq,one_pow]) fun x
     =>(Y (eval · _) (bT x).1).trans (h x)
   have E:∀ u:bR,(∀ x,eval ![x 0,x 1,x 2,-x 3] (au u.1 u.2) =(-1)^(u.1.1.1*u.1.2.1)*eval x (au
     (dj u).1 (dj u).2)) ->
     ch (bo u)=bo (dj u):=fun u h=>o _ u _ _ (l _) fun x =>
    (Y (eval · _) (bT x).2.1).trans (h x)
   have hW:∀ u:bR,(∀ x,eval ![x 0,x 2,x 1,x 3] (au u.1 u.2)=eval x (au (dk u).1 (dk u).2))
     ->
     cL (bo u)=bo (dk u):=fun u h=>o _ u _ 1 (one_pow 4) fun x=>by
    rw[one_mul];exact(Y (eval · _) (bT x).2.2.1).trans (h x)
   have hJ:∀ u:bR,(∀ x,eval ![x 0+x 2,x 1+x 3,x 0-x 2,x 1-x 3] (au u.1
     u.2)=2*(-1)^(u.1.1.1*u.2.1.1) *eval x (au (cB u).1 (cB u).2)) ->
     ci (bo u)=bo (cB u) :=
    fun u h=>o _ u _ _ (l (u.1.1.1*u.2.1.1)) fun x=>by
    let N:U:=C (sqrt 2:ℂ)⁻¹
    have he:(fun i:Fin 4=>eval x (![N*(X 0+X 2),N*(X 1+X 3),N*(X 0-X 2),N*(X 1-X 3)] i))=(sqrt
      2:ℂ)⁻¹ • ![x 0+x 2,x 1+x 3,x 0-x 2,x 1-x 3]:=by
     exact((bT x).2.2.2.2.1 _).trans
      (funext fun | 0=>rfl | 1=>rfl | 2=>rfl | 3=>rfl)
    change eval _ _=_;rw[he,fr (M _ _),eo,h x];ring1
   have J y:=(dc y).2;have fz (u:Fin 2):u=0∨u=1:=match u with | 0=>.inl rfl | 1=>.inr rfl
   have w2 {a b c d:ℂ} : (![a,b,c,d]:Fin 4->ℂ) 2=c:=rfl
   have w3 {a b c d:ℂ} : (![a,b,c,d]:Fin 4->ℂ) 3=d:=rfl
   have ho:(a0.1*b0.1+a1.1*b1.1)%2=0:=by
    simpa only[bn,er,mem_filter,mem_univ,true_and,beq_iff_eq] using hab
   have hI (u v:ℂ):O*u*(O*v)=-(u*v):=by dsimp only[O];linear_combination u*v*I_sq
   have ab (u:ℂ):(O*u)^2=-u^2:=by dsimp only[O];linear_combination u^2*I_sq
   rcases fz a0 with rfl|rfl<;>rcases fz a1 with rfl|rfl<;>
    rcases fz b0 with rfl|rfl<;>rcases fz b1 with rfl|rfl<;>
    dsimp only[val_zero,val_one] at ho<;>first | omega |
     exact⟨hT _ fun x=>by
       rcases J ![x 0,x 1,O*x 2,O*x 3] with⟨a,b,c,d,e,f,g,k,m,n⟩
       rcases J x with⟨A,H,P,Q,R,S,zU,V,W,Z⟩
       simp only[cK,val_zero,val_one,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMod,Fin.zero_eta,
        Fin.mk_one,a,b,c,d,e,f,g,k,m,n,A,H,P,Q,R,S,zU,V,W,Z,w2,w3,aB,aH,hI,ab];ring1,
      E _ fun x=>by
       rcases J ![x 0,x 1,x 2,-x 3] with⟨a,b,c,d,e,f,g,k,m,n⟩;rcases J x with⟨A,H,P,Q,R,S,zU,V,W,Z⟩
       simp only[dj,val_zero,val_one,Nat.reduceAdd,Nat.reduceMod,Fin.zero_eta,
         Fin.mk_one,a,b,c,d,e,f,g,k,m,n,
         A,H,P,Q,R,S,zU,V,W,Z,w2,w3,aB,aH];ring1,
      hW _ fun x=>by
       rcases J ![x 0,x 2,x 1,x 3] with⟨a,b,c,d,e,f,g,k,m,n⟩;rcases J x with⟨A,H,P,Q,R,S,zU,V,W,Z⟩
       simp only[dk,a,b,c,d,e,f,g,k,m,n,A,H,P,Q,R,S,zU,V,W,Z,w2,w3,aB,aH]<;>ring1,
      hJ _ fun x=>by
       rcases J ![x 0+x 2,x 1+x 3,x 0-x 2,x 1-x 3] with⟨a,b,c,d,e,f,g,k,m,n⟩
       rcases J x with⟨A,H,P,Q,R,S,zU,V,W,Z⟩
       simp only[cB,val_zero,val_one,a,b,c,d,e,f,g,k,m,n,A,H,P,Q,R,S,zU,V,W,Z,w2,w3,aB,aH]
       ring1⟩
 · let H (w:bR):=match w.1.1.1,w.1.2.1,w.2.1.1,w.2.2.1 with
    | 0,0,0,0=>63 | 0,0,0,1=>43 | 0,0,1,0=>53 | 0,0,1,1=>37
    | 0,1,0,0=>46 | 0,1,1,0=>38 | 1,0,0,0=>34 | 1,0,0,1=>22
    | 1,1,0,0=>26 | _,_,_,_=>2
   have hn:∀ w∈bn,eval ![7,3,2,(1:ℂ)] (bo w)=((H w^4:ℕ):ℂ):=by
    rcases (dc ![7,3,2,(1:ℂ)]).2 with⟨e0,e1,e2,e3,e4,e5,e6,e7,e8,e9⟩
    have w2:(![7,3,2,(1:ℂ)] 2)=2:=rfl;have w3:(![7,3,2,(1:ℂ)] 3)=1:=rfl
    rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ hw;have he:=(mem_filter.mp hw).2
    rcases bD a with rfl|rfl<;>rcases bD b with rfl|rfl<;>
     rcases bD c with rfl|rfl<;>rcases bD d with rfl|rfl<;>
     first | exact absurd he Bool.false_ne_true |
      (simp only[bo,map_pow,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,w2,w3,H,bw,aZ,aB,aH]
       norm_num1)
   let rk:ℕ->ℕ:=fun
    | 63=>0 | 43=>1 | 53=>2 | 37=>3 | 46=>4 | 38=>6 | 34=>8
    | 22=>9 | 26=>12 | _=>15
   have hi:∀ w∈bn,w.1.1.1*8+w.1.2.1*4+w.2.1.1*2+w.2.2.1=rk (H w):=by
    rintro⟨⟨p,q⟩,⟨r,s⟩⟩ hw
    rcases bD p with rfl|rfl<;>rcases bD q with rfl|rfl<;>
     rcases bD r with rfl|rfl<;>rcases bD s with rfl|rfl<;>
     first | rfl | nomatch (mem_filter.mp hw).2
   rw[hn u h1,hn v h2];intro he;refine am ?_
   have:=(hi u h1).trans ((Y rk ((Nat.pow_left_inj (by omega)).mp (Nat.cast_injective he))).trans
    (hi v h2).symm)
   have:=u.1.1.2;have:=u.1.2.2;have:=u.2.1.2;have:=u.2.2.2
   have:=v.1.1.2;have:=v.1.2.2;have:=v.2.1.2;have:=v.2.2.2
   exact bg (bg (Fin.ext (by omega)) (Fin.ext (by omega))) (bg (Fin.ext (by omega)) (Fin.ext
    (by omega)))
private lemma fb {n : ℕ} {H : cJ n} (c : H.IsSymm) : (∀ x y,ax H y x=ax H x y)∧(∀ x
 y z (r s:ℂ),ax H x (r•y+s•z)=r*ax H x y+s*ax H x z)∧(∀ x y z (r s :
 ℂ),ax H (r•x+s•y) z=r*ax H x z+s*ax H y z)∧(∀ x y,aL H (x+y) =
 aL H x+2*ax H x y+aL H y)∧(∀ x (r:ℂ),aL H (r•x)=r^2*aL H x)∧(∀
 a b:Fin n -> ℤ,ax H (fun i=>(a i:ℂ)) (fun i=>(b i:ℂ))=((dotProduct a (H.mulVec b) :
 ℤ):ℂ)) := by
 have h:∀ x y,ax H y x=ax H x y:=fun x y=>by
  rw[ax,dotProduct_mulVec,dotProduct_comm,<-mulVec_transpose,<-Matrix.transpose_map,c.eq];rfl
 have l:∀ x y z (r s:ℂ),ax H x (r•y+s•z)=r*ax H x y+s*ax H x z:=fun x y z r s=>by
   simp[ax,Matrix.mulVec_add,Matrix.mulVec_smul,dotProduct_add,dotProduct_smul]
 have o:∀ x y z (r s:ℂ),ax H (r•x+s•y) z=r*ax H x z+s*ax H y z :=
  fun x y z r s=>by rw[h,l,h z,h z]
 refine⟨h,l,o,fun x y=>?_,fun x r=>?_,fun a b=>by simp[ax,dotProduct,Matrix.mulVec]⟩
 · have v:x+y=(1:ℂ)•x+(1:ℂ)•y:=by
    simp
   have h1:=o x y (x+y) 1 1;have h2:=l x x y 1 1;have q:=l y x y 1 1;rw[<-v] at h1 h2 q
   exact show ax H (x+y) (x+y)=ax H x x+2*ax H x y+ax H y y by rw[h1,h2,q,h y x];ring1
 · have h1:=o x 0 (r•x) r 0;have h2:=l x x 0 r 0
   simp only[zero_smul,add_zero,zero_mul] at h1 h2
   exact show ax H (r•x) (r•x)=r^2*ax H x x by rw[h1,h2];ring1
private noncomputable def cC {n : ℕ} (H : cJ n) (v : Fin n -> ℤ) (ab : bR) (o : ao) (p : (Fin n
 -> ℤ) × (Fin n -> ℤ)) : ℂ :=
 let l:Fin n->ℂ:=fun i=>v i
 let u1:Fin n->ℂ:=(fun i=>(p.1 i:ℂ))+((ab.1.1.1:ℂ)/2)•l
 let u2:Fin n->ℂ:=(fun i=>(p.2 i:ℂ))+((ab.1.2.1:ℂ)/2)•l
 aq (B*O*(aL H u1*o.1+2*ax H u1 u2*o.2.1+aL H u2*o.2.2 +ab.2.1.1
  *ax H u1 l+ab.2.2.1*ax H u2 l))
private noncomputable def bu {n : ℕ} (H : cJ n) (v : Fin n -> ℤ) (ab : bR) (l : ao) : ℂ:=∑' p,
 cC H v ab l p
private lemma f6 {n : ℕ} {H : cJ n} (N : aR H) (v : Fin n -> ℤ) (ab : bR) : (∃ (ζ : ℂ) (a1 a2
 b1 b2:Fin n -> Fin 2),‖ζ‖=1∧∀ l,bu H v ab l = ζ * dd H a1 a2 b1 b2 l)∧(∀ {l},af
 l->Summable (cC H v ab l)) := by
 rcases fb N.1 with⟨_,zB,_,_,_,D⟩
 let E (z:ℤ):Fin 2:=⟨(z%2).toNat,(Int.toNat_lt (Int.emod_nonneg z (by omega))).mpr
  (Int.emod_lt_of_pos z (by omega))⟩
 have o:∀ z:ℤ,(z:ℂ)=2*((z/2:ℤ):ℂ)+(E z).1:=fun z=>by
  exact_mod_cast show z=2*(z/2)+(z%2).toNat by
   rw[toNat_of_nonneg (Int.emod_nonneg z (by omega))];exact(Int.mul_ediv_add_emod z 2).symm
 let a1 i:=E (ab.1.1.1*v i);let a2 i:=E (ab.1.2.1*v i)
 let b1 i:=E (ab.2.1.1*v i);let b2 i:=E (ab.2.2.1*v i)
 let P i:ℤ:=(ab.1.1.1*v i)/2;let Q i:ℤ:=(ab.1.2.1*v i)/2
 let r1 i:ℤ:=(ab.2.1.1*v i)/2;let r2 i:ℤ:=(ab.2.2.1*v i)/2
 let J:ℤ:=dotProduct (fun i=>((a1 i).1:ℤ)) (H.mulVec r1) +dotProduct (fun i=>((a2 i).1:ℤ)) (H.mulVec
  r2)
 let ζ:=aq (B*O*J)
 have G:‖ζ‖=1:=by simp[ζ,norm_exp,mul_re,mul_im]
 let sh:(Fin n→ℤ)×(Fin n→ℤ) ≃ (Fin n→ℤ)×(Fin n→ℤ) :=⟨fun p=>(p.1-P,p.2-Q),fun p=>(p.1+P,p.2+Q),
  fun⟨_,_⟩=>by simp,fun⟨_,_⟩=>by simp⟩
 have A:∀ l p,cC H v ab l (sh p)=ζ*bH H a1 a2 b1 b2 l p:=fun l p=>by
  have hu:∀(m q:Fin n->ℤ) (c:Fin 2) (a:Fin n->Fin 2),(∀ i,((c.1:ℤ)*v i:ℂ)=2*(q i:ℂ)+(a i).1) ->(fun
    i=>((m i-q i:ℤ):ℂ))+((c.1:ℂ)/2)•(fun i=>(v i:ℂ)) =
    fun i=>(m i:ℂ)+bk a i:=fun m q c a h=>funext fun i=>by
   have hi:=h i;push_cast at hi;simp only[Pi.add_apply,Pi.smul_apply,ct,bk,Int.cast_sub]
   linear_combination (1/2:ℂ)*hi
  have hb:∀(c:Fin 2) (m r:Fin n->ℤ) (a b:Fin n->Fin 2),(∀ i,((c.1:ℤ)*v i:ℂ)=2*(r i:ℂ)+(b i).1)
    ->(c.1:ℂ)*ax H (fun i=>(m i:ℂ)+bk a i) (fun i=>(v i:ℂ)) =
    2*ax H (fun i=>(m i:ℂ)+bk a i) (bk b) +((dotProduct (fun i=>((a i).1:ℤ)) (H.mulVec
     r):ℤ):ℂ) +
     2*((dotProduct m (H.mulVec r):ℤ):ℂ):=fun c m r a b h=>by
   have hv:(c.1:ℂ)•(fun i=>(v i:ℂ)) =(2:ℂ)•(fun i=>(r i:ℂ))+(2:ℂ)•bk b:=funext fun i=>by
    have hi:=h i;push_cast at hi;simp only[Pi.add_apply,Pi.smul_apply,ct,bk];linear_combination hi
   have h1:=zB (fun i=>(m i:ℂ)+bk a i) (fun i=>(v i:ℂ)) 0 c.1 0
   simp only[zero_smul,add_zero,zero_mul] at h1
   rw[<-h1,hv,zB,show(fun i=>(m i:ℂ)+bk a i) =(1:ℂ)•(fun i=>(m i:ℂ))+(1/2:ℂ)•(fun i=>((a i).1:ℂ))
    from
    funext fun i=>by simp[bk,div_eq_inv_mul],(fb N.1).2.2.1,D,
    show ax H (fun i=>((a i).1:ℂ)) (fun i=>(r i:ℂ)) =((dotProduct (fun i=>((a i).1:ℤ)) (H.mulVec
     r):ℤ):ℂ) from
     by simpa using D (fun i=>((a i).1:ℤ)) r];ring1
  have u1:=hu p.1 P ab.1.1 a1 fun i=>by simpa[P,a1] using o ((ab.1.1.1:ℤ)*v i)
  have u2:=hu p.2 Q ab.1.2 a2 fun i=>by simpa[Q,a2] using o ((ab.1.2.1:ℤ)*v i)
  have L:=hb ab.2.1 p.1 r1 a1 b1 fun i=>by simpa[r1,b1] using o ((ab.2.1.1:ℤ)*v i)
  have M:=hb ab.2.2 p.2 r2 a2 b2 fun i=>by simpa[r2,b2] using o ((ab.2.2.1:ℤ)*v i)
  simp only[cC,sh,coe_fn_mk,Pi.sub_apply,ζ,bH,aq];rw[u1,u2,L,M,<-exp_add]
  set K:ℤ:=dotProduct p.1 (H.mulVec r1)+dotProduct p.2 (H.mulVec r2)
  rw[<-mul_one (Complex.exp (B*O*J+_)),<-bW K,<-exp_add];congr 1;simp only[J,K,cast_add];ring1
 exact⟨⟨ζ,a1,a2,b1,b2,G,fun l=>by
   rw[bu,<-sh.tsum_eq,dd,<-bZ];exact aC (A l)⟩,
  fun F=>sh.summable_iff.mp<|((dU N a1 a2 b1 b2 F).mul_left ζ).congr fun p=>(A _
   p).symm⟩
private lemma ek {k : ℕ} {H : cJ (8 * k)} (q : aR H) (v : Fin (8 * k) -> ℤ) (hv : ∀ x, Even
 (dotProduct x (H.mulVec x) - dotProduct x (H.mulVec v))) (ab : bR) {l : ao} (J : af l) :
  let qv : ℤ:=dotProduct v (H.mulVec v)
  bu H v ab (l.1+1,l.2.1,l.2.2)=aq (B*O*((ab.1.1.1:ℂ)^2*qv/4))*bu H v
   (cK ab) l ∧
  bu H v ab (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1)=aq (-B*O*(ab.1.1.1
   *ab.2.1.1*qv/2))*l.1^(4*k) *bu H v (cB ab) l ∧
  (8∣qv->bu H v ab (l.1+1,l.2.1,l.2.2)=bu H v (cK ab) l ∧bu H v ab (l.1,l.2.1+1,
   l.2.2)=bu H v (dj ab) l ∧
   bu H v ab (l.2.2,l.2.1,l.1)=bu H v (dk ab) l ∧
   bu H v ab (l.1,-l.2.1,l.2.2)=bu H v ab l ∧
   bu H v ab (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1)=l.1^(4*k)*bu H v (cB ab) l)
    := by
 intro qv;rcases fb q.1 with⟨a4,am,a2,a5,a3,a1⟩;let o:Fin (8*k)->ℂ:=fun i=>v i
 have L:aL H o=qv:=a1 v v
 have A:∀ x y (r:ℂ),ax H x (r•y)=r*ax H x y:=fun x y r=>by simpa using am x y 0 r 0
 have zB:∀ x y (r:ℂ),ax H (r•x) y=r*ax H x y:=fun x y r=>by simpa using a2 x 0 y r 0
 have G:∀(m:Fin (8*k)->ℤ) (c:Fin 2),ax H ((fun i=>(m i:ℂ))+((c.1:ℂ)/2)•o) o =((dotProduct m
   (H.mulVec v):ℤ):ℂ)+c.1*qv/2:=fun m c=>by
  have h:=a2 (fun i=>(m i:ℂ)) o o 1 ((c.1:ℂ)/2)
  rw[one_smul,one_mul,a1 m v,show ax H o o=qv from L] at h;rw[h];ring1
 have V:∀ z:ℤ,aq (B*O*(2*(z:ℂ)))=1:=fun z=>by simpa[aW,df] using bW z
 have a6:bu H v ab (l.1+1,l.2.1,l.2.2)=aq (B*O*((ab.1.1.1:ℂ)^2*qv/4))*bu H v (cK ab)
   l:=by
  dsimp only[bu];rw[<-bZ];refine aC fun p=>?_;simp only[cC,cK,<-exp_add]
  have bd:aL H ((fun i=>(p.1 i:ℂ))+((ab.1.1.1:ℂ)/2)•o) =((dotProduct p.1 (H.mulVec p.1):ℤ):ℂ)
    +ab.1.1.1*((dotProduct p.1 (H.mulVec v):ℤ):ℂ)
    + (ab.1.1.1:ℂ)^2*qv/4:=by
   rw[a5,A,a3,show aL H (fun i=>(p.1 i:ℂ))=_ from a1 p.1 p.1,a1 p.1 v,L];ring1
  rcases hv p.1 with⟨m,hm⟩
  have hd:∃ E:ℤ,((dotProduct p.1 (H.mulVec p.1):ℤ):ℂ) +ab.1.1.1*((dotProduct p.1 (H.mulVec v):ℤ):ℂ)
    +
    ((ab.2.1.1:ℂ)-(((ab.2.1.1+(1-ab.1.1.1))%2:ℕ):ℂ)) *(((dotProduct p.1 (H.mulVec
     v):ℤ):ℂ)+ab.1.1.1*qv/2)=2*(E:ℂ):=by
   rcases ab with⟨⟨⟨a0,b2⟩,_⟩,⟨⟨b0,hb0⟩,_⟩⟩;interval_cases a0<;>interval_cases b0
   · exact⟨m,by norm_num;exact_mod_cast show _-_=2*m by omega⟩
   all_goals exact⟨m+dotProduct p.1 (H.mulVec v),
    by norm_num;exact_mod_cast show _+_=2*(m+_) by omega⟩
  rcases hd with⟨E,hE⟩;dsimp only[aq];conv_rhs=>rw[<-mul_one (Complex.exp _),<-V E,<-exp_add]
  congr 1;rw[mul_add _ l.1 1,mul_one,bd,G p.1 ab.1.1];linear_combination B*O*hE
 have a7:bu H v ab (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1)=aq
   (-B*O*(ab.1.1.1*ab.2.1.1*qv/2))*l.1^(4*k) *
    bu H v (cB ab) l:=by
  have zY:l.1≠0:=fun h=>J.1.ne' (by rw[h,zero_im])
  have N:0<(-O*(-1/l.1)).re:=by simpa using (kK J).1
  have zO:((H⁻¹).map (Int.cast:ℤ->ℂ))*H.map (Int.cast:ℤ->ℂ)=1:=by
   have h:=Y (castRingHom ℂ).mapMatrix (Matrix.nonsing_inv_mul H (by simp[q.2.2]))
   rw[map_mul,map_one] at h;exact h
  have b1:(((-O*(-1/l.1))^(1/2:ℂ))^(8*k))⁻¹=l.1^(4*k):=by
   have h8:((-O*(-1/l.1))^(1/2:ℂ))^8=(l.1^4)⁻¹ := by
    rw[show(8:ℕ)=2*4 from rfl,pow_mul,<-cpow_nat_mul,show(2:ℕ)*(1/2:ℂ)=1 by norm_num1,
     Complex.cpow_one,    show -O*(-1/l.1)=O*l.1⁻¹ by ring1,mul_pow,inv_pow,O,
     Complex.I_pow_four,one_mul]
   rw[pow_mul,h8,inv_pow,inv_inv,<-pow_mul]
  have sp:∀ c {W},af W → bu H v c W=∑' m2,∑' m1,cC H v c W (m1,m2):=fun c {W} hW=>((prodComm _
   _).tsum_eq _).symm.trans ((prodComm _ _).summable_iff.mpr ((f6 q v c).2 hW)).tsum_prod
  rw[sp ab (kK J),sp _ J,<-bZ];refine aC fun m2=>?_
  let u2:=(fun i=>(m2 i:ℂ))+((ab.1.2.1:ℂ)/2)•o;let D:=((ab.1.1.1:ℂ)/2)•o;let zU:=((ab.2.1.1:ℂ)/2)•o
  let y:Fin (8*k)->ℂ:=(l.2.1/l.1)•u2+(1:ℂ)•(zU+(-(1/l.1))•D)
  have a8:=fp q N ((H.map (Int.cast:ℤ->ℂ)).mulVec y)
  rw[b1,Matrix.mulVec_mulVec,zO,Matrix.one_mulVec] at a8
  let C0:=aq (B*O*(aL H D*(-1/l.1)+2*ax H D u2*(l.2.1/l.1) +aL H
   u2*(l.2.2-l.2.1^2/l.1)+ab.2.1.1*ax H D o +
   ab.2.2.1*ax H u2 o))
  have P:(∑' m1,cC H v ab (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1) (m1,m2))=C0*∑' m1:Fin (8*k)->ℤ,aq
    (-B*(-O*(-1/l.1))*aL H (fun i=>(m1 i:ℂ)) +2*B*O*dotProduct (fun i=>(m1 i:ℂ)) ((H.map
    (Int.cast:ℤ->ℂ)).mulVec y)):=by
   rw[<-bZ];refine aC fun m1=>?_
   let x1:Fin (8*k)->ℂ:=fun i=>m1 i
   have R:∀ z,ax H (x1+D) z=ax H x1 z+ax H D z:=fun z=>by simpa[one_smul] using a2 x1 D z 1 1
   have Z:ax H x1 y=(l.2.1/l.1)*ax H x1 u2 +((ab.2.1.1:ℂ)/2*ax H x1 o-1/l.1*ax H x1
     D):=by
    dsimp only[y,zU];rw[am,one_mul,am];ring1
   dsimp only[cC,C0,aq];rw[<-exp_add,show dotProduct x1 ((H.map (Int.cast:ℤ→ℂ)).mulVec y)=ax H
    x1 y from rfl,
    a5 x1 D,R u2,R o,Z]
   congr 1;ring1
  set E0:=aq (-B*O*(ab.1.1.1*ab.2.1.1*qv/2));set P0:=l.1^(4*k)
  rw[P,a8,<-(Equiv.neg (Fin (8*k)→ℤ)).tsum_eq,df C0,show E0*P0*∑' m1,cC H v (cB ab) l (m1,m2) =
    P0*(E0*∑' m1,cC H v (cB ab) l (m1,m2)) by ring1]
  refine Y (P0 * ·) ?_;rw[<-bZ,<-bZ];refine aC fun m1=>?_
  dsimp only[C0,E0,cC,cB,aq];simp only[Equiv.neg_apply,Pi.neg_apply,cast_neg,<-exp_add]
  conv_rhs=>rw[<-mul_one (Complex.exp _),<-bW (-(ab.1.1.1:ℤ)*dotProduct m1 (H.mulVec v)),<-exp_add]
  simp only[cast_mul,cast_neg,cast_natCast];congr 1;let F:Fin (8*k)->ℂ:=(fun i=>(m1 i:ℂ))+zU
  have h4:aL H (fun i=>-(m1 i:ℂ)-y i) =
    aL H (F+((l.2.1/l.1)•u2+(-(1/l.1))•D)):=by
   rw[show(fun i=>-(m1 i:ℂ)-y i) =(-1:ℂ)•(F+((l.2.1/l.1)•u2+(-(1/l.1))•D)) from
     funext fun i=>by simp[y,F];ring1,a3];norm_num
  rw[show -(↑B/(-O*(-1/l.1)))=B*O*l.1 by
    rw[div_eq_mul_inv (B:ℂ),mul_inv,inv_neg,show O⁻¹ = -O from Complex.inv_I,
      inv_div,div_neg,div_one];ring1,h4]
  conv_lhs=>simp only[a5,am,a3,zB,A,a4 u2 D]
  rw[show ax H F D=(ab.1.1.1:ℂ)/2*ax H F o from A _ _ _,show ax H D o=(ab.1.1.1:ℂ)/2*qv
   from (zB _ _ _).trans (Y _ L)]
  dsimp only[F,zU];rw[G m1 ab.2.1];field_simp[zY];ring1
 refine⟨a6,a7,fun⟨q8,hq8⟩=>⟨?_,?_,?_,?_,?_⟩⟩
 · rw[a6,hq8,show(B:ℂ)*O*((ab.1.1.1:ℂ)^2*((8*q8:ℤ):ℂ)/4) =2*B*O*(((ab.1.1.1^2:ℕ)*q8:ℤ):ℂ)
    by push_cast;ring1,
    show aq _=_ from bW _,one_mul]
 · dsimp only[bu];refine aC fun p=>?_
   have Q:2*ax H ((fun i=>(p.1 i:ℂ))+((ab.1.1.1:ℂ)/2)•o) ((fun i=>(p.2 i:ℂ))+((ab.1.2.1:ℂ)/2)•o)
     =
     2*((dotProduct p.1 (H.mulVec p.2):ℤ):ℂ) +
     ab.1.2.1*((dotProduct p.1 (H.mulVec v):ℤ):ℂ) +
     ab.1.1.1*((dotProduct p.2 (H.mulVec v):ℤ):ℂ)+ab.1.1.1*ab.1.2.1*(4*q8):=by
    have e1:∀ x y:Fin (8*k)->ℂ,x+y=(1:ℂ)•x+(1:ℂ)•y:=by simp
    rw[e1,a2,e1 (fun i=>(p.2 i:ℂ)),am,am];simp only[one_mul]
    have a9:dotProduct v (H.mulVec v)=8*q8:=hq8
    have h5:dotProduct v (H.mulVec p.2)=dotProduct p.2 (H.mulVec v):=by
     rw[dotProduct_mulVec,dotProduct_comm,<-mulVec_transpose,q.1.eq]
    simp only[A,zB];dsimp only[o];simp only[a1,a9,h5];push_cast;ring1
   have T:∀ b a:ℕ,(b:ℂ)+a-(((b+a)%2:ℕ):ℂ)=2*(((b+a)/2:ℕ):ℂ):=fun b a=>sub_eq_of_eq_add
    (by exact_mod_cast(Nat.div_add_mod (b+a) 2).symm)
   set d1:=(ab.2.1.1+ab.1.2.1)/2;set d2:=(ab.2.2.1+ab.1.1.1)/2
   set K:ℤ:=dotProduct p.1 (H.mulVec p.2) +(d1:ℤ)*(dotProduct p.1 (H.mulVec v)+4*ab.1.1.1*q8)
    +(d2:ℤ)*(dotProduct p.2 (H.mulVec v)+4*ab.1.2.1*q8) -
    2*ab.1.1.1*ab.1.2.1*q8
   simp only[cC,dj];dsimp only[aq]
   conv_rhs=>rw[<-mul_one (Complex.exp _),<-bW K,<-exp_add]
   congr 1;rw[mul_add _ l.2.1 1,mul_one,Q,G p.1 ab.1.1,G p.2 ab.1.2,hq8];simp only[K];push_cast
   linear_combination (B*O) *((((dotProduct p.1 (H.mulVec v):ℤ):ℂ)+4*ab.1.1.1*q8)*T ab.2.1.1
    ab.1.2.1 +(((dotProduct p.2 (H.mulVec v):ℤ):ℂ)+4*ab.1.2.1*q8)*T ab.2.2.1 ab.1.1.1)
 · dsimp only[bu];rw[<-(prodComm _ _).tsum_eq];refine aC fun p=>?_
   simp only[cC,dk,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,a4];congr 1;ring1
 · let e2:(Fin (8*k)→ℤ)×(Fin (8*k)→ℤ) ≃ _ :=⟨fun p=>(p.1,fun i=>-p.2 i-ab.1.2.1*v i),fun p=>(p.1,
    fun i=>-p.2 i-ab.1.2.1*v i),fun⟨_,_⟩=>bg rfl (funext fun _=>by dsimp;omega),fun⟨_,_⟩=>bg rfl
    (funext fun _=>by dsimp;omega)⟩
   dsimp only[bu];rw[<-e2.tsum_eq];refine aC fun p=>?_
   set u2:=(fun i=>(p.2 i:ℂ))+((ab.1.2.1:ℂ)/2)•o
   have hn:(fun i=>((-p.2 i-ab.1.2.1*v i:ℤ):ℂ))+((ab.1.2.1:ℂ)/2)•o =
     (-1:ℂ)•u2:=funext fun i=>by simp[u2];ring1
   set K:ℤ:=-(ab.2.2.1:ℤ)*(dotProduct p.2 (H.mulVec v)+4*ab.1.2.1*q8)
   simp only[cC,e2,coe_fn_mk];rw[hn,a3,A,zB];dsimp only[aq]
   conv_rhs=>rw[<-mul_one (Complex.exp _),<-bW K,<-exp_add]
   congr 1;have M:=G p.2 ab.1.2;rw[hq8] at M;simp only[K];push_cast at M ⊢
   linear_combination (-2*B*O*ab.2.2.1)*M
 · rw[a7,hq8,show -(B:ℂ)*O*(ab.1.1.1*ab.2.1.1*((8*q8:ℤ):ℂ)/2)
    =2*B*O*((-2*ab.1.1.1*ab.2.1.1*q8:ℤ):ℂ) by push_cast;ring1,
    show aq _=_ from bW _,one_mul]
private lemma iM {k : ℕ} {H : cJ (8 * k)} (c : aR H) : ∃ v:Fin (8*k)->ℤ,(∀ x,Even
 (dotProduct x (H.mulVec x)-dotProduct x (H.mulVec v)))∧8∣dotProduct v (H.mulVec v) := by
 let v:=(H⁻¹).mulVec fun i=>H i i;have D:H.mulVec v=fun i=>H i i:=by
  simp[v,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv H (by simp[c.2.2])]
 have r:∀ x,Even (dotProduct x (H.mulVec x)-dotProduct x (H.mulVec v)):=fun x=>by
  rw[D];simp only[dotProduct,Matrix.mulVec,mul_sum]
  have h1:∀ i,(∑ j,x i*(H i j*x j))=x i*(H i i*x i) +(∑ j∈univ.filter (i < ·),x i*H i j*x j)+∑
    j∈univ.filter (· < i),x i*H i j*x j:=fun i=>by
   rw[<-add_sum_erase _ _ (mem_univ i),add_assoc,<-sum_union (disjoint_left.mpr fun _ a b=>lt_asymm
    (ck a).2 (ck b).2)]
   exact Y (_ + ·) (ag (by
     ext;simp only[mem_erase,mem_union,mem_filter,mem_univ,true_and,and_true];exact
       ne_iff_lt_or_gt.trans or_comm)
    fun _ _=>by ring1)
  have P:(∑ i,∑ j,x i*(H i j*x j))-∑ i,x i*H i i =(∑ i,H i i*(x i*(x i-1)))+2*∑ i,∑ j∈univ.filter
    (i < ·),x i*H i j*x j:=by
   simp_rw[h1,sum_add_distrib,show(∑ i,∑ j∈univ.filter (· < i),x i*H i j*x j) =∑ i,∑ j∈univ.filter
     (i < ·),x i*H i j*x j by
    simp_rw[sum_filter];rw[sum_comm]
    exact ag rfl fun i _=>ag rfl fun j _=>by
     rw[c.1.apply j i];split_ifs<;>ring1]
   rw[add_assoc,<-two_mul,add_sub_right_comm,<-sum_sub_distrib]
   exact Y (· + _) (ag rfl fun _ _=>by ring1)
  rw[P];exact(even_sum _ fun i _ =>(Int.even_mul_pred_self (x i)).mul_left _).add (even_two_mul _)
 refine⟨v,r,?_⟩;have J:=fU;have l:=fV fU
 have o:af (O-1,0,O):=by
  simpa only[Complex.ofReal_neg,ofReal_one,sub_eq_add_neg,add_comm O,ofReal_zero,
   zero_add] using eE (-1) 0 0
 have M:=(ek c v r ((1,0),(0,0)) (by simpa using kK l)).1
 have j1:=(ek c v r ((1,0),(0,0)) l).2.1;have F:=(ek c v r ((0,0),(1,0)) J).1
 have j2:=(ek c v r ((1,0),(0,0)) o).2.1;have G:=(ek c v r ((0,0),(0,0)) o).1
 simp only[cK,cB,val_zero,val_one] at M j1 F j2 G;norm_num at M j1 F j2 G
 rw[show O+1=(O,(0:ℂ),O).1+1 from rfl] at j1;rw[j1,F] at M;rw[<-G] at j2
 have q:O+1≠0∧O-1≠0 :=
  ⟨fun h=>by simpa using Y Complex.im h,fun h=>by simpa using Y Complex.im h⟩
 rw[show -1/(O+1)+1 = -1/(O-1) by
   rw[div_add_one q.1,eq_div_iff q.2,div_mul_eq_mul_div,div_eq_iff q.1]
   dsimp only[O];linear_combination I_sq,j2,
  show(O-1)^(4*k)=(O+1)^(4*k) by
   rw[pow_mul,pow_mul];exact Y (· ^ k) (by dsimp only[O];linear_combination -8*Complex.I*I_sq)]
    at M
 have E:bu H v ((0,0),(0,0)) (O,0,O)≠0:=fun h0=>by
  have A:=(reCLM.hasSum (dU c 0 0 0 0 J).hasSum).congr_fun fun p=>show aa
   (-B*(dotProduct p.1 (H.mulVec p.1)+dotProduct p.2 (H.mulVec p.2))) =(bH H 0 0 0 0 (O,0,
   O) p).re by
   simp only[dotProduct,Matrix.mulVec,Int.cast_sum,cast_mul,neg_mul,bH,aL,bk,Pi.zero_apply,isValue,
    Fin.coe_ofNat_eq_mod,Nat.zero_mod,cz,zero_div,add_zero,Matrix.map_apply,ax,mul_zero,
    sum_const_zero,exp_re,mul_re,ofReal_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,mul_one,
    sub_self,Complex.add_re,Complex.re_sum,Complex.intCast_re,Complex.intCast_im,sub_zero,
    Complex.im_sum,mul_im,zero_mul,add_im,zero_sub,Real.cos_zero]
  have Q:(∑' p,bH H 0 0 0 0 (O,0,O) p) =
    bu H v ((0,0),(0,0)) (O,0,O):=aC fun p=>by
   have hz:bk (0:Fin (8*k)->Fin 2)=0:=fu _;simp[bH,cC,hz,ax]
  have N:=(A.summable.le_tsum ((0,0):(Fin (8*k)->ℤ) × _) fun _ _=>aI _).trans_eq A.tsum_eq
  rw[Q,h0,map_zero] at N;exact(exp_pos _).not_ge N
 rcases Complex.exp_eq_one_iff.mp (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ q.1) E)
  (by simpa[aW] using M.symm)) with⟨m,hm⟩
 refine⟨m,Int.cast_injective (α:=ℂ) ?_⟩
 have h1:=mul_left_cancel₀ (mul_ne_zero (cD pi_ne_zero) I_ne_zero)
  (show(B:ℂ)*O*(dotProduct v (H.mulVec v)/4)=B*O*(2*m) by linear_combination hm)
 push_cast;linear_combination 4*h1
private lemma f7 {a b : ℕ} {D P : U} (c : D.IsHomogeneous a) (o : (D * P).IsHomogeneous (a +
 b)) (q : D ≠ 0) : P.IsHomogeneous b := by
 suffices D*homogeneousComponent b P=D*P from mul_left_cancel₀ q
  this▸homogeneousComponent_isHomogeneous b P
 have l:homogeneousComponent (a+b) (D*P)=D*P:=by rw[homogeneousComponent_of_mem o,ai rfl]
 conv_rhs=>rw[<-l,<-sum_homogeneousComponent P,mul_sum,map_sum]
 rw[sum_eq_single b (fun i _ v=>by
   rw[homogeneousComponent_of_mem (c.mul (homogeneousComponent_isHomogeneous i P)),ad
    (by omega)])
   fun r=>by
    rw[homogeneousComponent_eq_zero b P
    (lt_of_not_ge fun h=>r (mem_range.mpr (Nat.lt_succ_of_le h))),
    mul_zero,map_zero],
  homogeneousComponent_of_mem (c.mul (homogeneousComponent_isHomogeneous b P)),ai rfl]
private lemma gD {d : ℕ} {D : U} (c : D.IsHomogeneous d) (q : D ≠ 0) {F : ao -> ℂ} (r :
 cY F) (v : ∀ l, af l -> ak D l * F l = 0) : ∀ l,af l->F l=0 := by
 have ⟨o,A,hne⟩:∃ o,af o∧ak D o≠0:=by by_contra h;exact q (dy c fun l zB=>ds fun H=>h ⟨l,zB,H⟩)
 exact fO (eh D) r A hne v
private lemma iN {K : Type*} [Field K] (a b : K) (hb : b ≠ 0) (c : ℕ -> K)
  (h : a ^ 10 + ∑ s ∈ Icc 1 10, c s * a ^ (10 - s) * b ^ s = 0) :
  (a / b) ^ 10 + ∑ s ∈ Icc 1 10, c s * (a / b) ^ (10 - s) = 0 :=
 mul_left_cancel₀ (pow_ne_zero 10 hb) <| by
  rw[mul_zero,mul_add,div_pow,mul_div_cancel₀ _ (pow_ne_zero 10 hb),mul_sum,←h]
  congr 1;refine ag rfl fun s hs=>?_
  have hs2:=(mem_Icc.mp hs).2
  rw[show b^10=b^s*b^(10-s) by rw[←pow_add];congr 1;omega,div_pow]
  have hdv:=mul_div_cancel₀ (a^(10-s)) (pow_ne_zero (10-s) hb)
  linear_combination c s*b^s*hdv
private lemma iP {w : ℕ} {D N0 : U} {f : Fin 10 -> ao -> ℂ} {Sf : ℕ -> U} (q :
 D.IsHomogeneous 360) (r : D ≠ 0) (c : N0.IsHomogeneous (w + 360)) (F : ∀ l, af l -> ak D l *
 f 0 l = ak N0 l) (Q : ∀ s, 1 ≤ s -> s ≤ 10 -> (Sf s).IsHomogeneous (w * s)) (v : ∀ s, 1 ≤ s -> s ≤
 10 -> ∀ l, af l -> (∑ A ∈ (univ : Finset (Fin 10)).powersetCard s, ∏ j ∈ A, f j l) = ak (Sf s) l)
 : ∃ P:U,N0=D*P∧P.IsHomogeneous w := by
 let Mp:=N0^10+∑ s∈Icc 1 10,C ((-1:ℂ)^s)*Sf s*N0^(10-s)*D^s
 have L:Mp.IsHomogeneous (10*(w+360)) :=((show(w+360)*10=10*(w+360) by ring1)▸c.pow 10).add
  <|dn _ _ fun s hs=>by
    have h:=mem_Icc.mp hs
    exact(show w*s+(w+360)*(10-s)+360*s=10*(w+360) by
     zify [h.2];ring1)▸((bU (Q s h.1 h.2)).mul (c.pow (10-s))).mul (q.pow s)
 have M:Mp=0:=dy L fun l G=>by
  have ab:(∏ j:Fin 10,(f 0 l + -f j l))=0:=prod_eq_zero (mem_univ 0) (add_neg_cancel _)
  rw[prod_add,<-sum_fiberwise_of_maps_to (g:=fun A:Finset (Fin 10) =>10-A.card) (t:=range 11) (fun _
    _=>mem_range.mpr (by omega)),
   sum_range_succ',show range 10=(Icc 1 10).image (· - 1) by
    ext m;simp only[mem_range,Finset.mem_image,mem_Icc]
    exact⟨fun h=>⟨m+1,⟨by omega,by omega⟩,rfl⟩,by rintro⟨a,ha,rfl⟩;omega⟩] at ab
  have N:f 0 l^10+∑ s∈Icc 1 10,(-1:ℂ)^s *(∑ A∈univ.powersetCard s,∏ j∈A,f j l)*f 0 l^(10-s)=0:=by
   rw[<-ab,add_comm (∑ k∈_,_)];refine congrArg₂ (· + ·) ?_ ?_
   · rw[show(univ.powerset.filter fun A:Finset (Fin 10)=>10-A.card=0) ={univ} by
       ext A;simp only[mem_filter,mem_powerset,subset_univ,true_and,mem_singleton]
       exact⟨fun h=>eq_univ_of_card A
        (by have:=A.card_le_univ;rw[c9] at this ⊢;omega),
        fun h=>by simp[h]⟩];simp
   · rw[sum_image fun a ha b hb h=>by
      simp only[mem_coe,mem_Icc] at ha hb;omega]
     refine ag rfl fun s hs=>?_;have a0:=mem_Icc.mp hs;rw[show s-1+1=s by omega,mul_sum,sum_mul]
     refine sum_bij (fun A _=>univ \ A) (fun A hA=>by
       have hc:=(mem_powersetCard.mp hA).2
       simp[card_sdiff,hc];omega)
      (fun A _ zB _ h=>by
       ext x;have:=Finset.ext_iff.mp h x;simp only[Finset.mem_sdiff,mem_univ,true_and,not_iff_not]
        at this;exact this)
      (fun zB hB=>⟨univ \ zB,mem_powersetCard.mpr ⟨subset_univ _,by
       have:=(ck hB).2;have:=zB.card_le_univ;rw[c9] at this
       simp[card_sdiff] at *;omega⟩,Finset.sdiff_sdiff_eq_self (subset_univ _)⟩)
      fun A hA=>by
       have hc:=(mem_powersetCard.mp hA).2
       rw[Finset.sdiff_sdiff_eq_self (subset_univ _),prod_const,card_sdiff_of_subset (subset_univ
        _),card_univ,
        c9,prod_neg,hc];ring1
  have hm:=Y (ak D l^10 * ·) N;rw[mul_zero,mul_add,<-mul_pow,F l G,mul_sum] at hm
  dsimp only[Mp];rw[aO,aP,eP];refine Eq.trans (congrArg (_ + ·) (ag rfl fun s hs=>?_)) hm
  rw[ar,ar,ar,aA,aP,aP]
  have h:=mem_Icc.mp hs;have E:ak D l^10=ak D l^s*ak D l^(10-s):=by rw[<-pow_add];congr 1;omega
  have J:=(v s h.1 h.2 l G).symm;dsimp only[ak,c6] at E J ⊢
  rw[E,<-J,show eval (fun i=>ae i l) N0=ak N0 l from rfl,<-F l G,mul_pow];dsimp only[ak,c6];ring1
 let K:=FractionRing U
 let R:Polynomial U:=aX^10+∑ s∈Icc 1 10,aV (C ((-1:ℂ)^s)*Sf
  s)*aX^(10-s)
 have H:R.Monic:=Polynomial.monic_X_pow_add<|(Polynomial.degree_sum_le _ _).trans_lt
  <|(Finset.sup_lt_iff (WithBot.bot_lt_coe 10)).mpr fun s hs =>(Polynomial.degree_C_mul_X_pow_le _
  _).trans_lt (by exact_mod_cast show 10-s<10 by have:=mem_Icc.mp hs;omega)
 have o:algebraMap U K D≠0:=fun h=>r (IsFractionRing.injective U K (h.trans (map_zero
  _).symm))
 have zO:Polynomial.aeval (algebraMap U K N0/algebraMap U K D) R=0:=by
  simp only[R,map_add,map_sum,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
  exact iN _ _ o (fun s=>algebraMap U K (C (-1))^s*algebraMap U K (Sf s)) (by
   simpa only[Mp,map_zero,map_add,map_sum,map_mul,map_pow] using Y (algebraMap U K) M)
 obtain⟨P,hP⟩:=isInteger_of_is_root_of_monic H zO
 have am:N0=D*P:=IsFractionRing.injective U K (by rw[map_mul,hP,mul_div_cancel₀ _ o])
 exact⟨P,am,f7 q (by rw[add_comm,<-am];exact c) r⟩
private lemma gE {k : ℕ} {H : cJ (8 * k)} (q : aR H) : ∃ P:U,P.IsHomogeneous (8*k)∧∀
 l,af l->aw H l=ak P l := by
 rcases iM q with⟨v,hv,h8⟩
 let am:Fin 10->bR:=![((0,0),(0,0)),((0,0),(0,1)),((0,0),(1,0)),((0,0),(1,1)),((0,1),(0,0)),
  ((0,1),(1,0)),((1,0),(0,0)),((1,0),(0,1)),
  ((1,1),(0,0)),((1,1),(1,1))]
 have E:∀ j,am j∈bn:=fun
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8=>mem_filter.mpr ⟨mem_univ _,rfl⟩
  | 9=>mem_filter.mpr ⟨mem_univ _,by simp only[am,er];rfl⟩
 let eg (w:bR):Fin 10:=match w.1.1.1*8+w.1.2.1*4+w.2.1.1*2+w.2.2.1 with
  | 1=>1 | 2=>2 | 3=>3 | 4=>4 | 6=>5 | 8=>6 | 9=>7 | 12=>8 | 15=>9 | _=>0
 have a3:Injective am:=Function.LeftInverse.injective (g:=eg)
  fun | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9=>rfl
 have N:univ.image am=bn:=(image_subset_iff.mpr fun j _=>E j).antisymm fun w h=>
  mem_image.mpr ⟨eg w,mem_univ _,by
   rcases w with⟨⟨a,b⟩,⟨c,d⟩⟩;have he:=(mem_filter.mp h).2
   rcases bD a with rfl|rfl<;>rcases bD b with rfl|rfl<;>
    rcases bD c with rfl|rfl<;>rcases bD d with rfl|rfl<;>
    first | rfl | exact absurd he Bool.false_ne_true⟩
 let F:=bu H v
 have zY:∀ ab,cY (F ab):=fun ab=>by
  rcases (f6 q v ab).1 with⟨ζ,a1,a2,b1,b2,_,he⟩
  exact fun l V o=>by
   simpa only[F,funext he] using
   (fP q a1 a2 b1 b2 l V o).const_mul ζ
 have Z:∀ ab c,0<c->∃ M,0≤M∧∀ l,bO c l->‖F ab l‖≤M:=fun ab c hc=>by
  rcases (f6 q v ab).1 with⟨ζ,a1,a2,b1,b2,u7,he⟩;rcases fN q a1 a2 b1 b2 hc with⟨M,hM,hb⟩
  exact⟨M,hM,fun l h=>by simp[F,he,u7,hb l h]⟩
 rcases iL with⟨J,K,bd⟩
 have G:∀{ι:Type}(s:Finset ι) (g:ι→ao→ℂ) (w:ℕ) (p:Fin 4→ι→ι),(∀ i∈s,cY (g i)) →(∀ i∈s,∀ c,
   0<c->∃ M,0≤M∧∀ l,bO c l->‖g i l‖≤M) ->
   (∀ r i,i∈s->p r i∈s∧p r (p r i)=i) ->
   (∀ i∈s,∀ l,af l->g i (l.1+1,l.2.1,l.2.2)=g (p 0 i) l ∧g i (l.1,l.2.1+1,l.2.2)=g (p 1 i) l∧g i
    (l.2.2,l.2.1,l.1)=g (p 2 i) l ∧
    g i (l.1,-l.2.1,l.2.2)=g i l ∧
    g i (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1)=l.1^(2*w)*g (p 3 i) l) ->
   ∃ R:U,R.IsHomogeneous (4*w)∧∀ l,af l->(∑ i∈s,g i l)=ak R l :=
  fun s g w p b3 u6 hp a4=>by
   have a6:∀ r (f:_->ℂ),(∑ i∈s,f (p r i))=∑ i∈s,f i:=fun r f=>sum_bij (fun i _=>p r i) (fun i
    h=>(hp r i h).1) (fun a ha b hb h=>by rw[<-(hp r a ha).2,h,(hp r b hb).2]) (fun b hb=>⟨p r b,(hp
    r b hb).1,(hp r b hb).2⟩) fun _ _=>rfl
   have hm:bL w fun l=>∑ i∈s,g i l :=⟨fun l V o=>DifferentiableAt.fun_sum fun i hi=>b3 i hi l V o,
    fun c hc=>by
      choose M hM hb using fun i:s=>u6 i.1 i.2 c hc
      exact⟨∑ i:s,M i,sum_nonneg fun i _=>hM i,fun l h=>by
       dsimp only;rw[<-s.sum_attach]
       exact(norm_sum_le _ _).trans (sum_le_sum fun i _=>hb i l h)⟩,
     fun l o=>⟨(ag rfl fun i hi=>(a4 i hi l o).1).trans (a6 0 (g · l)),(ag rfl fun i hi=>(a4 i
      hi l o).2.1).trans (a6 1 (g · l)),
      (ag rfl fun i hi=>(a4 i hi l o).2.2.1).trans (a6 2 (g · l)),
      ag rfl fun i hi=>(a4 i hi l o).2.2.2.1,
      (ag rfl fun i hi=>(a4 i hi l o).2.2.2.2).trans (by dsimp only;rw[<-mul_sum,a6 3 (g · l)])⟩⟩
   rcases iJ w _ hm with⟨Q,hQ,he⟩;exact⟨_,gB hQ,he⟩
 let pE:Fin 4->bR->bR:=![cK,dj,dk,cB]
 have a0:∀ r x,x∈bn->pE r x∈bn∧pE r (pE r x)=x:=fun r x hx=>by
  rcases iK x with⟨i0,i1,i2,i3,hm⟩;rcases hm hx with⟨m0,m1,m2,m3⟩
  exact match r with | 0=>⟨m0,i0⟩ | 1=>⟨m1,i1⟩ | 2=>⟨m2,i2⟩ | 3=>⟨m3,i3⟩
 have a9:∀ m:Fin 10,∃ R:U,R.IsHomogeneous (8*k+8*m.1) ∧∀ l,af l->(∑ j,F (am j) l*ak (bo
   (am j)) l^m.1)=ak R l:=fun m=>by
  rcases G bn (fun ab l=>F ab l*ak (bo ab) l^m.1) (2*k+2*m.1) pE (fun ab _ l V o=>(zY ab l V
   o).mul ((eh _ l V o).pow m.1))
   (fun ab _ c hc=>by
    rcases Z ab c hc with⟨A,hA,bA⟩;rcases gt (bo ab) hc with⟨zB,hB,bB⟩
    exact⟨A*zB^m.1,ah hA (pow_nonneg hB _),fun l h=>by
     rw[norm_mul,norm_pow];exact mul_le_mul (bA l h) (pow_le_pow_left₀ (aU _) (bB l h) _)
      (pow_nonneg (aU _) _) hA⟩) a0
   (fun ab a5 l o=>by
    rcases (ek q v hv ab o).2.2 h8 with⟨f1,f2,f3,f4,f5⟩
    rcases fa (w:=2) (ζ:=1) (J ab a5) (K ab a5).1 (K ab a5).2.1 (K ab a5).2.2.1 ((K ab
     a5).2.2.2.trans (one_smul ℂ _).symm) (by norm_num1) o with
     ⟨u1,u2,u3,u4,u5⟩
    dsimp only[F,pE,aB,aH,Matrix.cons_val]
    exact⟨by rw[f1,u1],by rw[f2,u2],by rw[f3,u3],by
     rw[f4,u4],
     by rw[f5,u5,show 2*2=4 from rfl,mul_pow,<-pow_mul];ring1⟩)
   with⟨R,hR,he⟩
  exact⟨R,by
   convert hR using 1;ring1,fun l o=>by
   rw[<-he l o,<-N,sum_image fun _ _ _ _ h=>a3 h]⟩
 choose R hRh hRe using a9
 let VM:=vandermonde fun j=>bo (am j);let D:=VM.det;have h4:D.IsHomogeneous 360:=by
  rw[show D=VM.det from rfl,det_vandermonde]
  have h1:(∏ i:Fin 10,∏ j∈Ioi i,(bo (am j)-bo (am i))).IsHomogeneous (∑ i:Fin 10,
    8*(9-i.1)):=IsHomogeneous.prod _ _ _ fun i _=>by
   have hc:(Ioi i).card=9-i.1:=by simp
   simpa[hc,mul_comm] using IsHomogeneous.prod (Ioi i) _ (fun _=>8) fun j _=>(J _ (E j)).sub (J _ (E
    i))
  exact(show(∑ i:Fin 10,8*(9-i.1))=360 by
   rw[Fin.sum_univ_eq_sum_range (fun k=>8*(9-k)) 10,<-mul_sum,
    show (∑ k∈range 10,(9-k))=∑ k∈range 10,k from sum_range_reflect (fun k=>k) 10,
    sum_range_id];norm_num1)▸h1
 have a8:D≠0:=fun h0=>by
  have h:=Y (eval ![7,3,2,(1:ℂ)]) h0
  simp only[D,VM,det_vandermonde,map_prod,map_sub,map_zero,prod_eq_zero_iff,mem_Ioi] at h
  rcases h with⟨i,_,j,h9,he⟩;exact bd _ (E j) _ (E i) (fun e=>h9.ne' (a3 e)) (sub_eq_zero.mp he)
 let N0:U:=∑ m:Fin 10,R m*VM.adjugate m 0
 have h5:N0.IsHomogeneous (8*k+360):=dn _ _ fun m _=>by
  have zU:(VM.adjugate m 0).IsHomogeneous (360-8*m.1):=by
   rw[Matrix.adjugate_apply,Matrix.det_apply'];refine dn _ _ fun L _=>?_
   suffices hp:(∏ i,VM.updateRow 0 (Pi.single m 1) (L i) i).IsHomogeneous (360-8*m.1) by
    rcases Int.units_eq_one_or (Equiv.Perm.sign L) with he | he <;>
     simp[he,hp,hp.neg]
   by_cases T:L m=0
   · have hd:(∑ i:Fin 10,if L i=0 then 0 else 8*i.1)=360-8*m.1:=by
      have ht:(∑ i:Fin 10,8*i.1)=360:=by
        rw[Fin.sum_univ_eq_sum_range (8 * ·) 10,<-mul_sum,sum_range_id];norm_num1
      have h1:=add_sum_erase univ (fun i:Fin 10=>if L i=0 then 0 else 8*i.1) (mem_univ m)
      have h2:=add_sum_erase univ (fun i:Fin 10=>8*i.1) (mem_univ m)
      have h3:(∑ i∈univ.erase m,if L i=0 then 0 else 8*i.1) =∑ i∈univ.erase m,8*i.1:=ag rfl fun i
        hi =>
       ad fun h=>(ne_of_mem_erase hi) (L.injective (h.trans T.symm))
      rw[ai T,zero_add,h3] at h1;omega
     exact hd▸IsHomogeneous.prod univ _ (fun i:Fin 10=>if L i=0 then 0 else 8*i.1) fun i _=>by
       split_ifs with h0
       · rw[h0,Matrix.updateRow_self,Pi.single_apply]
         split_ifs<;>[exact isHomogeneous_one _ _;
          exact isHomogeneous_zero _ _ 0]
       · rw[Matrix.updateRow_ne h0];exact(J _ (E _)).pow i.1
   · rw[prod_eq_zero (mem_univ (L.symm 0)) (by
      rw[Equiv.apply_symm_apply,Matrix.updateRow_self,
       Pi.single_eq_of_ne (fun h=>T (by rw[<-h,Equiv.apply_symm_apply]))])]
     exact isHomogeneous_zero _ _ _
  convert (hRh m).mul zU using 1;have:=m.2;omega
 have zO:∀ l,af l->ak D l*F (am 0) l=ak N0 l:=fun l o=>by
  have h:=Y (fun M:Matrix (Fin 10) (Fin 10) U =>∑ j,F (am j) l*ak (M j 0) l)
   (Matrix.mul_adjugate VM)
  simp only[Matrix.smul_apply,Matrix.one_apply,ct,Matrix.mul_apply,ak,eP,ar] at h
  have hr:(∑ j:Fin 10,F (am j) l*(eval (c6 l) VM.det *eval (c6 l) (if j=0 then (1:U) else
    0))) =
    ak D l*F (am 0) l:=by
   rw[sum_eq_single 0 (fun j _ hj=>by rw[ad hj,map_zero,mul_zero,mul_zero]) (by simp),ai
    rfl,map_one,mul_one,mul_comm]
  rw[hr] at h;rw[<-h];dsimp only[N0,ak];rw[eP]
  simp_rw[ar,show ∀ m,eval (c6 l) (R m)=ak (R m) l from fun _=>rfl,<-hRe _ l o,sum_mul,
   mul_sum];rw[sum_comm]
  exact ag rfl fun _ _=>ag rfl fun _ _=>by simp only[VM,Matrix.vandermonde_apply,aP,ak];ring1
 have a7:∀ s,1≤ s->s≤10->∃ S:U,S.IsHomogeneous (8*k*s)∧∀ l,af l ->(∑ A∈(univ:Finset (Fin
   10)).powersetCard s,∏ j∈A,F (am j) l)=ak S l :=
  fun s _ _=>by
   have h6:∀ r A,A∈bn.powersetCard s->A.image (pE r)∈bn.powersetCard s∧(A.image (pE
     r)).image (pE r)=A :=
    fun r A hA=>by
     rcases mem_powersetCard.mp hA with⟨hsub,hcd⟩
     refine⟨mem_powersetCard.mpr ⟨image_subset_iff.mpr fun a ha =>(a0 r a (hsub ha)).1,
      (card_image_of_injOn fun a ha b hb h=>by
       rw[<-(a0 r a (hsub ha)).2,h,(a0 r b (hsub hb)).2]).trans hcd⟩,?_⟩
     ext x;simp only[Finset.mem_image]
     exact⟨by
      rintro⟨_,⟨a,ha,rfl⟩,rfl⟩;rwa[(a0 r a (hsub ha)).2],
      fun hx=>⟨pE r x,⟨x,hx,rfl⟩,(a0 r x (hsub hx)).2⟩⟩
   rcases G (bn.powersetCard s) (fun A l=>∏ x∈A,F x l) (2*k*s) (fun r A=>A.image (pE r)) (fun
    _ _ l V o=>DifferentiableAt.fun_finsetProd fun x _=>zY x l V o)
    (fun A _ c hc=>by
     choose M hM hb using fun x=>Z x c hc
     exact⟨∏ x∈A,M x,prod_nonneg fun x _=>hM x,fun l h =>(norm_prod _ _).trans_le (A.induction_on
      (by simp) fun a _ ha ih=>by
       simp only[prod_insert ha]
       exact mul_le_mul (hb a l h) ih (prod_nonneg fun _ _=>aU _) (hM a))⟩)
    h6 (fun A hA l o=>by
     rcases mem_powersetCard.mp hA with⟨hsub,hcd⟩
     have hi:∀ r,(∏ x∈A.image (pE r),F x l)=∏ x∈A,F (pE r x) l:=fun r=>prod_image (f:=(F · l)) fun
      a ha b hb h=>by rw[<-(a0 r a (hsub ha)).2,h,(a0 r b (hsub hb)).2]
     have tr:=fun x=>(ek q v hv x o).2.2 h8
     exact⟨(prod_congr rfl fun x _=>(tr x).1).trans (hi 0).symm,(prod_congr rfl fun x _=>(tr
      x).2.1).trans (hi 1).symm,
      (prod_congr rfl fun x _=>(tr x).2.2.1).trans (hi 2).symm,
      prod_congr rfl fun x _=>(tr x).2.2.2.1,
      (prod_congr rfl fun x _=>(tr x).2.2.2.2).trans<|by
       rw[prod_mul_distrib,prod_const,hcd,<-pow_mul,show 4*k*s=2*(2*k*s) by ring1];congr 1;exact(hi
        3).symm⟩)
    with⟨S,hS,he⟩
   have hm:bn=univ.map ⟨am,a3⟩:=by rw[<-N,map_eq_image];rfl
   refine⟨S,(show 4*(2*k*s)=8*k*s by ring1)▸hS,fun l o=>?_⟩
   rw[<-he l o,hm,powersetCard_map,sum_map];exact ag rfl fun A _=>by simp
 let Sf (s:ℕ):=if h:1≤ s∧s≤10 then (a7 s h.1 h.2).choose else 0
 obtain⟨P,u0,b0⟩:=iP (f:=fun j=>F (am j)) (Sf:=Sf) h4 a8 h5 zO
  (fun s h1 h2=>by simp only[Sf,dif_pos (And.intro h1 h2)];exact(a7 s h1 h2).choose_spec.1)
  (fun s h1 h2=>by simp only[Sf,dif_pos (And.intro h1 h2)];exact(a7 s h1 h2).choose_spec.2)
 have h7:∀ l,aw H l=F (am 0) l:=fun l=>by
  rw[d_];refine aC fun p=>?_;have hz:bk (0:Fin (8*k)->Fin 2)=0:=fu _;simp[bH,hz,ax,cC,am]
 exact⟨P,b0,fun l o=>sub_eq_zero.mp<|gD (F:=fun W=>aw H W-ak P W) h4 a8 (fun W V
  hW=>(ed q W V hW).sub (eh P W V hW))
   (fun W hW=>by rw[mul_sub,h7 W,zO W hW,u0];simp[ak]) l o⟩
private lemma iQ {m : ℕ} {G : cJ (2 * m)} (q : aR G) {P : U} (r : P.IsHomogeneous (2 * m))
  (c : ∀ l, af l -> aw G l = ak P l) : P∈bf (2*m) := by
 have A:=isHomogeneous_X ℂ (σ:=Fin 4)
 have J:∀ v:Fin 4->U,(∀ i,(v i).IsHomogeneous 1) ->(∀ l,af l->ak (aG v P) l=ak P l) ->
   aG v P=P:=fun v hv h =>
  sub_eq_zero.mp<|dy (by
     have h1:(aG v P).IsHomogeneous (1*(2*m)):=r.aeval v hv
     rw[one_mul] at h1;exact h1.sub r)
   fun l o=>by rw[map_sub];exact sub_eq_zero.mpr (h l o)
 have H:∀(v:Fin 4→U) (l W:ao),(fun i=>eval (c6 l) (v i))=(fun i=>ae i W) → ak (aG
   v P) l=ak P W:=fun v l W h=>by
  dsimp only[ak];rw[bx];exact Y (fun x:Fin 4->ℂ=>eval x P) h
 refine⟨r,J _ (fun | 0=>A 0 | 1=>A 1 | 2=>(A 2).neg | 3=>(A 3).neg) fun l o=>?_,
  J _ (fun | 0=>A 0 | 1=>A 1 | 2=>A 2 | 3=>(A 3).neg) fun l o=>?_,
  J _ (fun | 0=>A 0 | 1=>A 2 | 2=>A 1 | 3=>A 3) fun l o=>?_,
  J _ (fun | 0=>A 0 | 1=>A 1 | 2=>A 3 | 3=>A 2) fun l o=>?_,
  J _ (fun i=>
   match i with
   | 0=>bU ((A 0).add (A 2)) | 1=>bU ((A 1).add (A 3))
   | 2=>bU ((A 0).sub (A 2)) | 3=>bU ((A 1).sub (A 3))) fun l o=>?_⟩
 · have h1:=(dx l o).1
   have N:=(dx _ (fV o)).1
   refine(H _ l (l.1+2,l.2.1,l.2.2) (by
     rw[show l.1+2=l.1+1+1 by ring1,N];ext ⟨_|_|_|_|_,_⟩
     · exact(eval_X 0).trans (congrFun h1 0).symm
     · exact(eval_X 1).trans (congrFun h1 1).symm
     · refine((map_neg _ _).trans (Y (- ·) (eval_X 2))).trans (Eq.symm ?_)
       exact(Y (O * ·) (congrFun h1 2)).trans (by change _*(_*_)=_;rw[<-aW,I_mul_I,neg_one_mul])
     · refine((map_neg _ _).trans (Y (- ·) (eval_X 3))).trans (Eq.symm ?_)
       exact(Y (O * ·) (congrFun h1 3)).trans (by change _*(_*_)=_;rw[<-aW,I_mul_I,neg_one_mul])
     · omega)).trans ?_
   rw[<-c _ (iu o),(eV q l o).1,c l o]
 · refine(H _ l (l.1,l.2.1+1,l.2.2) (by
     exact(bT (c6 l)).2.1.trans (dx l o).2.1.symm)).trans ?_
   rw[<-c _ (gv o),(eV q l o).2.1,c l o]
 · refine(H _ l (l.2.2,l.2.1,l.1) (by
     exact(bT (c6 l)).2.2.1.trans (dx l o).2.2.1.symm)).trans ?_
   have Q:af (l.2.2,l.2.1,l.1):=⟨o.2.1,o.1,by rw[mul_comm];exact o.2.2⟩
   rw[<-c (l.2.2,l.2.1,l.1) Q,(eV q l o).2.2.1,c l o]
 · have hS:af (l.1+2*l.2.1+l.2.2,l.2.1+l.2.2,l.2.2) :=⟨by
     simp;nlinarith only[o.1,o.2.1,o.2.2,sq_nonneg (l.2.1.im+l.2.2.im)],o.2.1,
     by simp only[add_im,mul_im,re_ofNat,im_ofNat,zero_mul,add_zero];linear_combination o.2.2⟩
   refine(H _ l (l.1+2*l.2.1+l.2.2,l.2.1+l.2.2,l.2.2) (by
     rw[(dx l o).2.2.2.2.1];exact(bT (c6 l)).2.2.2.1)).trans ?_
   rw[<-c _ hS,(eV q l o).2.2.2.2.1,c l o]
 · set D:ℂ:=(-O*l.1)^(1/2:ℂ)
   have E:D^(2*m)≠0:=pow_ne_zero _ fun h=>by
    have:D^2 = -O*l.1:=by simp only[D,<-cpow_nat_mul];norm_num
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (fun e=>o.1.ne' (by simp[e])) (this.symm.trans
     (by simp[h]))
   refine mul_left_cancel₀ E ?_;have M:=(eV q l o).2.2.2.2.2;rw[c _ (kK o),c l o] at M;rw[<-M]
   let s:=(sqrt 2:ℂ)⁻¹
   let w:Fin 4→ℂ:=![s*(ae 0 l+ae 2 l),s*(ae 1 l+ae 3 l),s*(ae 0 l-ae 2 l),s*(ae 1 l-ae 3 l)]
   symm;change eval (fun i=>ae i _) P=_
   rw[show(fun i=>ae i (-1/l.1,l.2.1/l.1,l.2.2-l.2.1^2/l.1))=D•w by
     rw[(dx l o).2.2.2.2.2];ext ⟨_|_|_|_|_,_⟩;on_goal 5=>omega
     all_goals exact aW _ _ _,
    fr r,ak,bx]
   exact Y (D^(2*m) * ·) (Y (fun x:Fin 4->ℂ=>eval x P)
     ((bT (c6 l)).2.2.2.2.1 s).symm)
private lemma eI {m : ℕ} {G : cJ (2 * m)} (c : aR G) : ∃ P∈bf (2*m),∀ o,af
 o->aw G o=ak P o := by
 have M:=dq.1.1;let r:=(4-m%4)%4;let k:=(m+r)/4;have N:2*m+1*(2*r)=8*k:=by omega
 rcases gE ((cX N _).1 (cE c (bt M (2*r)))) with⟨PH,q,v⟩
 rcases gE ((cX (show 2*m*4=8*m by ring1) _).1 (bt c 4)) with⟨R,ab,am⟩
 have E:∀ o,af o->aw (cN gramZ (2*r)) o=ak (ac^r) o :=
  fun o l=>by rw[ee M _ l,pow_mul,eD l,ak,map_pow]
 have zB:PH^4=ac^(4*r)*R:=sub_eq_zero.mp<|dy (((show 8*k*4=32*k by ring1)▸q.pow 4).sub ((show
  2*(4*r)+8*m=32*k by omega) ▸
    (cM.1.pow (4*r)).mul ab))
  fun o l=>by
   have e1:=v o l;have e2:=am o l;have H:=E o l
   simp only[dV,de c (bt M _) l,ee c 4 l,H,ak,aP] at e1 e2
   simp only[map_sub,map_pow,map_mul,<-e1,<-e2];ring1
 have D:∀ t (A:U),A^4=ac^(4*t)*R->∃ P,A=ac^t*P:=fun t=>by
  induction t with
  | zero=>exact fun A _=>⟨A,by simp⟩
  | succ t ih =>
   intro A h
   rcases fG.dvd_of_dvd_pow ⟨ac^(4*t+3)*R,by
    rw[h,show 4*(t+1)=1+(4*t+3) by ring1,pow_add,pow_one,aW]⟩
    with⟨A1,rfl⟩
   rcases ih A1 (mul_left_cancel₀ (pow_ne_zero 4 ei)
    (by rw[<-mul_pow,h,mul_add,mul_one,pow_add];ring1)) with⟨P,rfl⟩
   exact⟨P,by rw[pow_succ',aW]⟩
 rcases D r PH zB with⟨P,rfl⟩
 have Q:P.IsHomogeneous (2*m):=f7 (cM.1.pow r) (by convert q using 1;omega) (pow_ne_zero r
  ei)
 have J:∀ o,af o->aw G o=ak P o:=fun o l=>sub_eq_zero.mp <|
  gD (F:=fun W=>aw G W-ak P W) (cM.1.pow r) (pow_ne_zero r ei) (fun W V
   hW=>(ed c W V hW).sub (eh P W V hW))
   (fun W hW=>by
    have h:=v W hW;rw[dV,de c (bt M _) hW,E W hW,mul_comm] at h
    simpa only[mul_sub,sub_eq_zero,ak,ar] using h) o l
 exact⟨P,iQ c Q J,J⟩
private lemma iR {m : ℕ} {G : cJ (2 * m + 1)} (c : aR G) : ∃ zU∈bf (2*m),∀ A,
 af A->aw G A=aw gramZ A*ak zU A := by
 have q:=dq.1.1;rcases eI ((cX (show 2*m+1+1=2*(m+1) by omega) _).1 (cE c q)) with⟨P,v,r⟩
 rcases eI ((cX (show(2*m+1)+(2*m+1)=2*(2*m+1) by omega) _).1 (cE c c)) with⟨R,hR,ab⟩
 rcases fG.dvd_of_dvd_pow ⟨R,sub_eq_zero.mp<|dy (((show 2*(m+1)*2=4*m+4
  by ring1)▸v.1.pow 2).sub
   ((show 2+2*(2*m+1)=4*m+4 by ring1)▸cM.1.mul hR.1))
  fun A l=>by
   have e1:=r A l;have e2:=ab A l;have J:=eD l;simp only[dV,de c q l,de c c l,ak] at e1 e2 J
   simp only[map_sub,map_pow,map_mul,<-e1,<-e2,<-J];ring1⟩ with⟨zU,rfl⟩
 have E:∃ zB,af zB∧aw gramZ zB≠0:=by
  by_contra h;exact ei<|dy cM.1 fun A l=>by rw[<-eD l,ds fun n=>h ⟨A,l,n⟩,sq,mul_zero]
 rcases E with⟨zB,D,H⟩
 have o:∀ g:U →ₐ[ℂ] U,g ac=ac → g (ac*zU)=ac*zU → g zU=zU:=fun g hw h=>mul_left_cancel₀
  ei (by rwa[map_mul,hw] at h)
 rcases bF 0 with⟨K,L,M,N⟩;rcases v.2 with⟨zO,Q,T,zY,Z⟩
 exact⟨zU,⟨f7 cM.1 (by convert v.1 using 1;omega) ei,o _ K zO,o _ L Q,o _ M T,o _ N zY,o _
   eQ.2.2.2.2.1 Z⟩,
  fun A l=>sub_eq_zero.mp<|fO (F:=fun W=>aw G W-aw gramZ
   W*ak zU W) (ed q)
   (fun W V hW=>(ed c W V hW).sub ((ed q W V hW).mul (eh zU W V
    hW))) D H
   (fun W hW=>by
    have h:=r W hW;rw[dV,de c q hW,mul_comm] at h;dsimp only[ak] at h ⊢
    rw[map_mul,<-eD hW,sq,aW] at h
    simpa only[mul_sub,sub_eq_zero] using h) A l⟩
private lemma f8 {α : Type} {f : α -> ℂ} {g : α -> ℝ} (S : Finset α) (q : Summable f) (h :
 Summable g) (l : ∀ x, 0 ≤ g x) {c : ℝ} (r : 0 ≤ c) (o : ∀ x : ((S : Set α)ᶜ : Set α), ‖f x.1‖
 ≤ c * g x.1) : ‖∑' x:((S:Set α)ᶜ : Set α),f x.1‖ ≤ (∑' x,g x)*c := by
 let Sc:Set α:=(S:Set α)ᶜ;have v:Summable fun x:Sc=>‖f x.1‖ := (q.subtype Sc).norm
 have A:Summable fun x:Sc=>c*g x.1:=(h.subtype Sc).mul_left c
 refine(norm_tsum_le_tsum_norm v).trans ((Summable.tsum_le_tsum o v A).trans ?_)
 rw[tsum_mul_left,mul_comm];refine cw ?_ r
 rw[_root_.tsum_subtype];exact(h.indicator Sc).tsum_le_tsum (fun x=>by
   by_cases hx:x∈Sc
   · rw[Set.indicator_of_mem hx]
   · rw[Set.indicator_of_notMem hx];exact l x) h
private def aN (f : ℝ -> ℂ) (a : Fin 5 -> ℂ) : Prop :=
 ∃ C ≥ (0:ℝ),∀ y:ℝ,1 ≤ y ->‖f y-∑ k,a k*(aa (-B*y):ℂ)^k.1‖ ≤ C*aa (-5*B
  *y)
private def bp (a b : Fin 5 -> ℂ) : Fin 5->ℂ :=
 ![a 0*b 0,a 0*b 1+a 1*b 0,a 0*b 2+a 1*b 1+a 2*b 0,a 0*b 3+a 1*b 2+a 2
  *b 1+a 3*b 0,
  a 0*b 4+a 1*b 3+a 2*b 2+a 3*b 1+a 4*b 0]
private lemma cg {f g : ℝ -> ℂ} {a} (h : ∀ y, 1 ≤ y -> f y = g y) : aN f a->aN g a
 | ⟨C,h0,hC⟩=>⟨C,h0,fun y hy=>by rw[<-h y hy];exact hC y hy⟩
private lemma cR {f a} (b : Fin 5 -> ℂ) (h : aN f a) (e : ∀ k, a k = b k) : aN f b :=
 funext e▸h
private lemma bh {a b c d e : ℂ} : (![a,b,c,d,e]:Fin 5->ℂ) 2=c:=rfl
private lemma bi {a b c d e : ℂ} : (![a,b,c,d,e]:Fin 5->ℂ) 3=d:=rfl
private lemma bj {a b c d e : ℂ} : (![a,b,c,d,e]:Fin 5->ℂ) 4=e:=rfl
private lemma fc : (∀ {f g a b},aN f a -> aN g b -> aN (fun y=>f y+g y) fun k=>a k+b k)
 ∧ (∀ {f a} (c:ℂ),aN f a->aN (fun y=>c*f y) fun k=>c*a k)∧(∀ {f g a b},aN f a ->
 aN g b->aN (fun y=>f y*g y) (bp a b))∧(∀ {f a b},aN f a->aN f b->a=b) := by
 refine⟨?_,?_,?_,?_⟩
 · rintro f g a b ⟨A,hA0,J⟩ ⟨r,hB0,M⟩;refine⟨A+r,add_nonneg hA0 hB0,fun y hy=>?_⟩
   simp only[add_mul,sum_add_distrib,add_sub_add_comm]
   exact(norm_add_le _ _).trans (add_le_add (J y hy) (M y hy))
 · rintro f a c ⟨C,h0,h⟩;refine⟨‖c‖*C,ah (aU c) h0,fun y hy=>?_⟩
   simp_rw[aW,<-mul_sum,<-mul_sub,norm_mul];simpa[aW] using aE (h y hy) (aU c)
 · rintro f g a b ⟨C1,hC1,h1⟩ ⟨C2,hC2,h2⟩
   let A:=∑ k,‖a k‖;let r:=∑ k,‖b k‖;have J:0≤A:=sum_nonneg fun _ _=>aU _
   have M:0≤r:=sum_nonneg fun _ _=>aU _;refine⟨(C1+A)*C2+C1*r+A*r,
    add_nonneg (add_nonneg (ah (add_nonneg hC1 J) hC2)
    (ah hC1 M)) (ah J M),fun y hy=>?_⟩
   set q:=aa (-B*y);set E:=aa (-5*B*y)
   have N:q≤1:=Real.exp_le_one_iff.mpr (by linarith only[ah pi_pos.le (zero_le_one.trans hy)])
   have F:E≤1:=Real.exp_le_one_iff.mpr (by linarith only[ah pi_pos.le (zero_le_one.trans hy)])
   have hp:∀ c:Fin 5->ℂ,‖∑ k,c k*(q:ℂ)^k.1‖≤∑ k,‖c k‖ := fun c =>(norm_sum_le _ _).trans<|sum_le_sum
    fun k _=>by
     rw[norm_mul,norm_pow,cG,cZ (aI _)];exact mul_le_of_le_one_right (aU _) (pow_le_one₀ (aI _) N)
   set l:=∑ k,a k*(q:ℂ)^k.1;set o:=∑ k,b k*(q:ℂ)^k.1;set D:=∑ k,bp a b k*(q:ℂ)^k.1
   have hf:‖f y‖≤C1+A:=by
    rw[<-sub_add_cancel (f y) l];exact(norm_add_le _ _).trans ((add_le_add (h1 y hy) (hp a)).trans
     (by
       have c0:=nonneg_of_mul_nonneg_left ((aU _).trans (h1 y hy)) (bb _)
       linarith only[mul_le_of_le_one_right c0 F]))
   have ht:‖l*o-D‖≤A*r*E:=by
    have hd:l*o-D=∑ i:Fin 5,∑ j:Fin 5,(if 5 ≤ i.1+j.1 then a i*b j*(q:ℂ)^(i.1+j.1) else 0):=by
     have v2:(2:Fin 5).1=2:=rfl;have v3:(3:Fin 5).1=3:=rfl;have v4:(4:Fin 5).1=4:=rfl
     dsimp only[l,o,D,bp]
     simp only[sum_univ_five,isValue,val_zero,val_one,v2,v3,v4,aB,aH,
      bh,bi,bj,Nat.reduceAdd,Nat.reduceLeDiff,↓reduceIte,zero_add,add_zero]
     exact(fun{R:Type}[CommRing R](a0 a1 a2 a3 a4 b0 v H b3 b4 t:R)=>show
      (a0*t^0+a1*t^1+a2*t^2+a3*t^3+a4*t^4)*(b0*t^0+v*t^1+H*t^2+b3*t^3+b4*t^4)-
      (a0*b0*t^0+(a0*v+a1*b0)*t^1+(a0*H+a1*v+a2*b0)*t^2+
       (a0*b3+a1*H+a2*v+a3*b0)*t^3+(a0*b4+a1*b3+a2*H+a3*v+a4*b0)*t^4)=
      a1*b4*t^5+(a2*b3*t^5+a2*b4*t^6)+(a3*H*t^5+a3*b3*t^6+a3*b4*t^7)+
      (a4*v*t^5+a4*H*t^6+a4*b3*t^7+a4*b4*t^8) by ring1)
      (a 0) (a 1) (a 2) (a 3) (a 4) (b 0) (b 1) (b 2) (b 3) (b 4) q
    rw[hd]
    refine((norm_sum_le _ _).trans (sum_le_sum fun i _=>(norm_sum_le _ _).trans (sum_le_sum fun j
     _=>show _≤‖a i‖*‖b j‖*E from ?_))).trans_eq
     (by simp only[A,r,sum_mul,mul_sum,aW];exact sum_comm)
    split_ifs with h5
    · rw[norm_mul,norm_mul,norm_pow,cG,cZ (aI _),<-Real.exp_nat_mul]
      have:(5:ℝ)≤(i.1+j.1:ℕ):=by exact_mod_cast h5
      exact aE (bq (by
        linarith only[aE this (ah pi_pos.le (zero_le_one.trans hy))])) (ah (aU _) (aU _))
    · rw[norm_zero];exact ah (ah (aU _) (aU _)) (aI _)
   rw[show f y*g y-D=f y*(g y-o)+(f y-l)*o+(l*o-D) by ring1]
   refine((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
   rw[norm_mul,norm_mul]
   linarith[mul_le_mul hf (h2 y hy) (aU _) (add_nonneg hC1 J),
    mul_le_mul (h1 y hy) (hp b) (aU _) (ah hC1 (aI _)),
    mul_right_comm C1 E r,aW (C1+A) C2 E]
 · rintro f a b ⟨C1,hC1,h1⟩ ⟨C2,hC2,h2⟩
   let d k:=a k-b k;let R:=C1+C2+∑ k,‖d k‖
   refine funext fun k=>sub_eq_zero.mp ((Nat.strong_induction_on (p:=fun m=>∀ h:m<5,d ⟨m,h⟩=0) k.1
    fun m ih hm =>
    norm_eq_zero.mp<|le_antisymm ?_ (aU _)) k.2)
   refine ge_of_tendsto (f:=fun y:ℝ=>R*aa (-B*y)) (by
     simpa using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
     (neg_lt_zero.mpr pi_pos) tendsto_id)).const_mul R) ?_
   filter_upwards [Filter.eventually_ge_atTop (1:ℝ)] with y hy
   set q:=aa (-B*y);let P:=univ.filter fun k:Fin 5=>m<k.1
   have hd:‖∑ k,d k*(q:ℂ)^k.1‖≤(C1+C2)*aa (-5*B*y):=by
    rw[show(∑ k,d k*(q:ℂ)^k.1)=(f y-∑ k,b k*(q:ℂ)^k.1) -
     (f y-∑ k,a k*(q:ℂ)^k.1) by simp[d,sub_mul,sum_sub_distrib]]
    exact(norm_sub_le _ _).trans ((add_le_add (h2 y hy) (h1 y hy)).trans_eq (by ring1))
   have Q:d ⟨m,hm⟩*(q:ℂ)^m =(∑ k,d k*(q:ℂ)^k.1)-∑ k∈P,d k*(q:ℂ)^k.1:=eq_sub_of_add_eq<|by
     rw[<-add_sum_erase _ _ (mem_univ (⟨m,hm⟩:Fin 5))];congr 1
     refine sum_subset (fun k hk=>mem_erase.mpr ⟨fun e=>(ck hk).2.ne' (Y Fin.val e),mem_univ _⟩)
      fun k hk hn=>?_
     have:k.1≠m:=fun e=>(mem_erase.mp hk).1 (Fin.ext e)
     have:¬ m<k.1:=fun h=>hn (mem_filter.mpr ⟨mem_univ _,h⟩)
     rw[show d k=0 from ih k.1 (by omega) k.2,zero_mul]
   have hn:=aE ((Y norm Q).trans_le (norm_sub_le _ _)) (aI (m*B*y))
   rw[norm_mul,norm_pow,cG,cZ (aI _),<-Real.exp_nat_mul,df,<-bJ,show m*B*y+m*(-B*y)=0
    by ring1,show aa 0=1 from Real.exp_zero,mul_one,mul_add] at hn
   have hp:0<B*y:=mul_pos pi_pos (lt_of_lt_of_le one_pos hy)
   have G:(m:ℝ)≤4:=by exact_mod_cast show m≤4 by omega
   have v:aa (m*B*y)*‖∑ k,d k*(q:ℂ)^k.1‖ ≤(C1+C2)*aa (-B*y) :=(aE hd (aI _)).trans<|by
     dsimp only[aa];rw[df,<-bJ];exact aE (bq (by linarith only[aE G hp.le])) (add_nonneg hC1 hC2)
   have H:aa (m*B*y)*‖∑ k∈P,d k*(q:ℂ)^k.1‖ ≤(∑ k,‖d k‖)*aa (-B*y) :=((aE (norm_sum_le _ _)
     (aI _)).trans (by
     rw[mul_sum,sum_mul];refine sum_le_sum fun k hk=>?_
     rw[norm_mul,norm_pow,cG,cZ (aI _),<-Real.exp_nat_mul,df,<-bJ]
     have:(m:ℝ)+1≤k.1:=by exact_mod_cast(ck hk).2
     exact aE (bq (by linarith only[aE this hp.le])) (aU _))).trans
     (cw (sum_le_univ_sum_of_nonneg (s:=P) fun _=>aU _) (aI _))
   exact hn.trans ((add_le_add v H).trans_eq (add_mul (C1+C2) (∑ i,‖d i‖) _).symm)
private lemma bv {u v : Fin 5 -> ℂ} (h : u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2 ∧ u 3 = v 3 ∧ u 4 = v 4)
 (k : Fin 5) : u k=v k:=match k with | 0=>h.1 | 1=>h.2.1 | 2=>h.2.2.1 | 3=>h.2.2.2.1 | 4=>h.2.2.2.2
private lemma dF {f g a b} (v : Fin 5 -> ℂ) (hf : aN f a) (hg : aN g b) (e : ∀ k, bp a b k = v
 k) : aN (fun y=>f y*g y) v :=
 cR v (fc.2.2.1 hf hg) e
private lemma dG {f a} (v : Fin 5 -> ℂ) (hf : aN f a) (e : ∀ k, bp a a k = v k) : aN (fun y=>f
 y^2) v:=cg (fun _ _=>(sq _).symm) (dF v hf hf e)
private def aj : Bool->ℂ->ℂ->ℂ | true,x,_=>x | false,_,y=>y
private noncomputable abbrev cm (b : Bool) (y : ℝ) : ao :=
 (O*y,if b then 1/2 else 0,O*y)
private lemma f9 (b : Bool) : (∀ y,1 ≤ y->af (cm b y))∧aN (fun y=>ae 0 (cm b y) ^
 2) ![1,0,8,0,24]∧aN (fun y=>ae 1 (cm b y)^2) ![0,4,0,aj b (-16) 16,0]∧aN
 (fun y=>ae 2 (cm b y)^2) ![0,4,0,aj b (-16) 16,0]∧aN (fun y=>ae 3 (cm b y)
 ^ 2) ![0,0,aj b 0 16,0,0] := by
 have A:∀ y,1≤y->af (cm b y):=fun y hy=>by
  have hp:0<y:=by linarith only[hy]
  have i0:(if b then (1/2:ℂ) else 0).im=0:=by
   cases b<;>simp only[↓reduceIte,false_eq_true,zero_im,
    Complex.div_ofNat_im,Complex.one_im,zero_div]
  have i1:=cI y
  exact⟨i1.symm▸hp,i1.symm▸hp,by dsimp only[cm];rw[i1,i0];linarith only[mul_pos hp hp]⟩
 have q:=eA (half_pos pi_pos) 0
 let E (s:ℂ) (y:ℝ):=∑' m:ℤ,s^m*(aa (-2*B*y*m^2):ℂ)
 let l (y:ℝ):=∑' m:ℤ,(aa (-(B/2)*y*(2*m+1)^2):ℂ)
 have r:∀(s:ℂ) {y:ℝ},‖s‖=1->1≤y->Summable fun m:ℤ=>s^m*(aa (-2*B*y*m^2):ℂ):=fun s {y} hs hy =>
   of_norm_bounded q fun m=>by
   simp only[norm_mul,norm_zpow,hs,one_zpow,one_mul,cG,cZ (aI _),zero_mul,add_zero]
   exact bq (by have h0:=ah pi_pos.le (sq_nonneg (m:ℝ));linarith only[aE hy h0,h0])
 have c:∀{y:ℝ},1≤y->Summable fun m:ℤ=>(aa (-(B/2)*y*(2*m+1)^2):ℂ):=fun {y} hy =>
   of_norm_bounded q fun m=>by
   simp only[cG,cZ (aI _),zero_mul,add_zero]
   have hq:(m:ℝ)^2≤(2*m+1)^2:=by
    exact_mod_cast show m^2≤(2*m+1)^2 by
     simpa only[sq_abs] using d4 (abs_nonneg m) (by rcases abs_choice m with h|h<;>omega)
   refine bq ?_;have hp:=pi_pos;have h0:=ah hp.le (sq_nonneg (2*(m:ℝ)+1))
   linarith only[aE hy h0,aE hq hp.le]
 have N:∀ s:ℂ,s=1∨s = -1->aN (E s) ![1,0,2*s,0,0]:=fun s hs=>by
  have D:‖s‖=1:=by rcases hs with rfl | rfl<;>[exact norm_one;exact(norm_neg (1:ℂ)).trans norm_one]
  refine⟨∑' m:ℤ,aa (-(B/2)*m^2+0 * |(m:ℝ)|),tsum_nonneg fun _=>aI _,fun y hy=>?_⟩
  let S:Finset ℤ:={-1,0,1};have P:=r s D hy
  have he:(∑ m∈S,s^m*(aa (-2*B*y*m^2):ℂ)) =∑ k:Fin 5,(![1,0,2*s,0,0]:Fin 5->ℂ) k*(aa
    (-B*y):ℂ)^k.1:=by
   rw[sum_insert (by simp only[mem_insert,mem_singleton];omega),
    sum_insert (by simp only[mem_singleton];omega),sum_singleton,sum_univ_five]
   change s^(-1:ℤ)*_+(s^(0:ℤ)*_+s^(1:ℤ)*_)=1*(_^0)+0*_+2*s*(_^2)+0*_+0*_
   simp only[aa,Int.cast_neg,Int.cast_one,Int.cast_zero,neg_sq,one_pow,pow_zero,
    zero_pow two_ne_zero,mul_one,mul_zero,zero_mul,Real.exp_zero,ofReal_one,
    zpow_neg_one,zpow_zero,zpow_one,<-ofReal_pow,<-Real.exp_nat_mul,
    show ((2:ℕ):ℝ)*(-B*y) = -2*B*y by push_cast;ring1]
   rcases hs with rfl | rfl<;>[rw[inv_one];rw[inv_neg,inv_one]]<;>ring1
  dsimp only[E];rw[<-P.sum_add_tsum_compl (s:=S),he,add_sub_cancel_left]
  refine f8 S P q (fun _=>aI _) (aI _) fun m=>?_
  have J:(4:ℝ)≤(m.1:ℝ)^2:=by
   have:m.1∉S:=m.2;simp only[S,mem_insert,mem_singleton] at this
   exact_mod_cast show(4:ℤ)≤ m.1^2 by exact d4 (a:=2) (by omega) (by omega)
  have h1:=aE (show -2*y*(m.1:ℝ)^2 ≤ -5*y-(m.1:ℝ)^2/2 by
   linarith only[ah (sub_nonneg.mpr hy) (sub_nonneg.mpr J),hy,J]) pi_pos.le
  simp only[norm_mul,norm_zpow,D,one_zpow,one_mul,cG,cZ (aI _),<-bJ,zero_mul,add_zero]
  exact bq (by linarith only[h1])
 have Q:aN (fun y=>l y^2) ![0,4,0,0,0]:=by
  have hg:Summable fun m:ℤ=>aa (-(B/2)*((m:ℝ)^2-4)) :=(q.mul_left (aa (2*B))).congr fun
   m=>by dsimp only[aa];simp only[zero_mul,add_zero,<-bJ];congr 1;ring1
  set C:=∑' m:ℤ,aa (-(B/2)*((m:ℝ)^2-4));have hC:0≤C:=tsum_nonneg fun _=>aI _
  refine⟨C*(C+4),ah hC (by linarith only[hC]),fun y hy=>?_⟩
  let S:Finset ℤ:={-1,0};set p:=aa (-(B/2)*y);have hd:‖l y-2*(p:ℂ)‖≤C*aa (-(9/2)*B*y):=by
   dsimp only[l];rw[<-(c hy).sum_add_tsum_compl (s:=S),show(∑ m∈S,(aa
    (-(B/2)*y*(2*m+1)^2):ℂ))=2*p by simp[S,p,sum_pair (by omega:(-1:ℤ)≠0),two_mul],
    add_sub_cancel_left]
   refine f8 S (c hy) hg (fun _=>aI _) (aI _) fun m=>?_
   have hm:m.1 ≤ -2∨1≤ m.1:=by
    have:m.1∉S:=m.2;simp only[S,mem_insert,mem_singleton,not_or] at this;omega
   have h9:(m.1:ℝ)^2+5≤(2*(m.1:ℝ)+1)^2:=by
    exact_mod_cast show m.1^2+5≤(2*m.1+1)^2 by
     have:0≤(3*m.1-2)*(m.1+2):=by
      rcases hm with h|h<;>[exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega);
       exact mul_nonneg (by omega) (by omega)]
     exact sub_nonneg.mp (by rwa[show(2*m.1+1)^2-(m.1^2+5)=(3*m.1-2)*(m.1+2) by ring1])
   have am:(9:ℝ)≤(2*(m.1:ℝ)+1)^2:=by
    exact_mod_cast (d4 (a:=3) (by omega) (by omega):(9:ℤ)≤(2*m.1+1)^2)
   have h1:=aE (show -y*(2*(m.1:ℝ)+1)^2 ≤ -9*y-((m.1:ℝ)^2-4) by
    have h0:=ah (sub_nonneg.mpr hy) (sub_nonneg.mpr am)
    rw[sub_mul,one_mul,mul_sub] at h0;linarith only[h0,h9])
    (half_pos pi_pos).le
   simp only[cG,cZ (aI _),<-bJ];exact bq (by linarith only[h1])
  have F:‖(l y-2*p)+4*(p:ℂ)‖≤(C+4)*p:=(norm_add_le _ _).trans<|by
   rw[norm_mul,Complex.norm_ofNat,cG,cZ (aI _)]
   have a0:aa (-(9/2)*B*y)≤p:=bq (by linarith only[ah pi_pos.le (zero_le_one.trans hy)])
   linarith only[hd,aE a0 hC]
  rw[show l y^2-∑ k:Fin 5,(![0,4,0,0,0]:Fin 5->ℂ) k*(aa (-B*y):ℂ)^k.1 =(l y-2*p)*((l y-2*p)+4*p)
    by
   simp only[sum_univ_five,val_one,isValue,aB,aH,bh,bi,bj,zero_mul,zero_add,add_zero,pow_one,
    <-show(p:ℂ)^2=aa (-B*y) by
     dsimp only[p,aa];rw[<-ofReal_pow,<-Real.exp_nat_mul]
     congr 2;push_cast;ring1];ring1,norm_mul]
  exact(mul_le_mul hd F (aU _) (ah (by linarith) (aI _))).trans_eq
   (by dsimp only[p,aa];rw[aW,df _ (C+4),<-aW,<-bJ];congr 2;ring1)
 have o:∀(a:Fin 2 × Fin 2) (y:ℝ) (m:ℤ×ℤ),aQ a (cm b y) m =(if b then aq
   (B*O/2*((2*m.1+a.1.1:ℤ)*(2*m.2+a.2.1:ℤ))) else 1) *(aa (-(B/2)*y*(2*m.1+a.1.1)^2):ℂ) *(aa
   (-(B/2)*y*(2*m.2+a.2.1)^2):ℂ):=fun a y m=>by
  dsimp only[aQ,cm,aq,aa,B,O];simp only[ofReal_exp]
  cases b<;>simp only[↓reduceIte,false_eq_true,one_mul,<-exp_add,cast_add,cast_mul,Int.cast_ofNat,
   cast_natCast]<;>congr 1 <;>
   (push_cast;linear_combination (Real.pi:ℂ)*y*(2*(m.1+(a.1.1:ℂ)/2)^2 +2*(m.2+(a.2.1:ℂ)/2)^2)*I_sq)
 have K:=dG ![1,0,4,0,4] (N 1 (Or.inl rfl)) (bv (by
      dsimp only[bp,aB,aH,bh,bi,bj];norm_num1;trivial))
 have m0:aN (fun y=>ae 0 (cm b y)^2) ![1,0,8,0,24]:=cg (fun y hy=>Y (· ^ 2)<|by
   rw[sq,ae,tsum_mul_tsum_of_summable_norm (r 1 norm_one hy).norm (r 1 norm_one hy).norm]
   refine(aC fun m=>(o (0,0) y m).trans ?_).symm;simp only[val_zero,cz,add_zero,one_zpow,one_mul]
   rw[show(if b then aq (B*O/2*(((2*m.1:ℤ):ℂ)*((2*m.2:ℤ):ℂ))) else 1)=1 by
    cases b<;>[rfl;exact(ai rfl).trans (by
     rw[show(B:ℂ)*O/2*(((2*m.1:ℤ):ℂ)*((2*m.2:ℤ):ℂ)) =2*B*O*((m.1*m.2:ℤ):ℂ)
      by push_cast;ring1];exact bW _)],
    one_mul];exact congrArg₂ (· * ·) (by dsimp only[aa];congr 2;ring1)
     (by dsimp only[aa];congr 2;ring1))
   (dG ![1,0,8,0,24] K (bv (by
      dsimp only[bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 let v:ℂ:=if b then -1 else 1
 have a1:v=1∨v = -1:=by cases b<;>[exact .inl rfl;exact .inr rfl]
 have a2:‖v‖=1:=by cases b<;>[exact norm_one;exact (norm_neg (1:ℂ)).trans norm_one]
 have m1:aN (fun y=>ae 1 (cm b y)^2) ![0,4,0,aj b (-16) 16,0]:=cg (fun y hy=>by
   rw[<-mul_pow];refine Y (· ^ 2) ?_
   rw[ae,tsum_mul_tsum_of_summable_norm (r v a2 hy).norm (c
    hy).norm];refine(aC fun m=>(o (0,1) y m).trans ?_).symm
   simp only[val_zero,val_one,cz,add_zero,cast_one]
   refine Y (· * _) (congrArg₂ (· * ·) ?_ (by dsimp only[aa];congr 2;ring1))
   cases b<;>simp only[v,↓reduceIte,false_eq_true,one_zpow]
   dsimp only[aq]
   rw[show(B:ℂ)*O/2*(((2*m.1:ℤ):ℂ)*((2*m.2+1:ℤ):ℂ))=m.1*(B*O)+2*B*O*((m.1*m.2:ℤ):ℂ)
     by push_cast;ring1,
    exp_add,bW,mul_one,exp_int_mul,exp_pi_mul_I])
   (dF _ (dG ![1,0,4*v,0,4] (N v a1)
    (bv (by
      rw[show v=aj b (-1) 1 by cases b<;>rfl];cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))) Q
    (bv (by
      rw[show v=aj b (-1) 1 by cases b<;>rfl];cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
 refine⟨A,m0,m1,cg (fun y hy=>Y (· ^ 2) (congrFun (dx (cm b y) (A y hy)).2.2.1 2).symm) m1,?_⟩
 cases b
 · exact cg (fun y hy=>Y (· ^ 2)<|by
    rw[sq,ae,tsum_mul_tsum_of_summable_norm (c hy).norm (c hy).norm]
    exact(aC fun m=>by
     rw[show ce 3=(1,1) from rfl,o]
     simp only[false_eq_true,↓reduceIte,aZ,cast_one,one_mul]).symm)
    (dG _ Q (bv (by
      dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 · refine⟨0,le_rfl,fun y _=>?_⟩
   let M (m:ℤ×ℤ):=(m.1,-1-m.2)
   have ab:Function.LeftInverse M M:=fun⟨_,_⟩=>bg rfl (by dsimp only[M];omega)
   let H:_ ≃ _:=⟨M,M,ab,ab⟩;have G:ae 3 (cm true y) = -ae 3 (cm true y):=by
    rw[ae,<-tsum_neg,<-H.tsum_eq];refine aC fun m=>?_
    simp only[show ce 3=(1,1) from rfl,o,H,M,coe_fn_mk,val_one,cast_one,↓reduceIte,
     show(2*((-1-m.2:ℤ):ℝ)+1)^2 =(2*(m.2:ℝ)+1)^2 by push_cast;ring1,<-neg_mul];congr 2
    dsimp only[aq]
    rw[show(B:ℂ)*O/2*((2*m.1+1:ℤ)*(2*(-1-m.2)+1:ℤ)) =B*O/2*((2*m.1+1:ℤ)*(2*m.2+1:ℤ))+B*O +
      2*B*O*((-2*m.1*m.2-m.1-m.2-1:ℤ):ℂ) by push_cast;ring1,
     exp_add,bW,mul_one,exp_add,exp_pi_mul_I,
     mul_neg_one]
   simpa[sum_univ_five,aj] using show ae 3 (cm true y)=0 by linear_combination (1/2:ℂ)*G
private def cT (b : Bool) : Fin 4->Fin 5->ℂ
 | 0=>![1,72,aj b 2376 2520,aj b 47328 57120,aj b 629208 942552]
 | 1=>![1,40,aj b 1160 1240,aj b 25440 28320,aj b 366040 504280]
 | 2=>![1,24,aj b 744 792,aj b 17568 18528,aj b 255960 331224]
 | 3=>![1,8,aj b 968 984,aj b 7648 7712,aj b 254424 377304]
private noncomputable abbrev bY (P : U) (b : Bool) (y : ℝ) : ℂ:=ak P (cm b y)
private lemma iS (b : Bool) : aN (bY (ap 1) b) ![1,8,aj b 8 24,aj b (-32) 32,24] ∧
  aN (bY (ap 2) b) ![0,8,aj b 16 32,aj b 32 224,aj b (-128) 256] ∧
  aN (bY (ap 3) b) ![0,0,16,aj b 0 128,aj b 0 512] ∧
  aN (bY (ap 4) b) ![0,0,0,0,aj b 0 256] := by
 rcases fc with⟨qA,_,l,_⟩;rcases (f9 b).2 with⟨s0,s1,s2,s3⟩;rcases cW with⟨e1,e2,zB,e4⟩
 have o:=cR ![0,8,aj b 0 16,aj b 32 96,aj b 0 128] (qA (qA (l s0 s1) (l s0 s2)) (l s0 s3)) (bv
  (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 have A:=cR ![0,0,16,aj b 0 128,aj b (-128) 128] (qA (qA (l s1 s2) (l s1 s3)) (l s2 s3)) (bv
  (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 exact⟨cg (fun _ _=>(e1 _).symm) (cR _ (qA (qA (qA s0 s1) s2) s3)
   (bv (by
      cases b<;>
       (dsimp only[aj,aB,aH,bh,bi,bj];norm_num1;trivial)))),
  cg (fun _ _=>by dsimp only[bY,ak];rw[e2];ring1) (cR _ (qA o A)
   (bv (by
      cases b<;>
       (dsimp only[aj,aB,aH,bh,bi,bj];norm_num1;trivial)))),
  cg (fun _ _=>(zB _).symm) (cR _ (qA (qA (qA (l (l s0 s1) s2) (l (l s0 s1) s3)) (l (l s0 s2) s3))
   (l (l s1 s2) s3))
   (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))),
  cg (fun _ _=>(e4 _).symm) (cR _ (l (l (l s0 s1) s2) s3)
   (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))⟩
private lemma iT (b : Bool) : aN (bY ac b) ![1,8,aj b 8 24,aj b (-32) 32,24]∧aN (fun y
 => ak ac (cm b y)^2) ![1,16,aj b 80 112,aj b 64 448,aj b (-400) 1136]∧aN (fun y =>
 ak ac (cm b y)^3) ![1,24,aj b 216 264,aj b 800 1760,aj b 264 7944]∧aN (bY al b)
 ![1,-40,aj b 344 264,aj b (-992) 2528,aj b 264 7944]∧aN (bY an b) ![1,0,480,0,
 aj b 8160 61920] := by
 rcases fc with⟨o,l,zB,_⟩;rcases iS b with⟨m1,m2,G,H⟩;change aN (bY ac b) _ at m1
 have A:∀{f g a1 a2},aN f a1->aN g a2->aN (fun y=>f y-g y) fun k=>a1 k + -1*a2 k:=fun f g =>
   cg (fun _ _=>by ring1) (o f (l (-1) g))
 have c:=dG ![1,16,aj b 80 112,aj b 64 448,aj b (-400) 1136] m1
  (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 have h:aN (fun y=>bY ac b y^3) _:=cg (fun _ _=>by ring1) (dF ![1,24,aj b 216 264,aj b 800
  1760,aj b 264 7944] c m1 (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
 have E:aN (fun y=>bY ac b y^4) _:=cg (fun _ _=>by ring1) (dG ![1,32,aj b 416 480,aj b 2688
  4480,aj b 7648 29152] c (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
 have D:aN (bY aF b) _:=cg (fun _ _=>by simp[bY,ak,aF,ac]) (cR ![1,-16,aj b 16
  (-16),aj b (-64) (-448),112] (A c (l 4 m2)) (bv (by
      cases b<;>
       (dsimp only[aj,aB,aH,bh,bi,bj];norm_num1;trivial))))
 have q:aN (bY al b) _:=cg (fun _ _=>by simp[bY,ak,al,ac]) (cR ![1,-40,aj b 344
  264,aj b (-992) 2528,aj b 264 7944] (o (A h (zB (l 8 m1) m2)) (l 48 G))
   (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
 have F:aN (bY bE b) _:=cg (fun _ _=>by simp[bY,ak,bE,sq]) (cR ![1,-32,aj b 288
  224,aj b (-640) (-384),aj b 2528 63968] (o (zB D D) (l 192 H))
   (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
 exact⟨m1,c,h,q,cg (fun _ _=>by simp[an]) (cR ![1,0,480,0,aj b 8160 61920] (A (o (l
  (1/2) E) F) (zB (l (1/2) m1) q)) (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))⟩
private lemma iU (b : Bool) : aN (bY (ac^9) b) (cT b 0)∧aN (bY (ac^5*an) b)
 (cT b 1)∧aN (bY (ac^3*bN) b) (cT b 2)∧aN (bY (ac*an^2) b) (cT b 3)
 := by
 rcases fc with⟨zB,A,_,_⟩;rcases iT b with⟨m1,D,w3,H,mp⟩
 have c:=dG ![1,48,aj b 1008 1104,aj b 11968 16192,aj b 85584 170064] w3
  (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 have E:=dF ![1,16,aj b 560 592,aj b 7744 8128,aj b 46160 116816] D mp
  (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 have l:=dG ![1,-80,aj b 2288 2128,aj b (-29504) (-16064),aj b 198224 (-116656)] H (bv
  (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 have F:aN (bY bN b) _:=cg (fun _ _=>by
   rw[ak,es.2.1]
   simp only[aO,ar,aP,aA];ring1)
  (cR ![1,0,528,4096,aj b 43344 85584] (zB (zB (A (-5/16) c) (A (5/4) E)) (A (1/16) l)) (bv
   (by
      cases b<;>
       (dsimp only[aj,aB,aH,bh,bi,bj];norm_num1;trivial))))
 have G:=dF ![1,40,aj b 680 760,aj b 6240 9120,aj b 31480 77560] D w3
  (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 have o:=dG ![1,0,960,0,aj b 246720 354240] mp (bv (by
      cases b<;>
       (dsimp only[aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial)))
 refine⟨?_,?_,?_,?_⟩
 · exact cg (fun _ _=>by simp only[ak,aP];ring1) (dF _ w3 c
   (bv (by
      cases b<;>
       (dsimp only[cT,aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
 · exact cg (fun _ _=>by simp only[ak,ar,aP];ring1) (dF _ G mp
   (bv (by
      cases b<;>
       (dsimp only[cT,aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
 · exact cg (fun _ _=>by simp only[ak,ar,aP]) (dF _ w3 F
   (bv (by
      cases b<;>
       (dsimp only[cT,aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
 · exact cg (fun _ _=>by simp only[bY,ak,ar,aP]) (dF _ m1 o
   (bv (by
      cases b<;>
       (dsimp only[cT,aj,bp,aB,aH,bh,bi,bj];norm_num1;trivial))))
private noncomputable def em (k : ℕ) : Finset (bQ) :=
 (Icc (0:ℤ) k ×ˢ (Icc (-(k:ℤ)) k ×ˢ Icc (0:ℤ) k)).filter fun t=>t.1+t.2.2=k
private lemma dl {k : ℕ} {x y z : ℤ} : (x,y,z)∈em k↔0 ≤ x∧x ≤ k ∧ -(k:ℤ) ≤ y∧y ≤ k ∧
 0 ≤ z∧z ≤ k∧x+z=k := by
 simp only[em,mem_filter,mem_product,mem_Icc,and_assoc]
private lemma iV {n : ℕ} {M : cJ n} (c : aR M) : Summable fun p:(Fin n -> ℤ) × (Fin n -> ℤ) =>
 aa (-(B/2)*(((dotProduct p.1 (M.mulVec p.1)+dotProduct p.2 (M.mulVec p.2):ℤ):ℝ)-10))
 := by
 obtain⟨o,A,h⟩:=et c.2.1;let l (v:Fin n->ℤ):=aa (-(B/2*o)*∑ i,(v i:ℝ)^2)
 have q:Summable l:=by simpa[l] using eB n (mul_pos (half_pos pi_pos) A) 0
 have r:∀ u:Fin n->ℤ,((dotProduct u (M.mulVec u):ℤ):ℝ)=dotProduct (fun i=>(u i:ℝ)) ((M.map
   (Int.cast:ℤ->ℝ)).mulVec fun i=>(u i:ℝ)) :=
  fun _=>by simp only[dotProduct,Matrix.mulVec,Matrix.map_apply,Int.cast_sum,cast_mul]
 refine of_nonneg_of_le (fun _=>aI _) (fun p=>?_) (((q.mul_of_nonneg q (fun _=>aI _) (fun _=>aI
  _)).mul_left (aa (5*B))))
 dsimp only[l,aa];rw[<-bJ,<-bJ];refine bq ?_;rw[cast_add,r p.1,r p.2]
 linarith only[aE (add_le_add (h fun i=>p.1 i) (h fun i=>p.2 i)) (half_pos pi_pos).le]
private lemma iW {n : ℕ} {M : cJ n} (c : aR M) (b : Bool) : aN (fun y=>aw M (cm b
 y)) fun k=>∑ t∈em k.1,(if b then (-1:ℂ)^t.2.1 else 1)*genus2RepCount M t.1 t.2.1 t.2.2
 := by
 let r (p:(Fin n->ℤ)×(Fin n->ℤ)):ℤ:=dotProduct p.1 (M.mulVec p.1)+dotProduct p.2 (M.mulVec p.2)
 let v (t:bQ):=(cO c t.1 t.2.1 t.2.2).1.toFinset
 let l:=univ.biUnion fun k:Fin 5=>(em k.1).biUnion v
 have P:∀ p,p∈l↔r p≤4:=fun p=>by
  have q:=(cO c _ _ _).2 (@Nat.card_pos _ ⟨⟨p,rfl,rfl,rfl⟩⟩ (cO c _ _ _).1).ne'
  simp only[l,v,mem_biUnion,mem_univ,true_and,da];refine⟨fun⟨k,⟨x,_,z⟩,ht,e1,_,e3⟩=>?_,fun ab=>?_⟩
  · have:=(dl.mp ht).2.2.2.2.2.2;have:=k.2
    change _=x at e1;change _=z at e3;dsimp only[r];omega
  · set k:=(r p).toNat
    have J:(k:ℤ)=r p:=toNat_of_nonneg (add_nonneg q.1 q.2.1)
    have hb:=abs_le_of_sq_le_sq' (a:=dotProduct p.1 (M.mulVec p.2)) (b:=k)
     (by dsimp only[r] at J;nlinarith only[J,q.1,q.2.1,q.2.2,mul_nonneg q.1 q.2.1])
     (cast_nonneg k)
    have:=q.1;have:=q.2.1;dsimp only[r] at J ab
    exact⟨⟨k,by omega⟩,_,(dl (k:=k)).mpr ⟨q.1,by omega,hb.1,hb.2,q.2.1,by
     omega,
     J.symm⟩,rfl,rfl,rfl⟩
 let H (y:ℝ) (p:(Fin n→ℤ)×(Fin n→ℤ)) :=(if b then (-1:ℂ)^dotProduct p.1 (M.mulVec p.2) else 1)*aq
  (-(B:ℂ)*y*r p)
 have o:∀ y p,bH M 0 0 0 0 (cm b y) p=H y p:=fun y p=>by
  have A:=(fb c.1).2.2.2.2.2;have hz:bk (0:Fin n->Fin 2)=0:=fu _
  let N:ℂ:=(dotProduct p.1 (M.mulVec p.1):ℤ);let D:ℂ:=(dotProduct p.2 (M.mulVec p.2):ℤ)
  have hc:(B:ℂ)*O*(N*(O*y)+D*(O*y)) = -(B:ℂ)*y*(N+D):=by
   dsimp only[O];linear_combination (B:ℂ)*y*(N+D)*I_sq
  dsimp only[cm,bH,H,r,N,D]
  simp only[hz,Pi.zero_apply,add_zero,show ∀ u:Fin n→ℤ,aL M (fun i=>(u i:ℂ))=_ from fun u=>A u u,A,
   show ∀ u,ax M u 0=0 from fun _=>by simp[ax],mul_zero,cast_add]
  cases b<;>simp only[↓reduceIte,false_eq_true,one_mul,mul_zero,add_zero,aq]
  · exact Y Complex.exp hc
  · rw[<-exp_pi_mul_I,<-exp_int_mul,<-exp_add];exact Y Complex.exp (by linear_combination hc)
 have Q:∀ y:ℝ,(∑ p∈l,H y p)=∑ k:Fin 5,(∑ t∈em k.1,(if b then (-1:ℂ)^t.2.1 else
   1)*genus2RepCount M t.1 t.2.1 t.2.2) *(aa (-B*y):ℂ)^k.1:=fun y=>by
  rw[sum_biUnion fun _ _ _ _ h=>disjoint_left.mpr fun _ a1 a2=>h<|by
   simp only[v,mem_biUnion,da] at a1 a2
   rcases a1 with⟨⟨x1,_,z1⟩,s1,e1,-,e3⟩;rcases a2 with⟨⟨x2,_,z2⟩,s2,f1,-,f3⟩
   have:=(dl.mp s1).2.2.2.2.2.2;have:=(dl.mp s2).2.2.2.2.2.2
   change _=x1 at e1;change _=z1 at e3;change _=x2 at f1;change _=z2 at f3
   exact Fin.ext (by omega)]
  refine ag rfl fun k _=>?_
  rw[sum_biUnion fun _ _ _ _ h=>disjoint_left.mpr fun _ a1 a2=>h<|by
    rcases (da _).mp a1 with⟨e1,e2,e3⟩;rcases (da _).mp a2 with⟨f1,f2,f3⟩
    exact bg (e1.symm.trans f1) (bg (e2.symm.trans f2) (e3.symm.trans f3)),
   sum_mul]
  refine ag rfl fun t ht=>?_
  rw[ag rfl fun p hp=>show H y p =(if b then (-1:ℂ)^t.2.1 else 1)*(aa (-B*y):ℂ)^k.1 by
    rcases (da _).mp hp with⟨e1,e2,e3⟩
    dsimp only[H,r,aq,aa];rw[e1,e2,e3,(ck ht).2,ofReal_exp,<-exp_nat_mul];congr
     2;push_cast;ring1,
   sum_const,nsmul_eq_mul,show((v t).card:ℂ)=genus2RepCount M t.1 t.2.1 t.2.2 by
    simp only[v,genus2RepCount,Nat.cast_inj]
    exact(Set.ncard_eq_toFinset_card _ _).symm.trans (Nat.card_coe_set_eq _).symm];ring1
 refine⟨∑' p,aa (-(B/2)*((r p:ℝ)-10)),tsum_nonneg fun _=>aI _,fun y hy=>?_⟩
 have hs:=(dU c 0 0 0 0 ((f9 b).1 y hy)).congr (o y)
 dsimp only;rw[d_,dd,aC (o y),<-hs.sum_add_tsum_compl (s:=l),Q y,add_sub_cancel_left]
 refine f8 l hs (iV c) (fun _=>aI _) (aI _) fun p=>?_
 have h5:(5:ℝ)≤r p.1:=by exact_mod_cast show 5≤r p.1 by have:=mt (P p.1).mpr p.2;omega
 rw[norm_mul,show ‖if b then (-1:ℂ)^dotProduct p.1.1 (M.mulVec p.1.2) else 1‖=1 by
   cases b<;>[exact norm_one;simp only[↓reduceIte,norm_zpow,norm_neg,norm_one,one_zpow]],
   one_mul,norm_exp,<-bJ,
  show(-(B:ℂ)*y*r p.1).re = -B*y*r p.1 by simp]
 exact bq (by
  linarith[cw (show -y*r p.1 ≤ -5*y-((r p.1:ℝ)-10)/2 by
    linarith only[ah (sub_nonneg.mpr hy) (sub_nonneg.mpr h5),hy,h5]) pi_pos.le])
private lemma iX {P18 : U} (D : ∀ J, af J -> aw gramA17A1 J = ak P18 J) : P18 ∉
 span ℂ ({ac^9,ac^5*an,ac^3*bN,ac*an^2} : Set U) := by
 rcases fc with⟨H,G,_,R⟩;have hA:=dq.2.2.2.1.1;rcases io with⟨r0,r1,r2,_,E⟩
 let v (t:bQ):=genus2RepCount gramA17A1 t.1 t.2.1 t.2.2
 have F:∀ u,dotProduct u (gramA17A1.mulVec u)≠1:=fun u hu=>by
  have:0<genus2RepCount gramA17A1 1 0 0 := @Nat.card_pos _ ⟨⟨(u,0),hu,
    by simp only[Matrix.mulVec_zero,dotProduct_zero],
    by simp only[zero_dotProduct]⟩⟩ (cO hA 1
   0 0).1
  omega
 have q:∀ b c,v (1,b,c)=0∧v (c,b,1)=0:=fun _ _ =>⟨@Nat.card_of_isEmpty _ ⟨fun⟨p,h,_,_⟩=>F p.1
  h⟩,@Nat.card_of_isEmpty _ ⟨fun⟨p,_,_,h⟩=>F p.2 h⟩⟩
 have r:∀ a b c:ℤ,(a=0∨c=0)->b≠0->v (a,b,c)=0:=fun a b c h hb=>ds fun hn=>by
   have hp:=(cO hA a b c).2 hn
   rcases h with rfl | rfl<;>nlinarith only[hp.2.2,sq_pos_of_ne_zero hb]
 let l (b:Bool) (k:Fin 5) :=∑ t∈em k.1,(if b then (-1:ℂ)^t.2.1 else 1)*v t
 have o:v (0,0,2)=v (2,0,0):=Nat.card_congr <|Equiv.subtypeEquiv (prodComm _ _) fun p=>by
   have:dotProduct p.2 (gramA17A1.mulVec p.1)=dotProduct p.1 (gramA17A1.mulVec p.2):=by
    rw[dotProduct_mulVec,dotProduct_comm,<-mulVec_transpose,hA.1.eq]
   dsimp only[Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap];rw[this]
   exact⟨fun⟨a,b,c⟩=>⟨c,b,a⟩,fun⟨a,b,c⟩=>⟨c,b,a⟩⟩
 have A:v (2,-1,2)=v (2,1,2):=Nat.card_congr <|Equiv.subtypeEquiv ⟨fun p=>(p.1,-p.2),fun p=>(p.1,
  -p.2),fun⟨_,_⟩=>by simp,fun⟨_,_⟩=>by simp⟩ fun _=>by
   simp only[coe_fn_mk,Matrix.mulVec_neg,dotProduct_neg,neg_dotProduct,neg_neg]
   exact⟨fun⟨a,b,c⟩=>⟨a,by omega,c⟩,fun⟨a,b,c⟩=>⟨a,by omega,c⟩⟩
 have c0:∀ b,l b 0=1:=fun b=>by
  dsimp only[l,val_zero];rw[show em 0={(0,0,0)} by ext⟨_,_,_⟩;simp[dl];omega];simp[v,r0]
 have c1:∀ b,l b 1=0:=fun _=>sum_eq_zero fun⟨x,_,z⟩ h=>by
  have:=dl.mp h
  rcases (by omega:x=1∨z=1) with rfl | rfl<;>
    simp only[(q _ _).1,(q _ _).2,Nat.cast_zero,mul_zero]
 have c2:∀ b,l b 2=616:=fun b=>by
  dsimp only[l];rw[show(2:Fin 5).1=2 from rfl,<-sum_subset (s₁ := ({(2,0,0),(0,0,2)} : Finset _))
    (by
     intro t ht;simp only[mem_insert,mem_singleton] at ht
     rcases ht with rfl | rfl<;>(rw[dl];norm_num))
    fun⟨x,y,z⟩ h hn=>by
     have:=dl.mp h;simp only[mem_insert,mem_singleton,not_or] at hn
     rcases (by omega:x=0∨x=1∨z=0) with rfl | rfl | rfl
     · simp[r 0 y z (Or.inl rfl) fun e=>hn.2 (by subst e;congr 2;omega)]
     · simp[(q y z).1]
     · simp[r x y 0 (Or.inr rfl) fun e=>hn.1 (by subst e;congr 2;omega)]]
  simp[v,o,r2];norm_num
 have P:l true 3=l false 3:=ag rfl fun⟨x,y,z⟩ h=>by
  have:=dl.mp h;by_cases hy:y=0
  · simp[hy]
  · rcases (by omega:x=0∨x=1∨z=0∨z=1) with rfl | rfl | rfl | rfl <;>
     simp[r _ _ _ (Or.inl rfl) hy,r _ _ _ (Or.inr rfl) hy,(q _ _).1,(q _ _).2]
 have Q:l true 4=l false 4-39168:=by
  suffices h:l false 4-l true 4=39168 by linear_combination -h
  dsimp only[l];simp only[show(4:Fin 5).1=4 from rfl,<-sum_sub_distrib,<-sub_mul,↓reduceIte,
   false_eq_true]
  rw[<-sum_subset (s₁ := ({(2,1,2),(2,-1,2)} : Finset _))
   (by
     intro t ht;simp only[mem_insert,mem_singleton] at ht
     rcases ht with rfl | rfl<;>(rw[dl];norm_num))
   fun⟨x,y,z⟩ h hn=>by
    have:=dl.mp h;simp only[mem_insert,mem_singleton,not_or] at hn;by_cases he:Even y
    · rcases he with⟨m,rfl⟩
      simp[show(-1:ℂ)^(m+m)=1 by rw[<-two_mul,zpow_mul];norm_num1;exact one_zpow m]
    have hy:y≠0:=fun e=>he (e▸Even.zero);rcases (by omega:x=0∨x=1∨(x=2∧z=2)∨z=0∨z=1) with
     rfl | rfl | ⟨rfl,rfl⟩ | rfl | rfl
    · simp[r 0 y z (Or.inl rfl) hy]
    · simp[(q y z).1]
    · by_cases h4:y^2≤4
      · have:=abs_le_of_sq_le_sq' h4 (by omega:(0:ℤ)≤2)
        rcases (by omega:y = -2∨y = -1∨y=0∨y=1∨y=2) with
         rfl | rfl | rfl | rfl | rfl
        · exact(he ⟨-1,by omega⟩).elim
        · exact(hn.2 rfl).elim
        · exact(hy rfl).elim
        · exact(hn.1 rfl).elim
        · exact(he ⟨1,by omega⟩).elim
      · simp[show v (2,y,2)=0 from ds fun n=>h4 (by simpa using ((cO hA 2 y 2).2 n).2.2)]
    · simp[r x y 0 (Or.inr rfl) hy]
    · simp only[(q y x).2,Nat.cast_zero,mul_zero],
     sum_pair fun e=>by have:=(Prod.mk.inj (Prod.mk.inj e).2).1;omega]
  simp[A,v,E];norm_num
 intro hmem;let zB:Fin 4->U:=![ac^9,ac^5*an,ac^3*bN,ac*an^2]
 rw[show({ac^9,ac^5*an,ac^3*bN,ac*an^2} : Set U)=Set.range zB by
   ext z;simp only[zB,Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range,Fin.exists_fin_succ,
    isValue,aB,Matrix.cons_val_succ,IsEmpty.exists_iff,or_false]
   exact⟨fun h=>by
     rcases h with rfl|rfl|rfl|rfl
     exacts[Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))],
    fun h=>by
     rcases h with rfl|rfl|rfl|rfl
     exacts[Or.inl rfl,Or.inr (Or.inl rfl),Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl))]⟩,
  mem_span_range_iff_exists_fun ℂ] at hmem
 rcases hmem with⟨c,hc⟩
 have heq:∀ b:Bool,(fun k=>c 0*cT b 0 k+c 1*cT b 1 k+c 2*cT b 2 k+c 3*cT b 3 k)=![1,0,616,l
   false 3,if b then l false 4-39168 else l false 4]:=fun b=>by
  rcases iU b with⟨m0,m1,m2,T⟩
  refine R (H (H (H (G (c 0) m0) (G (c 1) m1)) (G (c 2) m2)) (G (c 3) T)) (cg (fun y hy=>by
    rw[D _ ((f9 b).1 y hy),<-hc,ak,Fin.sum_univ_four]
    simp[zB,smul_eq_C_mul])
   (cR _ (iW hA b) fun k=>by
    match k with
    | 0=>exact c0 b | 1=>exact c1 b | 2=>exact c2 b
    | 3=>cases b;exacts[rfl,P] | 4=>cases b;exacts[rfl,Q]))
 have K:=congrFun (heq false) 0;have e1:=congrFun (heq false) 1
 have e2:=congrFun (heq false) 2;have L:=congrFun (heq false) 3
 have M:=congrFun (heq true) 3;have N:=congrFun (heq false) 4;have zO:=congrFun (heq true) 4
 simp only[cT,aj,aB,aH,bh,bi,bj,↓reduceIte,Bool.false_eq_true] at K e1 e2 L M N zO
 exact(by norm_num1:(19456:ℂ)≠0) (by linear_combination 54720*K+376*e1-184*e2+7*(L-M)+(N-zO))
private lemma iY {n : ℕ} {ι : Type} [Fintype ι] (G : ι -> cJ n) (q : ∀ i, aR (G i)) (c : ι -> ℂ)
  (h0 : ∀ Ω, af Ω -> ∑ i, c i * aw (G i) Ω = 0) (s : bQ) :
  ∑ i, c i * (cl (G i) s : ℂ) = 0 := by
 let D (x:Fin 3->ℝ):ℂ:=aq (-2*B*O*(s.1*x 0+s.2.1*x 1+s.2.2*x 2))
 let W (x:Fin 3->ℝ):ao:=(2*x 0+O,x 1,2*x 2+O)
 have v:bl W:=let r (i:Fin 3):bl fun x:Fin 3->ℝ=>(x i:ℂ):=bM.comp (continuous_apply i)
  ((((av (y:=(2:ℂ))).mul (r 0)).add av).prodMk
   ((r 1).prodMk ((((av (y:=(2:ℂ))).mul (r 2)).add av))))
 have P:bl D:=
  let r (c:ℂ) (i:Fin 3):bl fun x:Fin 3->ℝ=>c*(x i:ℂ):=av.mul (bM.comp (continuous_apply i))
  cV.comp (av.mul (((r _ 0).add (r _ 1)).add (r _ 2)))
 let l:Set (Fin 3->ℝ):=Set.univ.pi fun _=>Ioc (0:ℝ) 1
 have K:MeasurableSet l:=MeasurableSet.univ_pi fun _=>measurableSet_Ioc
 have F:∀ M:cJ n,aR M ->(∫ x in l,aw M (W x)*D x) =(aa (-B*(s.1+s.2.2)):ℂ)*cl M s:=fun
   M hM=>by
  let g (p:(Fin n->ℤ)×(Fin n->ℤ)) (x:Fin 3->ℝ):ℂ:=bH M 0 0 0 0 (W x) p*D x
  let Z0:ao:=(O,0,O);have Q:=(dU hM 0 0 0 0 (Z:=Z0) fU).norm
  let A (p:(Fin n->ℤ)×(Fin n->ℤ)):Fin 3->ℤ:=![dotProduct p.1 (M.mulVec p.1)-s.1,dotProduct p.1
   (M.mulVec p.2)-s.2.1,dotProduct p.2 (M.mulVec p.2)-s.2.2]
  have zB:∀ p x,g p x=(aa (-B*(dotProduct p.1 (M.mulVec p.1) +dotProduct p.2 (M.mulVec p.2))):ℂ)
    *∏ j:Fin 3,aq (2*B*O*A p j*x j):=fun p x=>by
   have J:=(fb hM.1).2.2.2.2.2;have hz:bk (0:Fin n->Fin 2)=0:=fu _;dsimp only[g,D,W,bH,aq,aa,B,O]
   simp only[hz,Pi.zero_apply,add_zero,show ∀ u:Fin n->ℤ,aL M (fun i=>(u i:ℂ))=_ from fun u=>J u
    u,J,show ∀ u,ax M u 0=0 from fun _=>by simp[ax],mul_zero,prod_univ_three,A,aB,
    aH,Matrix.cons_val,ofReal_exp,<-exp_add]
   congr 1;push_cast;linear_combination (Real.pi:ℂ) *(((dotProduct p.1 (M.mulVec
    p.1):ℤ):ℂ)+(dotProduct p.2 (M.mulVec p.2):ℤ)) *I_sq
  have ab:∀ p x,‖g p x‖=‖bH M 0 0 0 0 Z0 p‖ := fun p x=>by
   have h1:∀ j,‖aq (2*B*O*A p j*x j)‖=1:=fun j=>by
    simpa[aq,aW,mul_comm,df] using Complex.norm_exp_ofReal_mul_I (2*B*A p j*x j)
   have h0:=zB p 0
   simp only[g,W,D,Pi.zero_apply,ofReal_zero,mul_zero,zero_add,add_zero,aq,exp_zero,
    mul_one,prod_univ_three] at h0
   rw[zB,h0,norm_mul,norm_prod,prod_eq_one fun j _=>h1 j,mul_one]
  have L:∀ p,IntegrableOn (g p) l:=fun p =>
   ((((fM 0 0 0 0 v p).mul P).continuousOn).integrableOn_compact
    (isCompact_univ_pi fun _=>isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _=>Set.Ioc_subset_Icc_self)
  have am:(∑' p,∫⁻ x in l,‖g p x‖ₑ) ≠ ⊤ := by
   have N:volume l=1:=by dsimp only[l];rw[volume_pi_pi];simp[Real.volume_Ioc]
   rw[aC fun p=>by
     rw[lintegral_congr fun x=>by rw[<-ofReal_norm,ab],
      lintegral_const,Measure.restrict_apply_univ,N,mul_one],
    <-ENNReal.ofReal_tsum_of_nonneg (fun _=>aU _) Q]
   exact ENNReal.ofReal_ne_top
  have zO:(∫ x in l,aw M (W x)*D x)=∑' p,∫ x in l,g p x:=by
   simp_rw[d_,dd,<-tsum_mul_right];exact integral_tsum (fun p=>(L p).aestronglyMeasurable) am
  have a0:∀ p,(∫ x in l,g p x)=if dotProduct p.1 (M.mulVec p.1)=s.1∧dotProduct p.1 (M.mulVec
    p.2)=s.2.1 ∧dotProduct p.2 (M.mulVec p.2)=s.2.2 then (aa (-B*(s.1+s.2.2)):ℂ) else 0 :=
   fun p=>by
    simp_rw[zB p];rw[MeasureTheory.integral_const_mul,show(∫ x in l,∏ j:Fin 3,aq (2*B*O*A p j*x
     j)) =∏ j:Fin 3,∫ u in 0..1,aq (2*B*O*A p j*u) by
      have:=integral_fintype_prod_volume_eq_prod (ι:=Fin 3) (E:=fun _=>ℝ) fun j u=>(Ioc (0:ℝ)
       1).indicator (fun t=>aq (2*B*O*A p j*t)) u
      simp only[MeasureTheory.integral_indicator measurableSet_Ioc,←
       intervalIntegral.integral_of_le zero_le_one] at this
      rw[<-this,<-MeasureTheory.integral_indicator K];congr 1;ext x;by_cases hx:x∈l
      · simp[hx,show ∀ j,x j∈Ioc (0:ℝ) 1 from fun j=>hx j trivial]
      · rw[Set.indicator_of_notMem hx];rcases (by simpa[l] using hx:∃ j,x j∉Ioc (0:ℝ) 1) with⟨j,hj⟩
        exact(prod_eq_zero (mem_univ j) (Set.indicator_of_notMem hj _)).symm,
     prod_univ_three,fy,fy,fy]
    simp only[A,aB,aH,Matrix.cons_val,sub_eq_zero]
    by_cases p1:dotProduct p.1 (M.mulVec p.1)=s.1
    · by_cases p2:dotProduct p.1 (M.mulVec p.2)=s.2.1
      · by_cases p3:dotProduct p.2 (M.mulVec p.2)=s.2.2
        · rw[ai p1,ai p2,ai p3,ai ⟨p1,p2,p3⟩,mul_one,mul_one,mul_one,p1,p3]
        · rw[ad p3,ad (fun h:_∧_∧_=>p3 h.2.2),mul_zero,mul_zero]
      · rw[ad p2,ad (fun h:_∧_∧_=>p2 h.2.1),mul_zero,zero_mul,mul_zero]
    · rw[ad p1,ad (fun h:_∧_∧_=>p1 h.1),zero_mul,zero_mul,mul_zero]
  have o:=(cO hM s.1 s.2.1 s.2.2).1
  rw[zO,aC a0,tsum_eq_sum (s:=o.toFinset) fun p hp=>ad (fun h:_∧_∧_=>hp (o.mem_toFinset.mpr h)),
   ag rfl fun p hp=> ai (show _∧_∧_ from o.mem_toFinset.mp hp)]
  rw[sum_const,nsmul_eq_mul,mul_comm];congr 1
  simp only[genus2Theta,genus2RepCount,Rat.cast_natCast,Nat.cast_inj]
  exact(Set.ncard_eq_toFinset_card _ o).symm.trans (Nat.card_coe_set_eq _).symm
 have H:(∑ i,c i*((aa (-B*(s.1+s.2.2)):ℂ)*cl (G i) s))=0:=by
  simp_rw[<-F _ (q _),<-MeasureTheory.integral_const_mul]
  have hW:∀ x,af (W x):=fun x=>by
    simpa only[W,Complex.ofReal_mul,Complex.ofReal_ofNat] using eE (2*x 0) (x 1) (2*x 2)
  rw[<-MeasureTheory.integral_finsetSum _ fun i _=>by
   exact(((av.mul (((fw (ed (q i)) fun _ hd=>by
    simpa[<-d_] using fN (q i) 0 0 0 0 hd).comp_continuous
     v hW).mul P)).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _=>isCompact_Icc)).mono_set
    (Set.pi_mono fun _ _=>Set.Ioc_subset_Icc_self))]
  simp_rw[<-aW,<-sum_mul,h0 _ (hW _),zero_mul,MeasureTheory.integral_zero]
 refine mul_left_cancel₀ (cD (exp_pos (-B*(s.1+s.2.2))).ne') ?_
 rw[mul_zero,mul_sum,<-H];exact ag rfl fun _ _=>by ring1
private lemma cU (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (c : t ∈ br n) : aR (cp n t) ∧
  ∀ P18 : U, (∀
 o,af o -> aw gramA17A1 o=ak P18 o) -> ∀ o,af o -> aw (cp n t) o =
 aw gramZ o^(n % 2)*ak (ac^(n/2-(9*t.1+4*t.2.1+6*t.2.2.1+12 *
 t.2.2.2))*an^t.2.1*bN^t.2.2.1*P18^t.1*bs^t.2.2.2) o := by
 have h:=(bm.mp c).2;rcases dq with⟨⟨hZ,_⟩,⟨hE8,_⟩,⟨hD12,_⟩,⟨hA,_⟩,⟨hD24,_⟩⟩
 set r:=n-(18*t.1+8*t.2.1+12*t.2.2.1+24*t.2.2.2);have A:=bt hZ r;have q:=cE A (bt hA t.1)
 have v:=cE q (bt hE8 t.2.1);have H:=cE v (bt hD12 t.2.2.1)
 refine⟨by
  simp only[cp,dif_pos h];exact(cX _ _).1 (cE H (bt hD24 t.2.2.2)),
  fun P18 M o l=>?_⟩
 have J:r=2*(n/2-(9*t.1+4*t.2.1+6*t.2.2.1+12*t.2.2.2))+n%2:=by omega
 change aw (dite _ _ _) _=_
 rw[dif_pos h,dV,de H (bt hD24 _) l,de v (bt hD12 _)
  l,
  de q (bt hE8 _) l,
  de A (bt hA _) l,
  ee hZ r l,ee hA _ l,ee hE8 _ l,
  ee hD12 _ l,ee hD24 _ l,M o l,
  gm,fS 4 (by omega) ⟨2,rfl⟩ l,es.1,
  gn,fS 6 (by omega) ⟨3,rfl⟩ l,
  go,fS 12 (by omega) ⟨6,rfl⟩ l,
  J,pow_add,pow_mul,eD l]
 simp only[ak,ar,aP,bN,bs];ring1
private lemma eK (n : ℕ) : LinearIndependent ℚ (fun t : br n => cl (cp n t.1)) ∧
  span ℚ
 (Set.range fun t:br n=>cl (cp n t.1))=cA n := by
 rcases eI (m:=9) dq.2.2.2.1.1 with⟨P18,N,A⟩;have K:=ib P18 N (iX A) (n/2)
 obtain⟨R,zO⟩:=(Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr
  Rat.cast_injective)
 have J:∀ q:ℚ,R (q:ℂ)=q:=fun q=>congrFun (Y DFunLike.coe zO) q;set m:=n/2
 have r:br n=br (2*m):=by ext t;simp only[bm];omega
 let v (t:br n):U:=ac^(m-(9*t.1.1+4*t.1.2.1+6*t.1.2.2.1+12*t.1.2.2.2))
  *an^t.1.2.1*bN^t.1.2.2.1*P18^t.1.1*bs^t.1.2.2.2
 have E:(Set.image (fun t:ℕ×ℕ×ℕ×ℕ=>ac^(m-(9*t.1+4*t.2.1+6*t.2.2.1+12*t.2.2.2))
   *an^t.2.1*bN^t.2.2.1*P18^t.1*bs^t.2.2.2)
   (br (2*m):Set _))=Set.range v:=by
  ext q;exact⟨fun⟨t,ht,e⟩=>⟨⟨t,r.symm▸ht⟩,e⟩,fun⟨⟨t,ht⟩,e⟩=>⟨t,r▸ht,e⟩⟩
 rw[E] at K;have ab:∀ t,v t∈bf (2*m):=fun t=>K▸subset_span ⟨t,rfl⟩
 have F:LinearIndependent ℂ fun t=>(⟨v t,ab t⟩:bf (2*m)):=by
  have:=(gh m).1
  have am:=(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f:=Fintype.linearCombination
   ℂ fun t=>(⟨v t,ab t⟩:bf (2*m)))
   (by
    rw[finrank_fintype_fun_eq_card,card_coe,r,(gh m).2,
    dt])).mpr fun⟨P,hP⟩=>by
   rcases (mem_span_range_iff_exists_fun ℂ).mp (K.symm▸hP) with⟨a,ha⟩
   exact⟨a,cf (by
    simpa[Fintype.linearCombination_apply,Submodule.coe_sum]
    using ha)⟩
  exact Fintype.linearIndependent_iff.mpr fun c hc=>congrFun (am
   (by simpa[Fintype.linearCombination_apply] using hc))
 have L:∃ zB,af zB∧aw gramZ zB^(n%2)≠0:=by
  by_contra h;exact ei<|dy cM.1 fun o l=>by
    have hz:aw gramZ o^(n%2)=0:=ds fun e=>h ⟨o,l,e⟩
    have:n%2=1:=by by_cases h0:n%2=0<;>[simp[h0] at hz;omega]
    rw[this,pow_one] at hz;rw[<-eD l,hz,sq,mul_zero]
 rcases L with⟨zB,H,Q⟩;refine⟨Fintype.linearIndependent_iff.mpr fun c hc=>?_,le_antisymm ?_ ?_⟩
 · have M:(∑ t,(c t:ℂ)•v t)=0:=dy (dn _ _ fun t _=>smul_eq_C_mul (v t) (c t:ℂ)▸bU
    (ab t).1)
    (fO (D:=fun W=>aw gramZ W^(n%2)) (fun W V
     hW=>(ed dq.1.1 W V hW).pow _)
     (eh _) H Q fun o l=>by
      have h0:=(fQ univ (fun _:br n=>n)
       (fun t=>cp n t.1) (fun t
       _=>(cU n t.1 t.2).1) c).mp hc o l
      rw[<-h0,map_sum,mul_sum];refine ag rfl fun t _=>?_
      rw[(cU n t.1 t.2).2 P18 A o l,smul_eq_C_mul,map_mul,eval_C];dsimp only[ak,c6,v];ring1)
   have a0:=Fintype.linearIndependent_iff.mp F (fun t=>(c t:ℂ)) (cf
    (by simpa[Submodule.coe_sum] using M))
   exact fun t=>by exact_mod_cast a0 t
 · rw[span_le];rintro _ ⟨t,rfl⟩;exact subset_span ⟨_,(cU n t.1 t.2).1,rfl⟩
 · change span ℚ _≤_;rw[span_le];rintro _ ⟨G,hG,rfl⟩
   have ⟨P,hP,hGe⟩:∃ P∈bf (2*m),∀ o,af o->aw G o=aw gramZ
     o^(n%2)*ak P o:=by
    by_cases he:n%2=0
    · have hn:n=2*m:=by
       omega
      rcases eI ((cX hn G).1 hG) with⟨P,hP,hE⟩;exact⟨P,hP,fun o l=>by simpa[he,dV] using hE o l⟩
    · have hn:n=2*m+1:=by omega
      rcases iR ((cX hn G).1 hG) with⟨P,hP,hE⟩
      exact⟨P,hP,fun o l=>by
       simpa[show n%2=1 by omega,dV] using hE o l⟩
   rcases (mem_span_range_iff_exists_fun ℂ).mp (K.symm▸hP) with⟨c,hc⟩
   refine(mem_span_range_iff_exists_fun ℚ).mpr ⟨fun t=>R (c t),funext fun s=>?_⟩
   have h0:=iY (Option.elim' G fun t:br n=>cp n t.1) (Option.rec hG fun t=>(cU n t.1 t.2).1)
    (Option.elim' (-1) c) (fun o l=>by
     rw[sum_option,elim'_none,elim'_none,hGe o l,<-hc,neg_one_mul,neg_add_eq_zero]
     simp only[elim'_some,(cU n _ (Subtype.prop _)).2 P18 A o l,ak,map_sum,mul_sum,smul_eq_C_mul,
      map_mul,map_pow,eval_C,v,m]
     exact ag rfl fun _ _=>by ring1) s
   simp only[sum_option,elim'_none,elim'_some,neg_one_mul,neg_add_eq_zero] at h0
   have hp:=Y R h0.symm;rw[J,map_sum] at hp
   simpa only[Finset.sum_apply,Pi.smul_apply,ct,<-hp] using ag rfl fun t _=>by
     rw[mul_comm (c t),<-Rat.smul_def,map_smul,ct,mul_comm]
private lemma c7 (n : ℕ) : dA ℚ (cA n)∧finrank ℚ (cA n)=poincareSeq n := by
 rcases eK n with⟨h,c⟩
 exact⟨c▸FiniteDimensional.span_of_finite ℚ (Set.finite_range _),by
  rw[<-c,finrank_span_eq_card h,card_coe,dt]⟩
private lemma gF (m : ℕ) : (∃ φ : cA (2*m) ≃ₗ[ℚ] cA (2*m+1),∀ f:cA (2*m),(φ f).1 =
 genus2Conv (cl gramZ) f.1)∧cP (2*m+1)=cA (2*m+1) := by
 have c:=dq.1.1
 have Q:∀ x y,genus2Conv (cl gramZ) (x+y) =
   genus2Conv (cl gramZ) x+genus2Conv (cl gramZ) y:=fun x y =>
  funext fun t=>by
   simp only[genus2Conv,Pi.add_apply,mul_add]
   split_ifs<;>[simp only[sum_add_distrib];exact(add_zero (0:ℚ)).symm]
 have h:∀(r:ℚ) x,genus2Conv (cl gramZ) (r•x)=r•genus2Conv (cl gramZ) x:=fun r x=>funext fun
   t=>by
  simp only[genus2Conv,Pi.smul_apply,ct];split_ifs
  exacts[by simp only[mul_sum,df],(mul_zero r).symm]
 have M:∀ f∈cA (2*m),genus2Conv (cl gramZ) f∈cA (2*m+1):=fun _ hf =>
  span_induction (by
    rintro _ ⟨G,hG,rfl⟩
    exact subset_span ⟨dw (Nat.add_comm 1 _) (co gramZ G),(cX _ _).1 (cE c hG),
     (gq c hG).symm.trans (cX _ _).2.2.symm⟩)
   (by
    convert (cA (2*m+1)).zero_mem;exact funext fun _=>by
     simp only[genus2Conv,Pi.zero_apply,mul_zero,sum_const_zero,ite_self])
   (fun _ _ _ _ a b=>Q _ _▸Submodule.add_mem _ a b)
   (fun r _ _ a=>h r _▸Submodule.smul_mem _ r a) hf
 let φ:cA (2*m) →ₗ[ℚ] cA (2*m+1) :=⟨⟨fun f=>⟨genus2Conv (cl gramZ) f.1,M f.1 f.2⟩,fun _ _=>cf
  (Q _ _)⟩,fun _ _=>cf (h _ _)⟩
 have l:Function.Surjective φ:=by
  have N:cA (2*m+1)≤(LinearMap.range φ).map (cA (2*m+1)).subtype :=(eK
   (2*m+1)).2.symm.le.trans<|span_le.mpr<|by
   rintro _ ⟨t,rfl⟩
   have D:t.1∈br (2*m):=bm.mpr ⟨(bm.mp t.2).1,
     by have:=(bm.mp t.2).2;omega⟩
   rcases eI (m:=9) dq.2.2.2.1.1 with⟨P18,_,hP⟩;have u1:=(cU _ t.1 t.2).1;have v:=(cU _ t.1 D).1
   have he:cl (cp (2*m+1) t.1) =
     genus2Conv (cl gramZ) (cl (cp (2*m) t.1)):=by
    rw[<-gq c v,<-(cX (Nat.add_comm 1 (2*m)) _).2.2]
    have h0:=(fQ univ (fun _:Fin 2=>2*m+1) ![cp (2*m+1) t.1,dw
     (Nat.add_comm 1 _) (co gramZ (cp (2*m) t.1))]
     (fun i _=>by rcases bD i with rfl|rfl<;>dsimp only[aB,aH]<;>[exact u1;
      exact(cX _ _).1 (cE c v)]) ![1,-1]).mpr
     fun J o=>by
      simp[Fin.sum_univ_two,dV,de c v o,(cU (2*m+1) t.1 t.2).2 P18 hP J o,(cU (2*m) t.1 D).2
       P18 hP J o,
       show(2*m+1)%2=1 by omega,show(2*m+1)/2=m by omega]
    ext s;have:=congrFun h0 s;simp[Fin.sum_univ_two] at this;linarith
   exact⟨⟨_,subset_span ⟨_,u1,rfl⟩⟩,⟨⟨_,subset_span ⟨_,v,rfl⟩⟩,cf he.symm⟩,rfl⟩
  exact fun y=>by rcases N y.2 with⟨_,⟨x,rfl⟩,hy⟩;exact⟨x,cf hy⟩
 have:=(c7 (2*m)).1;have:=(c7 (2*m+1)).1
 refine⟨⟨LinearEquiv.ofBijective φ ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
  (by rw[(c7 (2*m)).2,(c7 (2*m+1)).2,f_])).mpr l,l⟩,fun _=>rfl⟩,
  le_antisymm (span_le.mpr<|by
    rintro _ ⟨G,hG,rfl⟩;exact subset_span ⟨G,hG.1,rfl⟩)
   (span_le.mpr ?_)⟩
 rintro _ ⟨G,hG,rfl⟩;refine subset_span ⟨G,⟨hG,?_⟩,rfl⟩;by_contra hall
 let A:Matrix (Fin (2*m+1)) (Fin (2*m+1)) ℤ:=fun i j=>if i<j then G i j else if j < i then -G i j
  else 0
 have E:A.transpose = -A:=Matrix.ext fun i j=>by
  have hs:G j i=G i j:=congrFun (congrFun hG.1 i) j;change A j i = -A i j;dsimp only[A]
  split_ifs with h1 q h3<;>omega
 have F:A.det=0:=by
  have:=Y Matrix.det E
  rw[Matrix.det_transpose,Matrix.det_neg,c9,Odd.neg_one_pow ⟨m,rfl⟩] at this;omega
 have H:A.map (castRingHom (ZMod 2))=G.map (castRingHom (ZMod 2)):=Matrix.ext fun i j=>by
   change castRingHom (ZMod 2) (A i j)=_;dsimp only[A];split_ifs with h1 q
   · rfl
   · simp[CharTwo.neg_eq]
   · obtain rfl:i=j:=le_antisymm (not_lt.mp q) (not_lt.mp h1)
     have P:Even (G i i):=ds fun hn=>hall ⟨Pi.single i 1,by
      dsimp only[dotProduct,Matrix.mulVec]
      rwa[Fintype.sum_eq_single i fun k hk=>by simp[hk],
       Fintype.sum_eq_single i fun k hk=>by simp[hk],
       Pi.single_eq_same,mul_one,one_mul]⟩
     rcases P with⟨r,hr⟩;simp[hr,CharTwo.add_self_eq_zero]
 have q:=Y Matrix.det (show(castRingHom (ZMod 2)).mapMatrix A =(castRingHom (ZMod 2)).mapMatrix G
  from H)
 rw[<-RingHom.map_det,<-RingHom.map_det,F,hG.2.2,map_zero,map_one] at q;exact zero_ne_one q
private lemma iZ {d : ℕ} {P : U} (h : P.IsHomogeneous d) (l : ∀ z2 : ℂ, 0 < z2.im -> Tendsto
   (fun c : ℝ => ((c : ℂ) ^ (1 / 2 : ℂ)) ^ d * ak P (1 + O * c, 0, z2))
   (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) (t : ℂ) : bC t P=0 := by
 have v:=fr h
 have A:∀ y:ℝ,0<y->bC (cq (O*y)/bI (O*y)) P=0:=fun y J=>by
   let z2:=O*(y:ℂ);let s:=(sqrt 2:ℂ)⁻¹
   let L:Fin 4->ℂ:=![s*bI z2,s*cq z2,s*(O*bI z2),s*(O*cq z2)]
   have Q:bl fun x:Fin 4->ℂ=>eval x P:=by
    simp only[eval_eq'];exact continuous_finsetSum _ fun _ _=>
     av.mul (continuous_finsetProd _ fun i _=>(continuous_apply i).pow _)
   have H:eval L P=0:=tendsto_nhds_unique ((Q.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr
    (iq (z2:=z2) (by simp[z2,J])))).congr' (dr fun _=>v _ _)) (l z2
    (by simp[z2,J]))
   have M:bI z2≠0:=by
    have hr:∀ m:ℤ,aq (2*B*O*((m:ℂ)^2*z2)) =(aa (-2*B*y*m^2):ℂ):=fun m=>by
     rw[ofReal_exp];congr 1;dsimp only[z2,B,O];push_cast
     linear_combination 2*(Real.pi:ℂ)*y*m^2*I_sq
    have hs:Summable fun m:ℤ=>aa (-2*B*y*m^2) :=(eA
     (mul_pos (mul_pos two_pos pi_pos) J) 0).congr fun m=>by dsimp only[aa];congr 1;ring1
    rw[bI];simp_rw[hr];rw[<-Complex.ofReal_tsum]
    exact cD ((exp_pos _).trans_le (hs.le_tsum 0 fun _ _=>aI _)).ne'
   rw[show L=(s*bI z2) • ![1,cq z2/bI z2,O,O*(cq z2/bI z2)] by
    have N:=div_mul_cancel₀ (cq z2) M
    exact funext fun
     | 0=>by change s*bI z2=s*bI z2*1;ring1
     | 1=>by change s*cq z2=s*bI z2*(cq z2/bI z2);linear_combination -s*N
     | 2=>by change s*(O*bI z2)=s*bI z2*O;ring1
     | 3=>by change s*(O*cq z2)=s*bI z2*(O*_);linear_combination -s*O*N,
    v] at H
   exact(mul_eq_zero.mp H).resolve_left (pow_ne_zero d (mul_ne_zero (inv_ne_zero
    (cD (sqrt_pos.mpr two_pos).ne')) M))
 let q:Polynomial ℂ:=aeval ![1,aX,aV O,aV O*aX] P
 have o:∀ u,q.eval u=bC u P:=fun u=>by
  have:∀ R:U,(aeval ![1,aX,aV O,aV O*aX] R).eval u
    =
    bC u R:=fun R=>by
   induction R using MvPolynomial.induction_on with
   | C r=>rw[aeval_C,Polynomial.algebraMap_eq,Polynomial.eval_C,bC,eval_C]
   | add a b ha hb=>rw[map_add,Polynomial.eval_add,ha,hb];exact (map_add _ a b).symm
   | mul_X p i hp=>
     rw[map_mul,Polynomial.eval_mul,hp,aeval_X];dsimp only[bC];rw[map_mul,eval_X];congr 1
     match i with
     | 0=>exact Polynomial.eval_one | 1=>exact Polynomial.eval_X | 2=>exact Polynomial.eval_C
     | 3=>change (aV O*aX).eval u=_
          rw[Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X];rfl
  exact this P
 rw[<-o t,q.eq_zero_of_infinite_isRoot (ir.mono
  (by rintro _ ⟨⟨y,J⟩,rfl⟩;change q.eval _=0;rw[o];exact A y J)),
  Polynomial.eval_zero]
private lemma fC : (∀ n,dA ℚ (cP n))∧∀ n,finrank ℚ (cP n)=eY n := by
 have D:∀ n,cP n≤cA n:=fun _=>span_le.mpr<|by rintro _ ⟨G,hG,rfl⟩;exact subset_span ⟨G,hG.1,rfl⟩
 have a0:∀ n,dA ℚ (cP n):=fun n =>
  have:=(c7 n).1;Submodule.finiteDimensional_of_le (D n)
 have a3:∀ n,finrank ℚ (cP n)=eY n:=fun n=>by
  rcases Nat.even_or_odd' n with⟨m,rfl | rfl⟩
  · rcases eI (m:=9) dq.2.2.2.1.1 with⟨P18,_,h4⟩
    let l (t:ℕ×ℕ×ℕ×ℕ):Bool :=(t.1 == 0) && (t.2.2.1 == 0) && (8*t.2.1+24*t.2.2.2 == 2*m)
    let ab:=(br (2*m)).filter fun t=>!l t;let q:=(br (2*m)).filter fun t=>l t
    let o:q ≃ cs (2*m) :=⟨fun t=>⟨(t.1.2.1,t.1.2.2.2),du.mpr<|by
       have:=(ck t.2).2
       simp only[l,and_eq_true,beq_iff_eq] at this;exact this.2⟩,
      fun p=>⟨(0,p.1.1,0,p.1.2),by
       simp[q,l,bm,du.mp p.2]⟩,
      fun⟨⟨_,_,_,_⟩,ht⟩=>by
       have:=(ck ht).2;simp only[l,and_eq_true,beq_iff_eq] at this
       rcases this with⟨⟨rfl,rfl⟩,-⟩;rfl,
      fun⟨⟨_,_⟩,_⟩=>rfl⟩
    have M:q.card=(cs (2*m)).card:=by simpa only[card_coe] using Fintype.card_congr o
    have T:ab.card=eY (2*m):=by
     have ht:=card_filter_add_card_filter_not (s:=br (2*m)) fun t=>l t=true
     have:(Finset.filter (fun t=>¬ l t=true) (br (2*m)))=ab:=by ext;simp[ab]
     rw[this,show Finset.filter (fun t=>l t=true) (br (2*m))=q from rfl,M,<-dt]
      at ht
     change _=poincareSeq (2*m)-(cs (2*m)).card;omega
    have a4:∀ t∈ab,cl (cp (2*m) t) ∈
      cP (2*m):=fun t ht=>by
     rcases ck ht with⟨htH,a7⟩;have hle:=(bm.mp htH).2
     have dL:∀{a b}{A:Matrix (Fin a) (Fin a) ℤ}{zB:Matrix (Fin b) (Fin b) ℤ},c8 A->aR zB ->
       c8 (co A zB):=fun⟨u,v,h⟩ w =>
      ⟨cE u w,Sum.elim v 0 ∘ ay.symm,by
       simpa[d9,Int.not_even_iff_odd,Function.comp_def] using h⟩
     have dR:∀{a b}{A:Matrix (Fin a) (Fin a) ℤ}{zB:Matrix (Fin b) (Fin b) ℤ},aR A->c8 zB ->
       c8 (co A zB):=fun u ⟨w,v,h⟩ =>
      ⟨cE u w,Sum.elim 0 v ∘ ay.symm,by
       simpa[d9,Int.not_even_iff_odd,Function.comp_def] using h⟩
     have iO:∀{a}{A:Matrix (Fin a) (Fin a) ℤ},c8 A ->∀{k},0<k->c8 (cN A k)
      | _,_,h,k+1,_=>dR (bt h.1 k) h
     rcases dq with⟨hZ,⟨E,_⟩,hD12,hA,⟨hD24,_⟩⟩;refine subset_span ⟨_,?_,rfl⟩
     simp only[cp,dif_pos hle];apply (cX _ _).2.1
     simp only[l,Bool.not_eq_true',Bool.and_eq_false_iff,beq_eq_false_iff_ne] at a7
     rcases (by omega:0<2*m-(18*t.1+8*t.2.1+12*t.2.2.1+24*t.2.2.2) ∨0<t.1∨0<t.2.2.1) with h | h |
       h
     · exact dL (dL (dL (dL (iO hZ h) (bt hA.1 _)) (bt E _)) (bt hD12.1 _)) (bt hD24 _)
     · exact dL (dL (dL (dR (bt hZ.1 _) (iO hA h)) (bt E _)) (bt hD12.1 _)) (bt hD24 _)
     · exact dL (dR (cE (cE (bt hZ.1 _) (bt hA.1 _)) (bt E _)) (iO hD12 h)) (bt hD24 _)
    have J:=((eK (2*m)).1).comp (fun t:ab=>(⟨t.1,(ck t.2).1⟩:br (2*m))) fun _ _ h=>cf
     (Subtype.mk.inj h)
    have K:LinearIndependent ℚ (fun t:ab=>(⟨cl (cp (2*m) t.1),a4 t.1 t.2⟩ :
       cP (2*m))) :=
     LinearIndependent.of_comp (cP (2*m)).subtype J
    have bd:eY (2*m) ≤ finrank ℚ (cP (2*m)):=by
     rw[<-T,<-card_coe];exact K.fintype_card_le_finrank
    let EvS:=span ℚ (Set.range fun t:q=>cl (cp (2*m) t.1))
    have zU:Disjoint (cP (2*m)) EvS:=Submodule.disjoint_def.mpr fun f h5 a9=>by
      rcases (mem_span_range_iff_exists_fun ℚ).mp a9 with⟨c,rfl⟩
      obtain⟨k,a,H,hH,a8⟩ :=
       span_induction (p:=fun g _=>∃(k:ℕ) (a:Fin k→ℚ) (H:Fin k→Matrix (Fin (2*m)) (Fin (2*m)) ℤ),(∀
         i,c8 (H i))∧g=∑ i,a i•cl (H i))
        (by rintro _ ⟨H,hH,rfl⟩;exact⟨1,fun _=>1,fun _=>H,fun _=>hH,
          by simp only[univ_unique,sum_singleton,one_smul]⟩)
        ⟨0,elim0,elim0,fun i=>i.elim0,by simp only[univ_eq_empty,sum_empty]⟩
        (fun _ _ _ _ ⟨k1,a1,H1,h1,e1⟩ ⟨k2,a2,H2,h2,e2⟩=>⟨k1+k2,Sum.elim a1 a2 ∘ ay.symm,
           Sum.elim H1 H2 ∘ ay.symm,
           fun i=>by
            dsimp only[comp_apply]
            cases ay.symm i<;>[exact h1 _;exact h2 _],
           by
            rw[e1,e2,<-ay.sum_comp,sum_sum_type]
            simp only[comp_apply,ay.symm_apply_apply,Sum.elim_inl,Sum.elim_inr]⟩)
        (fun r _ _ ⟨k1,a1,H1,h1,e1⟩=>⟨k1,(r*a1 ·),H1,h1,by rw[e1,smul_sum];simp only[mul_smul]⟩) h5
      let Q:=∑ t:q,C (c t:ℂ) *(an^t.1.2.1*bs^t.1.2.2.2)
      have V:∀ F,af F->ak Q F=∑ i,(a i:ℂ)*aw (H i) F:=fun F zO=>by
       have h0:=(fQ univ (fun _:q ⊕ Fin k=>2*m) (Sum.elim (fun
        t:q=>cp (2*m) t.1) H)
        (fun x _=>by cases x with
         | inl t=>exact(cU _ t.1 (ck t.2).1).1
         | inr i=>exact(hH i).1) (Sum.elim c (-a))).mp
        (by
         simpa only[sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,neg_smul,sum_neg_distrib,
          <-sub_eq_add_neg,sub_eq_zero] using a8) F zO
       rw[sum_sum_type] at h0;simp only[Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Rat.cast_neg,neg_mul,
        sum_neg_distrib,<-sub_eq_add_neg,sub_eq_zero] at h0
       rw[<-h0];simp only[Q,ak,eP,ar,aP,aA];refine ag rfl fun t _=>Y ((c t:ℂ) * ·) ?_
       rcases ck t.2 with⟨htH,he⟩;simp only[l,and_eq_true,beq_iff_eq] at he
       have hv:=(cU (2*m) t.1 htH).2 P18 h4 F zO
       have hz:2*m/2-(9*t.1.1+4*t.1.2.1+6*t.1.2.2.1+12*t.1.2.2.2) =0:=by omega
       rw[hz,he.1.1,he.1.2,show 2*m%2=0 by omega] at hv
       rw[hv];simp only[ak,pow_zero,ar,aP,one_mul,mul_one]
      have W:∀ u,bC u Q=0:=iZ (d:=2*m) (dn _ _ fun t _=>by
       have he:=(ck t.2).2;simp only[l,and_eq_true,beq_iff_eq] at he;refine bU ?_
       convert (cM.2.2.1.pow t.1.2.1).mul (eU.2.2.2.2.1.pow t.1.2.2.2) using
        1;omega) fun z2 am =>
       (show Tendsto (fun R:ℝ=>((R:ℂ)^(1/2:ℂ))^(2*m) *∑ i,(a i:ℂ)*aw (H i) (1+O*R,0,z2))
         (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
        simpa[mul_sum,df] using tendsto_finsetSum univ fun i _ =>(ip
         (hH i) am).const_mul (a i:ℂ)).congr'<|by
        filter_upwards [self_mem_nhdsWithin] with R (P:0<R)
        rw[V (1+O*R,0,z2) ⟨by simp[P],am,by simp[mul_pos P am]⟩,mul_sum]
      have a5:=Fintype.linearIndependent_iff.mp (ie (2*m)) (fun p=>(c (o.symm
       p):ℂ)) (funext fun u=>by
        simp only[Finset.sum_apply,Pi.smul_apply,ct,Pi.zero_apply,<-W u,Q,bC,map_sum,
         map_mul,map_pow,eval_C,<-o.sum_comp]
        refine ag rfl fun t _=>?_;have he:=(ck t.2).2;simp only[l,and_eq_true,beq_iff_eq] at he
        exact Y (fun s:q=>(c s:ℂ)*_) (cf (bg he.1.1.symm (bg rfl (bg he.1.2.symm rfl)))))
      have zY:∀ t,c t=0:=fun t=>Rat.cast_injective (by
        simpa only[Equiv.symm_apply_apply,Rat.cast_zero] using a5 (o t))
      exact sum_eq_zero fun t _=>by simp only[zY t,zero_smul]
    have N:EvS≤cA (2*m):=span_le.mpr<|by
     rintro _ ⟨t,rfl⟩;exact subset_span ⟨_,(cU _ t.1 (ck t.2).1).1,rfl⟩
    have Z:finrank ℚ EvS=(cs (2*m)).card:=by
     have L:LinearIndependent ℚ (fun t:q=>cl (cp (2*m) t.1)) :=((eK (2*m)).1).comp (fun
      t:q=>⟨t.1,(ck t.2).1⟩) fun _ _ h=>cf (Subtype.mk.inj h)
     rw[show EvS=_ from rfl,finrank_span_eq_card L,card_coe,M]
    have:=(c7 (2*m)).1
    have:dA ℚ EvS:=Submodule.finiteDimensional_of_le N
    have a6:=Submodule.finrank_sup_add_finrank_inf_eq (cP (2*m)) EvS
    have hle:=finrank_mono (sup_le (D (2*m)) N);rw[zU.eq_bot,finrank_bot,add_zero,Z] at a6
    rw[(c7 (2*m)).2] at hle
    change finrank ℚ (cP (2*m))=poincareSeq (2*m)-(cs (2*m)).card
    have:eY (2*m)=poincareSeq (2*m)-(cs (2*m)).card:=rfl;omega
  · rw[(gF m).2,(c7 _).2]
    change _=poincareSeq _-(cs _).card;rw[fd,ad (by omega),Nat.sub_zero]
 exact⟨a0,a3⟩
end

theorem oeis_a097913_five_lattice_basis (n : ℕ) :
    ∃ (idx : Finset (ℕ × ℕ × ℕ × ℕ)) (L : ℕ × ℕ × ℕ × ℕ → Matrix (Fin n) (Fin n) ℤ),
      idx.card = poincareSeq n ∧
      (∀ t ∈ idx, t.1 < 2 ∧ 18 * t.1 + 8 * t.2.1 + 12 * t.2.2.1 + 24 * t.2.2.2 ≤ n ∧
        IsUnimodularGram (L t)) ∧
      LinearIndependent ℚ (fun t : idx => genus2Theta (L t.1)) ∧
      Submodule.span ℚ (Set.range fun t : idx => genus2Theta (L t.1)) =
        thetaSpace n :=
  ⟨br n, cp n, rfl, fun t ht =>
    ⟨(bm.mp ht).1, (bm.mp ht).2, (cU n t ht).1⟩,
    (eK n).1, (eK n).2⟩

theorem oeis_a097913 :
    (∀ n : ℕ,
      FiniteDimensional ℚ (thetaSpace n) ∧
      Module.finrank ℚ (thetaSpace n) = poincareSeq n ∧
      Module.rank ℚ (thetaSpace n) = (poincareSeq n : Cardinal)) ∧
    PowerSeries.mk (fun n => (poincareSeq n : ℚ)) *
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 8) *
      (1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 24) =
      1 + PowerSeries.X ^ 18 := by
  refine ⟨fun n => ⟨(c7 n).1, (c7 n).2, ?_⟩, fE⟩
  have := (c7 n).1; rw [← Module.finrank_eq_rank ℚ, (c7 n).2]

theorem oeis_a097913_odd_rank_factorization (m : ℕ) :
    (∃ φ : thetaSpace (2 * m) ≃ₗ[ℚ] thetaSpace (2 * m + 1),
      ∀ f : thetaSpace (2 * m), (φ f).1 = genus2Conv (genus2Theta gramZ) f.1) ∧
    strictlyOddThetaSpace (2 * m + 1) = thetaSpace (2 * m + 1) := by
  exact gF m

theorem oeis_a097913_strictly_odd :
    (∀ n : ℕ,
      FiniteDimensional ℚ (strictlyOddThetaSpace n) ∧
      Module.finrank ℚ (strictlyOddThetaSpace n) = strictlyOddPoincareSeq n ∧
      Module.rank ℚ (strictlyOddThetaSpace n) = (strictlyOddPoincareSeq n : Cardinal) ∧
      strictlyOddPoincareSeq n = poincareSeq n - (if 8 ∣ n then n / 24 + 1 else 0)) ∧
    PowerSeries.mk (fun n => (strictlyOddPoincareSeq n : ℚ)) *
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 8) *
      (1 - PowerSeries.X ^ 12) * (1 - PowerSeries.X ^ 24) =
      PowerSeries.X + PowerSeries.X ^ 12 - PowerSeries.X ^ 13 + PowerSeries.X ^ 18 := by
  refine ⟨fun n => ⟨fC.1 n, fC.2 n, ?_, congrArg (poincareSeq n - ·) (fd n)⟩,?_⟩
  · have := fC.1 n; rw [← Module.finrank_eq_rank ℚ, fC.2 n]
  · rw [gJ]; ring1

end OeisA097913

theorem OMA.solution : type_of% @OMA.S_oeis_a097913.main :=
  ⟨OeisA097913.poincareSeq, fun n => (OeisA097913.oeis_a097913.1 n).2.2,
    OeisA097913.oeis_a097913.2⟩
