import OMAReductions.R_arxiv_1911_12345_R1_H2_R1_H2_R1_H3_R1_H3_R1

/-!
# Prism-Free Graphs in A are Perfectly Contractile (Maffray-Trotignon 2006, arXiv:1309.0438)

Self-contained formalization of Theorem 1.1 (`thm:main`), Theorem 1.2 (`thm:sep`), and
Corollary 1.3 (`cor:main`) of F. Maffray and N. Trotignon, J. Combin. Theory Ser. B 96 (2006),
1-19 (arXiv:1309.0438):
- Class `A`: finite graphs with no odd hole (`>= 5`), no antihole (`>= 5`), and no prism.
- `contract_specialEvenPair_inA` (`thm:sep`): contracting a special even pair preserves `A`.
- `wonderful_lemma` (`lem:w`), `lem_wp`, `lem_wh`, `lem_dp`, `lem_sgp`, `lem_sgt`, `lem_dpg`.
- `exists_specialEvenPair_inA` (`thm:main`) via `lem_abi`, `lem_pq`, `lem_antisym`, `ltA_trans`,
  and `lem_absep`.
- `prismFree_inA_even_contractile` (`cor:main`): every graph in `A` is even-contractile.
- `prism_no_true_twins` & `repGraph_prismFree`: prisms have no true twins, so `repGraph G a`
  preserves `IsInA G`.

Combiner note for `H2.R1.H{2,3}` and `H3.R1.H{2,3}`:
- `IsInA G` matches `¬ HasOddHole G ∧ ¬ HasAntihole G ∧ ¬ HasPrism G` (all `H2.R1.*` / `H3.R1.*`
  already carry `¬ HasOddHole G` and `¬ HasAntihole G`, so splitting on `HasPrism G` immediately
  closes the entire prism-free half via `OMA.Draft_2303_Kempe.quad_of_replication_kempe` +
  `ec_kempe_equiv` + `repGraph_forbid_twinFree` / `repGraph_prismFree`).
-/

-- Credit: @Deathtr0yer

namespace OMA.Draft_MT2006
open Nat (zero_lt_succ lt_succ_self mod_lt mod_eq_of_lt even_iff odd_iff add_mod_right add_mod mod_mod mod_self sub_zero sub_self zero_le not_even_iff_odd not_odd_iff_even not_odd_zero)
open Finset (mem_union_left mem_union_right mem_image_of_mem mem_univ mem_filter mem_erase mem_sdiff card_erase_of_mem singleton_nonempty card_pos card_lt_card mem_range notMem_erase erase_ssubset subset_univ card_union_of_disjoint disjoint_left card_eq_zero filter_eq_empty_iff exists_min_image exists_max_image)
open SimpleGraph (cycleGraph compl_adj)
open Matrix (cons_val_zero cons_val_succ cons_val)
open Function (Injective)
private abbrev mk {n:ℕ} (i:ℕ) (h:i < n:=by omega):Fin n:=⟨i,h⟩
private abbrev ca:=@congrArg
private abbrev x4:=@mod_eq_of_lt
private abbrev x5:=@zero_lt_succ
private abbrev x6:=@lt_succ_self
private abbrev x7:=@not_even_iff_odd
private abbrev x8:=@not_odd_iff_even
private abbrev x9:=@not_odd_zero
private abbrev u1:=@Finset.mem_singleton_self
private abbrev u2:=@singleton_nonempty
private lemma u3 {α:Type} {s:Finset α} {p:α→Prop} [DecidablePred p] {a:α} (h:a∈s.filter p):a∈s∧p a:=mem_filter.mp h
private lemma u4 {α:Type} {s:Finset α} {p:α→Prop} [DecidablePred p] {a:α} (h:a∈s∧p a):a∈s.filter p:=mem_filter.mpr h
private lemma u5 {α:Type} [DecidableEq α] {s:Finset α} {a b:α} (h:a≠b∧a∈s):a∈s.erase b:=mem_erase.mpr h
private lemma u6 {α:Type} [DecidableEq α] {s:Finset α} {a b:α} (h:a∈s.erase b):a≠b∧a∈s:=mem_erase.mp h
private abbrev u7:=@mem_image_of_mem
private abbrev u8:=@Finset.mem_of_mem_erase
private abbrev z7 {α:Type} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈s):a∈s∪t:=mem_union_left t h
private abbrev z8 {α:Type} [DecidableEq α] {s t:Finset α} {a:α} (h:a∈t):a∈s∪t:=mem_union_right s h
private abbrev Ol:=@Or.inl
private abbrev u9:=@Or.inr
private lemma z9 {n:ℕ} {a b:Fin n} (h:a=b):a.val=b.val:=ca Fin.val h
private lemma fe {n:ℕ} {a b:Fin n} (h:a.val=b.val):a=b:=Fin.ext h
private lemma ar {V:Type} {G:SimpleGraph V} {u v:V} (h:G.Adj u v):G.Reachable u v:=h.reachable
private lemma rr {V:Type} {G:SimpleGraph V} (u:V):G.Reachable u u:=SimpleGraph.Reachable.refl u
private lemma ms {α:Type} {a b:α} (h:a∈({b}:Finset α)):a=b:=Finset.mem_singleton.mp h
def IP {V:Type} (G:SimpleGraph V) (N:ℕ) (q:Fin (N+1)→V):Prop :=
 Injective q∧
 ∀ i j:Fin (N+1),G.Adj (q i) (q j)↔i.val+1=j.val∨j.val+1=i.val
def EvenPair {V:Type} (G:SimpleGraph V) (u v:V):Prop :=
 u≠v∧¬G.Adj u v∧
 ∀ (N:ℕ) (q:Fin (N+1)→V),IP G N q→
  q ⟨0,x5 N⟩=u→q ⟨N,x6 N⟩=v→Even N
open scoped Classical in
def contractGraph {V:Type} (G:SimpleGraph V) (z w:V) :
 SimpleGraph {x:V // x≠w} where
 Adj a b:=a≠b ∧
  if a.1=z then G.Adj z b.1∨G.Adj w b.1
  else if b.1=z then G.Adj a.1 z∨G.Adj a.1 w
  else G.Adj a.1 b.1
 symm:=⟨fun a b ⟨hne,h⟩=>by
  refine ⟨hne.symm,?_⟩
  by_cases ha:a.1=z<;>by_cases hb:b.1=z <;>
   simp only [ha,hb,↓reduceIte] at h ⊢<;>tauto⟩
 loopless:=⟨fun a ⟨h,_⟩=>h rfl⟩
private lemma w0 {V:Type} {G:SimpleGraph V} {z w:V}
 {a b:{x:V // x≠w}} (ha:a.1≠z) (hb:b.1≠z) :
 (contractGraph G z w).Adj a b↔G.Adj a.1 b.1:=by
 simp only [contractGraph,ha,hb,↓reduceIte]
 exact ⟨fun h=>h.2,fun h=>⟨fun heq=>G.loopless.irrefl a.1 (heq ▸ h),h⟩⟩
private lemma v9 {V:Type} {G:SimpleGraph V} {z w:V}
 {a b:{x:V // x≠w}} (ha:a.1=z) (hb:b.1≠z) :
 (contractGraph G z w).Adj a b↔G.Adj z b.1∨G.Adj w b.1:=by
 simp only [contractGraph,ha,↓reduceIte]
 exact ⟨fun h=>h.2,fun h=>⟨fun heq=>hb (ca Subtype.val heq ▸ ha),h⟩⟩
inductive IsEvenContractile:∀ {V:Type},SimpleGraph V→Prop
 | clique {V:Type} (G:SimpleGraph V) (hc:∀ u v:V,u≠v→G.Adj u v):IsEvenContractile G
 | step {V:Type} (G:SimpleGraph V) (x y:V) (hep:EvenPair G x y)
  (hrest:IsEvenContractile (contractGraph G x y)):IsEvenContractile G
structure IsPrismData {V:Type} (G:SimpleGraph V) where
 L1:ℕ
 L2:ℕ
 L3:ℕ
 hL1:1≤ L1
 hL2:1≤ L2
 hL3:1≤ L3
 p1:Fin (L1+1)→V
 p2:Fin (L2+1)→V
 p3:Fin (L3+1)→V
 hp1:IP G L1 p1
 hp2:IP G L2 p2
 hp3:IP G L3 p3
 hd12:∀ i j,p1 i≠p2 j
 hd13:∀ i j,p1 i≠p3 j
 hd23:∀ i j,p2 i≠p3 j
 ha12:∀ i j,G.Adj (p1 i) (p2 j)↔(i.val=0∧j.val=0)∨(i.val=L1∧j.val=L2)
 ha13:∀ i j,G.Adj (p1 i) (p3 j)↔(i.val=0∧j.val=0)∨(i.val=L1∧j.val=L3)
 ha23:∀ i j,G.Adj (p2 i) (p3 j)↔(i.val=0∧j.val=0)∨(i.val=L2∧j.val=L3)
structure IsSnakeData {V:Type} (G:SimpleGraph V) (a b:V) where
 L1:ℕ
 L2:ℕ
 L3:ℕ
 L4:ℕ
 hL3:1≤ L3
 hL4:1≤ L4
 s1:Fin (L1+1)→V
 s2:Fin (L2+1)→V
 s3:Fin (L3+1)→V
 s4:Fin (L4+1)→V
 hs1:IP G L1 s1
 hs2:IP G L2 s2
 hs3:IP G L3 s3
 hs4:IP G L4 s4
 ha0:s1 ⟨0,x5 L1⟩=a
 hb0:s2 ⟨0,x5 L2⟩=b
 hd12:∀ i j,s1 i≠s2 j
 hd13:∀ i j,s1 i≠s3 j
 hd14:∀ i j,s1 i≠s4 j
 hd23:∀ i j,s2 i≠s3 j
 hd24:∀ i j,s2 i≠s4 j
 hd34:∀ i j,s3 i≠s4 j
 ha12:∀ i j,¬G.Adj (s1 i) (s2 j)
 ha13:∀ i j,G.Adj (s1 i) (s3 j)↔i.val=L1∧j.val=0
 ha14:∀ i j,G.Adj (s1 i) (s4 j)↔i.val=L1∧j.val=0
 ha23:∀ i j,G.Adj (s2 i) (s3 j)↔i.val=L2∧j.val=L3
 ha24:∀ i j,G.Adj (s2 i) (s4 j)↔i.val=L2∧j.val=L4
 ha34:∀ i j,G.Adj (s3 i) (s4 j)↔(i.val=0∧j.val=0)∨(i.val=L3∧j.val=L4)
def IsProperSnake {V:Type} (G:SimpleGraph V) (a b:V):Prop :=
 ∃ S:IsSnakeData G a b, 1≤ S.L1∨1≤ S.L2
def IsSpecialEvenPair {V:Type} (G:SimpleGraph V) (a b:V):Prop :=
 EvenPair G a b∧¬IsProperSnake G a b
def IsBerge {V:Type} (G:SimpleGraph V):Prop :=
 (∀ k:ℕ, 5≤ k→Odd k→¬Nonempty (cycleGraph k ↪g G))∧
 (∀ k:ℕ, 5≤ k→Odd k→¬Nonempty ((cycleGraph k)ᶜ ↪g G))
def IsInA {V:Type} (G:SimpleGraph V):Prop :=
 (∀ k:ℕ, 5≤ k→Odd k→¬Nonempty (cycleGraph k ↪g G))∧
 (∀ k:ℕ, 5≤ k→¬Nonempty ((cycleGraph k)ᶜ ↪g G))∧
 ¬Nonempty (IsPrismData G)
private lemma y4 {V:Type} {G:SimpleGraph V} (h:IsInA G):IsBerge G:=
 ⟨h.1,fun k hk _=>h.2.1 k hk⟩
private def CA (k:ℕ) (i j:Fin k):Prop:=
 i.val+1=j.val∨j.val+1=i.val∨
 (i.val=0∧j.val+1=k)∨(j.val=0∧i.val+1=k)
private lemma k9 {k n:ℕ} (hn:n < k) :
 (n+1) % k=if n+1=k then 0 else n+1:=by
 split_ifs with h
 ·rw [h,mod_self]
 ·exact x4 (by omega)
private lemma b0 {k:ℕ} (hk:2≤ k) (u v:Fin k) :
 (cycleGraph k).Adj u v↔CA k u v:=by
 have:NeZero k:=⟨by omega⟩
 have h1:∀ a b:Fin k,(a-b).val=1↔a.val=(b.val+1) % k:=by
  intro a b
  have f8:(1:Fin k).val=1:=x4 (show (1:ℕ) < k by omega)
  constructor
  ·intro h
   have ha:a=b+1:=eq_add_of_sub_eq' (fe (by rw [h,f8]))
   rw [ha,Fin.val_add,f8]
  ·intro h
   have ha:a=b+1:=fe (by rw [h,Fin.val_add,f8])
   have heq:a-b=1:=by rw [ha];simp
   rw [heq,f8]
 rw [SimpleGraph.cycleGraph_adj',h1 u v,h1 v u,CA,
  k9 v.isLt,k9 u.isLt]
 have hu:=u.isLt;have hv:=v.isLt
 split_ifs<;>omega
private lemma q7 {V:Type} {G:SimpleGraph V}
 (hno:∀ k:ℕ, 5≤ k→Odd k→¬Nonempty (cycleGraph k ↪g G))
 {k:ℕ} (hk:5≤ k) (hodd:Odd k) (f:Fin k→V) (hinj:Injective f)
 (hadj:∀ i j:Fin k,i≠j→(G.Adj (f i) (f j)↔CA k i j)):False:=by
 refine hno k hk hodd ⟨⟨⟨f,hinj⟩,?_⟩⟩
 intro i j
 by_cases hij:i=j
 ·subst hij
  exact ⟨fun h=>absurd h (G.loopless.irrefl _),
   fun h=>absurd h ((cycleGraph k).loopless.irrefl _)⟩
 ·change G.Adj (f i) (f j)↔(cycleGraph k).Adj i j
  rw [hadj i j hij,b0 (by omega) i j]
private lemma j3 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {k:ℕ} (hk:5≤ k) (hodd:Odd k) (f:Fin k→V) (hinj:Injective f)
 (hadj:∀ i j:Fin k,i≠j→(G.Adj (f i) (f j)↔CA k i j)):False:=
 q7 hb.1 hk hodd f hinj hadj
private lemma q5 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {k:ℕ} (hk:5≤ k) (hodd:Odd k) (f:Fin k→V) (hinj:Injective f)
 (hadj:∀ i j:Fin k,i≠j→(G.Adj (f i) (f j)↔¬CA k i j)):False:=by
 refine hb.2 k hk hodd ⟨⟨⟨f,hinj⟩,?_⟩⟩
 intro i j
 by_cases hij:i=j
 ·subst hij;simp
 ·change G.Adj (f i) (f j)↔(cycleGraph k)ᶜ.Adj i j
  rw [hadj i j hij,compl_adj,b0 (by omega) i j]
  simp [hij]
private lemma j4 {V:Type} {G:SimpleGraph V} (hA:IsInA G)
 {k:ℕ} (hk:5≤ k) (f:Fin k→V) (hinj:Injective f)
 (hadj:∀ i j:Fin k,i≠j→(G.Adj (f i) (f j)↔¬CA k i j)):False:=by
 refine hA.2.1 k hk ⟨⟨⟨f,hinj⟩,?_⟩⟩
 intro i j
 by_cases hij:i=j
 ·subst hij;simp
 ·change G.Adj (f i) (f j)↔(cycleGraph k)ᶜ.Adj i j
  rw [hadj i j hij,compl_adj,b0 (by omega) i j]
  simp [hij]
private lemma k8 {V:Type} {G:SimpleGraph V} (hb:IsBerge G):IsBerge Gᶜ:=by
 refine ⟨fun k hk ho ⟨e⟩=>hb.2 k hk ho ⟨⟨e.toEmbedding,fun {a b}=>?_⟩⟩,
  fun k hk ho ⟨e⟩=>hb.1 k hk ho ⟨⟨e.toEmbedding,fun {a b}=>?_⟩⟩⟩
 ·by_cases hab:a=b
  ·subst hab;simp
  ·have hne:e a≠e b:=fun h=>hab (e.injective h)
   have:=e.map_rel_iff (a:=a) (b:=b)
   simp only [compl_adj,hab,hne,ne_eq,not_false_eq_true,true_and] at this ⊢
   tauto
 ·by_cases hab:a=b
  ·subst hab;simp
  ·have hne:e a≠e b:=fun h=>hab (e.injective h)
   have:=e.map_rel_iff (a:=a) (b:=b)
   simp only [compl_adj,hab,hne,ne_eq,not_false_eq_true,true_and] at this ⊢
   tauto
private lemma k7 {V:Type} {G:SimpleGraph V} (hb:IsBerge G) (D:Set V) :
 IsBerge (G.induce D):=
 ⟨fun k hk ho ⟨e⟩=>hb.1 k hk ho ⟨(SimpleGraph.Embedding.induce D).comp e⟩,
  fun k hk ho ⟨e⟩=>hb.2 k hk ho ⟨(SimpleGraph.Embedding.induce D).comp e⟩⟩
private lemma y2 {V:Type} {G:SimpleGraph V} (hA:IsInA G) (D:Set V) :
 IsInA (G.induce D):=
 ⟨fun k hk ho ⟨e⟩=>hA.1 k hk ho ⟨(SimpleGraph.Embedding.induce D).comp e⟩,
  fun k hk ⟨e⟩=>hA.2.1 k hk ⟨(SimpleGraph.Embedding.induce D).comp e⟩,
  fun ⟨P⟩=>hA.2.2 ⟨{
   L1:=P.L1,L2:=P.L2,L3:=P.L3,hL1:=P.hL1,hL2:=P.hL2,hL3:=P.hL3,
   p1:=fun i=>(P.p1 i).1,p2:=fun i=>(P.p2 i).1,p3:=fun i=>(P.p3 i).1,
   hp1:=⟨fun _i _j h=>P.hp1.1 (Subtype.ext h),fun i j=>P.hp1.2 i j⟩,
   hp2:=⟨fun _i _j h=>P.hp2.1 (Subtype.ext h),fun i j=>P.hp2.2 i j⟩,
   hp3:=⟨fun _i _j h=>P.hp3.1 (Subtype.ext h),fun i j=>P.hp3.2 i j⟩,
   hd12:=fun i j h=>P.hd12 i j (Subtype.ext h),
   hd13:=fun i j h=>P.hd13 i j (Subtype.ext h),
   hd23:=fun i j h=>P.hd23 i j (Subtype.ext h),
   ha12:=P.ha12,ha13:=P.ha13,ha23:=P.ha23}⟩⟩
private lemma w1 {V:Type} {G:SimpleGraph V} {u v:V}
 (h:EvenPair G u v):EvenPair G v u:=
 ⟨h.1.symm,fun ha=>h.2.1 ha.symm,fun N q hq h0 hN=>
  h.2.2 N (fun i=>q ⟨N-i.val,by omega⟩)
   ⟨fun i j hij=>fe (by have:=z9 (hq.1 hij);dsimp only at this;omega),
    fun i j=>by rw [hq.2];dsimp only;constructor<;>(rintro (h|h)<;>first|(left;omega)|(right;omega))⟩
   (by simpa using hN) (by simpa using h0)⟩
private def w2 {V:Type} {G:SimpleGraph V} {a b:V} (S:IsSnakeData G a b):IsSnakeData G b a where
 L1:=S.L2;L2:=S.L1;L3:=S.L3;L4:=S.L4;hL3:=S.hL3;hL4:=S.hL4
 s1:=S.s2;s2:=S.s1
 s3:=fun i=>S.s3 ⟨S.L3-i.val,by omega⟩
 s4:=fun i=>S.s4 ⟨S.L4-i.val,by omega⟩
 hs1:=S.hs2;hs2:=S.hs1
 hs3:=⟨fun i j h=>fe (by have:=z9 (S.hs3.1 h);dsimp only at this;omega),
  fun i j=>by rw [S.hs3.2];dsimp only;constructor<;>(rintro (h|h)<;>first|(left;omega)|(right;omega))⟩
 hs4:=⟨fun i j h=>fe (by have:=z9 (S.hs4.1 h);dsimp only at this;omega),
  fun i j=>by rw [S.hs4.2];dsimp only;constructor<;>(rintro (h|h)<;>first|(left;omega)|(right;omega))⟩
 ha0:=S.hb0;hb0:=S.ha0
 hd12:=fun i j h=>S.hd12 j i h.symm
 hd13:=fun i j=>S.hd23 i _;hd14:=fun i j=>S.hd24 i _
 hd23:=fun i j=>S.hd13 i _;hd24:=fun i j=>S.hd14 i _
 hd34:=fun i j=>S.hd34 _ _
 ha12:=fun i j h=>S.ha12 j i h.symm
 ha13:=fun i j=>by rw [S.ha23];dsimp only;omega
 ha14:=fun i j=>by rw [S.ha24];dsimp only;omega
 ha23:=fun i j=>by rw [S.ha13];dsimp only;omega
 ha24:=fun i j=>by rw [S.ha14];dsimp only;omega
 ha34:=fun i j=>by rw [S.ha34];dsimp only;omega
private lemma v4 {V:Type} {G:SimpleGraph V} {a b:V}
 (h:IsProperSnake G a b):IsProperSnake G b a:=by
 obtain ⟨S,f8⟩:=h;exact ⟨w2 S,f8.symm⟩
private lemma j5 {V:Type} {G:SimpleGraph V} {a b:V}
 (h:IsSpecialEvenPair G a b):IsSpecialEvenPair G b a:=
 ⟨w1 h.1,fun hs=>h.2 (v4 hs)⟩
private lemma b6 {V:Type} {G:SimpleGraph V} {N:ℕ} {q:Fin (N+1)→V}
 (hq:IP G N q):IP G N (fun i=>q ⟨N-i.val,by omega⟩):=
 ⟨fun i j hij=>fe (by have:=z9 (hq.1 hij);dsimp only at this;omega),
  fun i j=>by rw [hq.2];dsimp only;constructor<;>(rintro (h|h)<;>first|(left;omega)|(right;omega))⟩
private lemma b7 {V:Type} {G:SimpleGraph V} {N:ℕ} {q:Fin (N+1)→V}
 (hq:IP G N q) {a b:ℕ} (hab:a≤ b) (hb:b≤ N) :
 IP G (b-a) (fun i=>q ⟨a+i.val,by omega⟩):=
 ⟨fun i j hij=>fe (by have:=z9 (hq.1 hij);dsimp only at this;omega),
  fun i j=>by rw [hq.2];dsimp only;omega⟩
private lemma b8 {V:Type} {G:SimpleGraph V} {N:ℕ} {q:Fin (N+1)→V}
 (hq:IP G N q) (x:V) (hx_ne:∀ i,x≠q i)
 (hx0:G.Adj x (q ⟨0,x5 N⟩))
 (hx_oth:∀ i:Fin (N+1), 0 < i.val→¬G.Adj x (q i)) :
 IP G (N+1) (fun i=>if _h:i.val=0 then x else q ⟨i.val-1,by omega⟩):=by
 refine ⟨fun i j hij=>?_,fun i j=>?_⟩
 ·dsimp only at hij
  split_ifs at hij with hi hj
  ·exact fe (by omega)
  ·exact absurd hij (hx_ne _)
  ·exact absurd hij.symm (hx_ne _)
  ·have:=z9 (hq.1 hij);dsimp only at this;exact fe (by omega)
 ·have f8:∀ i₁ i₂:Fin (N+2),i₁.val < i₂.val→
   (G.Adj (if h:i₁.val=0 then x else q ⟨i₁.val-1,by omega⟩)
    (if h:i₂.val=0 then x else q ⟨i₂.val-1,by omega⟩)↔i₁.val+1=i₂.val):=by
   intro i₁ i₂ hlt
   by_cases h1:i₁.val=0
   ·simp only [h1,↓reduceDIte,show i₂.val≠0 by omega]
    by_cases h2:i₂.val=1
    ·have:(⟨i₂.val-1,by omega⟩:Fin (N+1))=⟨0,x5 N⟩:=fe (by dsimp only;omega)
     rw [this];exact ⟨fun _=>by omega,fun _=>hx0⟩
    ·exact ⟨fun h=>absurd h (hx_oth ⟨i₂.val-1,by omega⟩ (by dsimp only;omega)),fun h=>by omega⟩
   ·simp only [h1,show i₂.val≠0 by omega,↓reduceDIte];rw [hq.2];dsimp only;omega
  rcases lt_trichotomy i.val j.val with h|h|h
  ·rw [f8 i j h];omega
  ·have:i=j:=fe h;subst this;simp
  ·rw [G.adj_comm,f8 j i h];omega
private lemma b9 {V:Type} {G:SimpleGraph V} {N:ℕ} {q:Fin (N+1)→V}
 (hq:IP G N q) (y:V) (hy_ne:∀ i,y≠q i)
 (hyN:G.Adj (q ⟨N,x6 N⟩) y)
 (hy_oth:∀ i:Fin (N+1),i.val < N→¬G.Adj (q i) y) :
 IP G (N+1) (fun i=>if h:i.val=N+1 then y else q ⟨i.val,by omega⟩):=by
 refine ⟨fun i j hij=>?_,fun i j=>?_⟩
 ·dsimp only at hij
  split_ifs at hij with hi hj
  ·exact fe (by omega)
  ·exact absurd hij (hy_ne _)
  ·exact absurd hij.symm (hy_ne _)
  ·have:=z9 (hq.1 hij);dsimp only at this;exact fe (by omega)
 ·have f8:∀ i₁ i₂:Fin (N+2),i₁.val < i₂.val→
   (G.Adj (if h:i₁.val=N+1 then y else q ⟨i₁.val,by omega⟩)
    (if h:i₂.val=N+1 then y else q ⟨i₂.val,by omega⟩)↔i₁.val+1=i₂.val):=by
   intro i₁ i₂ hlt
   by_cases h2:i₂.val=N+1
   ·simp only [show i₁.val≠N+1 by omega,h2,↓reduceDIte]
    by_cases h1:i₁.val=N
    ·have:(⟨i₁.val,by omega⟩:Fin (N+1))=⟨N,x6 N⟩:=fe h1
     rw [this];exact ⟨fun _=>by omega,fun _=>hyN⟩
    ·exact ⟨fun h=>absurd h (hy_oth ⟨i₁.val,by omega⟩ (by dsimp only;omega)),fun h=>by omega⟩
   ·simp only [show i₁.val≠N+1 by omega,h2,↓reduceDIte];rw [hq.2];dsimp only;omega
  rcases lt_trichotomy i.val j.val with h|h|h
  ·rw [f8 i j h];omega
  ·have:i=j:=fe h;subst this;simp
  ·rw [G.adj_comm,f8 j i h];omega
private lemma c2 {V:Type} {G:SimpleGraph V} {N M:ℕ}
 {p:Fin (N+1)→V} {q:Fin (M+1)→V}
 (hp:IP G N p) (hq:IP G M q)
 (hdj:∀ i j,p i≠q j)
 (hjoin:∀ i j,G.Adj (p i) (q j)↔i.val=N∧j.val=0) :
 IP G (N+M+1) (fun i=>if h:i.val≤ N then p ⟨i.val,by omega⟩ else q ⟨i.val-N-1,by omega⟩):=by
 refine ⟨fun i j hij=>?_,fun i j=>?_⟩
 ·dsimp only at hij
  split_ifs at hij with hi hj
  ·have:=z9 (hp.1 hij);dsimp only at this;exact fe (by omega)
  ·exact absurd hij (hdj _ _)
  ·exact absurd hij.symm (hdj _ _)
  ·have:=z9 (hq.1 hij);dsimp only at this;exact fe (by omega)
 ·have f8:∀ i₁ i₂:Fin (N+M+2),i₁.val < i₂.val→
   (G.Adj (if h:i₁.val≤ N then p ⟨i₁.val,by omega⟩ else q ⟨i₁.val-N-1,by omega⟩)
    (if h:i₂.val≤ N then p ⟨i₂.val,by omega⟩ else q ⟨i₂.val-N-1,by omega⟩)↔i₁.val+1=i₂.val):=by
   intro i₁ i₂ hlt
   by_cases h1:i₁.val≤ N<;>by_cases h2:i₂.val≤ N
   ·simp only [h1,h2,↓reduceDIte];rw [hp.2];dsimp only;exact ⟨by rintro (h|h)<;>omega,fun h=>Or.inl (by omega)⟩
   ·simp only [h1,h2,↓reduceDIte];rw [hjoin];dsimp only;omega
   ·omega
   ·simp only [h1,h2,↓reduceDIte];rw [hq.2];dsimp only;omega
  rcases lt_trichotomy i.val j.val with h|h|h
  ·rw [f8 i j h];omega
  ·have:i=j:=fe h;subst this;simp
  ·rw [G.adj_comm,f8 j i h];omega
private lemma c3 {V:Type} {G:SimpleGraph V} {N M:ℕ}
 {p:Fin (N+1)→V} {q:Fin (M+1)→V}
 (hp:IP G N p) (hq:IP G M q)
 (hshared:p ⟨N,x6 N⟩=q ⟨0,x5 M⟩)
 (hdj:∀ i j,i.val < N→0 < j.val→p i≠q j)
 (hno_edge:∀ i j,i.val < N→0 < j.val→¬G.Adj (p i) (q j)) :
 IP G (N+M) (fun i=>if h:i.val≤ N then p ⟨i.val,by omega⟩ else q ⟨i.val-N,by omega⟩):=by
 refine ⟨fun i j hij=>?_,fun i j=>?_⟩
 ·dsimp only at hij
  split_ifs at hij with hi hj
  ·have:=z9 (hp.1 hij);dsimp only at this;exact fe (by omega)
  ·by_cases hiN:i.val=N
   ·have heq:p ⟨i.val,by omega⟩=q ⟨0,x5 M⟩:=(show (⟨i.val,by omega⟩:Fin (N+1))=⟨N,x6 N⟩ from fe hiN) ▸ hshared
    rw [heq] at hij
    have:=z9 (hq.1 hij);dsimp only at this;omega
   ·exact absurd hij (hdj _ _ (by dsimp only;omega) (by dsimp only;omega))
  ·by_cases g0:j.val=N
   ·have heq:p ⟨j.val,by omega⟩=q ⟨0,x5 M⟩:=(show (⟨j.val,by omega⟩:Fin (N+1))=⟨N,x6 N⟩ from fe g0) ▸ hshared
    rw [heq] at hij
    have:=z9 (hq.1 hij);dsimp only at this;omega
   ·exact absurd hij.symm (hdj _ _ (by dsimp only;omega) (by dsimp only;omega))
  ·have:=z9 (hq.1 hij);dsimp only at this;exact fe (by omega)
 ·have f8:∀ i₁ i₂:Fin (N+M+1),i₁.val < i₂.val→
   (G.Adj (if h:i₁.val≤ N then p ⟨i₁.val,by omega⟩ else q ⟨i₁.val-N,by omega⟩)
    (if h:i₂.val≤ N then p ⟨i₂.val,by omega⟩ else q ⟨i₂.val-N,by omega⟩)↔i₁.val+1=i₂.val):=by
   intro i₁ i₂ hlt
   by_cases h1:i₁.val≤ N<;>by_cases h2:i₂.val≤ N
   ·simp only [h1,h2,↓reduceDIte];rw [hp.2];dsimp only;exact ⟨by rintro (h|h)<;>omega,fun h=>Or.inl (by omega)⟩
   ·simp only [h1,h2,↓reduceDIte]
    by_cases f9:i₁.val=N
    ·have heq:p ⟨i₁.val,by omega⟩=q ⟨0,x5 M⟩:=(show (⟨i₁.val,by omega⟩:Fin (N+1))=⟨N,x6 N⟩ from fe f9) ▸ hshared
     rw [heq,hq.2];dsimp only;omega
    ·exact ⟨fun h=>absurd h (hno_edge _ _ (by dsimp only;omega) (by dsimp only;omega)),fun h=>by omega⟩
   ·omega
   ·simp only [h1,h2,↓reduceDIte];rw [hq.2];dsimp only;omega
  rcases lt_trichotomy i.val j.val with h|h|h
  ·rw [f8 i j h];omega
  ·have:i=j:=fe h;subst this;simp
  ·rw [G.adj_comm,f8 j i h];omega
private lemma w3 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {L:ℕ} (hL:3≤ L) (hodd:Odd (L+2)) (p:Fin (L+1)→V) (hp:IP G L p)
 (z:V) (hz_ne:∀ i,z≠p i)
 (hz0:G.Adj z (p ⟨0,by omega⟩)) (hzL:G.Adj z (p ⟨L,by omega⟩))
 (hz_mid:∀ i:Fin (L+1), 0 < i.val→i.val < L→¬G.Adj z (p i)):False:=by
 let f:Fin (L+2)→V:=fun i=>if h:i.val=0 then z else p ⟨i.val-1,by omega⟩
 have f8:Injective f:=fun i j hij=>by
  dsimp only [f] at hij;split_ifs at hij with hi hj
  ·exact fe (by omega)
  ·exact absurd hij (hz_ne _)
  ·exact absurd hij.symm (hz_ne _)
  ·have:=z9 (hp.1 hij);dsimp only at this;exact fe (by omega)
 refine j3 hb (by omega) hodd f f8 fun i j hij=>?_
 have g0:∀ a b:Fin (L+2),a.val < b.val→(G.Adj (f a) (f b)↔CA (L+2) a b):=by
  intro a b hab;dsimp only [f,CA]
  by_cases ha:a.val=0
  ·simp only [ha,↓reduceDIte,show b.val≠0 by omega]
   by_cases h1:b.val=1
   ·have:(⟨b.val-1,by omega⟩:Fin (L+1))=⟨0,by omega⟩:=fe (by dsimp only;omega)
    rw [this];exact ⟨fun _=>by omega,fun _=>hz0⟩
   ·by_cases f9:b.val=L+1
    ·have:(⟨b.val-1,by omega⟩:Fin (L+1))=⟨L,by omega⟩:=fe (by dsimp only;omega)
     rw [this];exact ⟨fun _=>Or.inr (Or.inr (Or.inl ⟨trivial,by omega⟩)),fun _=>hzL⟩
    ·exact ⟨fun h=>absurd h (hz_mid ⟨b.val-1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)),fun h=>by rcases h with h|h|⟨h1,h2⟩|⟨h1,h2⟩<;>omega⟩
  ·simp only [ha,show b.val≠0 by omega,↓reduceDIte];rw [hp.2];dsimp only
   refine ⟨fun h=>Or.inl (by rcases h with h|h<;>omega),fun h=>Or.inl ?_⟩
   rcases h with h|h|⟨h1,_⟩|⟨h1,_⟩
   ·omega
   ·omega
   ·exact False.elim (by exact h1.elim)
   ·exact False.elim (by exact h1.elim)
 rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
 ·exact g0 i j h
 ·rw [G.adj_comm,g0 j i h];unfold CA;omega
private lemma v2 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {L:ℕ} (hL:2≤ L) (hodd:Odd (L+3)) (p:Fin (L+1)→V) (hp:IP G L p)
 (z w:V) (hzw_ne:z≠w) (hzw:G.Adj z w)
 (hz_ne:∀ i,z≠p i) (hw_ne:∀ i,w≠p i)
 (hz0:G.Adj z (p ⟨0,by omega⟩)) (hwL:G.Adj w (p ⟨L,by omega⟩))
 (hz_oth:∀ i:Fin (L+1), 0 < i.val→¬G.Adj z (p i))
 (hw_oth:∀ i:Fin (L+1),i.val < L→¬G.Adj w (p i)):False:=by
 let f:Fin (L+3)→V:=fun i=>
  if hi:i.val=0 then z
  else if hw:i.val=L+2 then w
  else p ⟨i.val-1,by omega⟩
 have f8:Injective f:=fun i j hij=>by
  dsimp only [f] at hij;split_ifs at hij with hi0 hiL hj0 hjL
  ·exact fe (by omega)
  ·exact absurd hij hzw_ne
  ·exact absurd hij (hz_ne _)
  ·exact absurd hij.symm hzw_ne
  ·exact fe (by omega)
  ·exact absurd hij (hw_ne _)
  ·exact absurd hij.symm (hz_ne _)
  ·exact absurd hij.symm (hw_ne _)
  ·have:=z9 (hp.1 hij);dsimp only at this;exact fe (by omega)
 refine j3 hb (by omega) hodd f f8 fun i j hij=>?_
 have f9:∀ a b:Fin (L+3),a.val < b.val→(G.Adj (f a) (f b)↔CA (L+3) a b):=by
  intro a b hab;dsimp only [f,CA]
  by_cases ha0:a.val=0
  ·simp only [ha0,↓reduceDIte,show b.val≠0 by omega]
   by_cases hbL:b.val=L+2
   ·simp only [hbL,↓reduceDIte];exact ⟨fun _=>Or.inr (Or.inr (Or.inl ⟨trivial,trivial⟩)),fun _=>hzw⟩
   ·simp only [hbL,↓reduceDIte]
    by_cases hb1:b.val=1
    ·have:(⟨b.val-1,by omega⟩:Fin (L+1))=⟨0,by omega⟩:=fe (by dsimp only;omega)
     rw [this];exact ⟨fun _=>by omega,fun _=>hz0⟩
    ·exact ⟨fun h=>absurd h (hz_oth ⟨b.val-1,by omega⟩ (by dsimp only;omega)),fun h=>by rcases h with h|h|⟨h1,h2⟩|⟨h1,h2⟩<;>omega⟩
  ·simp only [ha0,show a.val≠L+2 by omega,show b.val≠0 by omega,↓reduceDIte]
   by_cases hbL:b.val=L+2
   ·simp only [hbL,↓reduceDIte]
    by_cases ha1:a.val=L+1
    ·have:(⟨a.val-1,by omega⟩:Fin (L+1))=⟨L,by omega⟩:=fe (by dsimp only;omega)
     rw [this,G.adj_comm];exact ⟨fun _=>by omega,fun _=>hwL⟩
    ·rw [G.adj_comm]
     exact ⟨fun h=>absurd h (hw_oth ⟨a.val-1,by omega⟩ (by dsimp only;omega)),fun h=>by rcases h with h|h|h|h<;>first|omega|(exact absurd h.1 (by omega))|exact h.1.elim⟩
   ·simp only [hbL,↓reduceDIte];rw [hp.2];dsimp only
    exact ⟨fun h=>Or.inl (by rcases h with h|h<;>omega),fun h=>Or.inl (by rcases h with h|h|⟨h1,_⟩|⟨h1,_⟩<;>omega)⟩
 rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
 ·exact f9 i j h
 ·rw [G.adj_comm,f9 j i h];unfold CA;omega
private lemma q9 {V:Type} {G:SimpleGraph V} (hA:IsInA G)
 {L:ℕ} (hL:3≤ L) (p:Fin (L+1)→V) (hp:IP Gᶜ L p)
 (z:V) (hz_ne:∀ i,z≠p i)
 (hz0:¬G.Adj z (p ⟨0,by omega⟩)) (hzL:¬G.Adj z (p ⟨L,by omega⟩))
 (hz_mid:∀ i:Fin (L+1), 0 < i.val→i.val < L→G.Adj z (p i)):False:=by
 let f:Fin (L+2)→V:=fun i=>if h:i.val=0 then z else p ⟨i.val-1,by omega⟩
 have f8:Injective f:=fun i j hij=>by
  dsimp only [f] at hij;split_ifs at hij with hi hj
  ·exact fe (by omega)
  ·exact absurd hij (hz_ne _)
  ·exact absurd hij.symm (hz_ne _)
  ·have:=z9 (hp.1 hij);dsimp only at this;exact fe (by omega)
 refine j4 hA (by omega) f f8 fun i j hij=>?_
 have g0:∀ a b:Fin (L+2),a.val < b.val→(G.Adj (f a) (f b)↔¬CA (L+2) a b):=by
  intro a b hab;dsimp only [f,CA]
  by_cases ha:a.val=0
  ·simp only [ha,↓reduceDIte,show b.val≠0 by omega]
   by_cases h1:b.val=1
   ·have:(⟨b.val-1,by omega⟩:Fin (L+1))=⟨0,by omega⟩:=fe (by dsimp only;omega)
    rw [this];exact ⟨fun h=>absurd h hz0,fun h=>absurd (by omega) h⟩
   ·by_cases f9:b.val=L+1
    ·have:(⟨b.val-1,by omega⟩:Fin (L+1))=⟨L,by omega⟩:=fe (by dsimp only;omega)
     rw [this];exact ⟨fun h=>absurd h hzL,fun h=>absurd (Or.inr (Or.inr (Or.inl ⟨trivial,by omega⟩))) h⟩
    ·exact ⟨fun _=>by omega,fun _=>hz_mid ⟨b.val-1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)⟩
  ·simp only [ha,show b.val≠0 by omega,↓reduceDIte]
   have hne:p ⟨a.val-1,by omega⟩≠p ⟨b.val-1,by omega⟩:=
    fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega
   have hcp:=hp.2 ⟨a.val-1,by omega⟩ ⟨b.val-1,by omega⟩
   simp only [compl_adj,hne,ne_eq,not_false_eq_true,true_and] at hcp
   constructor
   ·intro h hc;rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>first|(exact (hcp.mpr (Or.inl (by omega))) h)|(exact absurd hc ha)|(exact absurd hc (by omega))|omega
   ·intro hnc;by_contra hna;have:=hcp.mp hna;omega
 rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
 ·exact g0 i j h
 ·rw [G.adj_comm,g0 j i h];unfold CA;omega
private lemma j2 {V:Type} {G:SimpleGraph V} (hA:IsInA G)
 {L:ℕ} (hL:2≤ L) (p:Fin (L+1)→V) (hp:IP Gᶜ L p)
 (z w:V) (hzw_ne:z≠w) (hzw:¬G.Adj z w)
 (hz_ne:∀ i,z≠p i) (hw_ne:∀ i,w≠p i)
 (hz0:¬G.Adj z (p ⟨0,by omega⟩)) (hwL:¬G.Adj w (p ⟨L,by omega⟩))
 (hz_oth:∀ i:Fin (L+1), 0 < i.val→G.Adj z (p i))
 (hw_oth:∀ i:Fin (L+1),i.val < L→G.Adj w (p i)):False:=by
 let f:Fin (L+3)→V:=fun i=>
  if hi:i.val=0 then z
  else if hw:i.val=L+2 then w
  else p ⟨i.val-1,by omega⟩
 have f8:Injective f:=fun i j hij=>by
  dsimp only [f] at hij;split_ifs at hij with hi0 hiL hj0 hjL
  ·exact fe (by omega)
  ·exact absurd hij hzw_ne
  ·exact absurd hij (hz_ne _)
  ·exact absurd hij.symm hzw_ne
  ·exact fe (by omega)
  ·exact absurd hij (hw_ne _)
  ·exact absurd hij.symm (hz_ne _)
  ·exact absurd hij.symm (hw_ne _)
  ·have:=z9 (hp.1 hij);dsimp only at this;exact fe (by omega)
 refine j4 hA (by omega) f f8 fun i j hij=>?_
 have f9:∀ a b:Fin (L+3),a.val < b.val→(G.Adj (f a) (f b)↔¬CA (L+3) a b):=by
  intro a b hab;dsimp only [f,CA]
  by_cases ha0:a.val=0
  ·simp only [ha0,↓reduceDIte,show b.val≠0 by omega]
   by_cases hbL:b.val=L+2
   ·simp only [hbL,↓reduceDIte];exact ⟨fun h=>absurd h hzw,fun h=>absurd (Or.inr (Or.inr (Or.inl ⟨trivial,trivial⟩))) h⟩
   ·simp only [hbL,↓reduceDIte]
    by_cases hb1:b.val=1
    ·have:(⟨b.val-1,by omega⟩:Fin (L+1))=⟨0,by omega⟩:=fe (by dsimp only;omega)
     rw [this];exact ⟨fun h=>absurd h hz0,fun h=>absurd (by omega) h⟩
    ·exact ⟨fun _=>by omega,fun _=>hz_oth ⟨b.val-1,by omega⟩ (by dsimp only;omega)⟩
  ·simp only [ha0,show a.val≠L+2 by omega,show b.val≠0 by omega,↓reduceDIte]
   by_cases hbL:b.val=L+2
   ·simp only [hbL,↓reduceDIte]
    by_cases ha1:a.val=L+1
    ·have:(⟨a.val-1,by omega⟩:Fin (L+1))=⟨L,by omega⟩:=fe (by dsimp only;omega)
     rw [this,G.adj_comm];exact ⟨fun h=>absurd h hwL,fun h=>absurd (by omega) h⟩
    ·rw [G.adj_comm]
     exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hw_oth ⟨a.val-1,by omega⟩ (by dsimp only;omega)⟩
   ·simp only [hbL,↓reduceDIte]
    have hne:p ⟨a.val-1,by omega⟩≠p ⟨b.val-1,by omega⟩:=
     fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega
    have hcp:=hp.2 ⟨a.val-1,by omega⟩ ⟨b.val-1,by omega⟩
    simp only [compl_adj,hne,ne_eq,not_false_eq_true,true_and] at hcp
    constructor
    ·intro h hc;exact (hcp.mpr (Ol (by omega))) h
    ·intro hnc;by_contra hna;have:=hcp.mp hna;omega
 rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
 ·exact f9 i j h
 ·rw [G.adj_comm,f9 j i h];unfold CA;omega
private lemma c4 {V:Type} {G:SimpleGraph V} (a b c d:V)
 (had:a≠d) (hbd:b≠d) (hac:a≠c)
 (h01:G.Adj a b) (h12:G.Adj b c) (h23:G.Adj c d)
 (h02:¬G.Adj a c) (h03:¬G.Adj a d) (h13:¬G.Adj b d) :
 IP G 3 ![a,b,c,d]:=by
 have hab:a≠b:=G.ne_of_adj h01
 have hbc:b≠c:=G.ne_of_adj h12
 have hcd:c≠d:=G.ne_of_adj h23
 refine ⟨fun i j hij=>by fin_cases i<;>fin_cases j<;>simp_all,fun i j=>?_⟩
 fin_cases i<;>fin_cases j <;>
  simp [h01,h01.symm,h12,h12.symm,h23,h23.symm,h02,h03,h13,
   show ¬G.Adj c a from fun h=>h02 h.symm,
   show ¬G.Adj d a from fun h=>h03 h.symm,
   show ¬G.Adj d b from fun h=>h13 h.symm]
private lemma k0 {V:Type} {G:SimpleGraph V} (a b c d e g:V)
 (hinj:Injective ![a,b,c,d,e,g])
 (h01:G.Adj a b) (h12:G.Adj b c) (h23:G.Adj c d) (h34:G.Adj d e) (h45:G.Adj e g)
 (h02:¬G.Adj a c) (h03:¬G.Adj a d) (h04:¬G.Adj a e) (h05:¬G.Adj a g)
 (h13:¬G.Adj b d) (h14:¬G.Adj b e) (h15:¬G.Adj b g)
 (h24:¬G.Adj c e) (h25:¬G.Adj c g) (h35:¬G.Adj d g) :
 IP G 5 ![a,b,c,d,e,g]:=by
 refine ⟨hinj,fun i j=>?_⟩
 fin_cases i<;>fin_cases j <;>
  simp [h01,h01.symm,h12,h12.symm,h23,h23.symm,h34,h34.symm,h45,h45.symm,
   h02,h03,h04,h05,h13,h14,h15,h24,h25,h35,
   show ¬G.Adj c a from fun h=>h02 h.symm,
   show ¬G.Adj d a from fun h=>h03 h.symm,
   show ¬G.Adj e a from fun h=>h04 h.symm,
   show ¬G.Adj g a from fun h=>h05 h.symm,
   show ¬G.Adj d b from fun h=>h13 h.symm,
   show ¬G.Adj e b from fun h=>h14 h.symm,
   show ¬G.Adj g b from fun h=>h15 h.symm,
   show ¬G.Adj e c from fun h=>h24 h.symm,
   show ¬G.Adj g c from fun h=>h25 h.symm,
   show ¬G.Adj g d from fun h=>h35 h.symm]
private lemma k5 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 (a b c d e:V) (hinj:Injective ![a,b,c,d,e])
 (h01:G.Adj a b) (h12:G.Adj b c) (h23:G.Adj c d) (h34:G.Adj d e) (h40:G.Adj e a)
 (h02:¬G.Adj a c) (h03:¬G.Adj a d) (h13:¬G.Adj b d) (h14:¬G.Adj b e)
 (h24:¬G.Adj c e):False:=by
 refine j3 hb (by omega) ⟨2,rfl⟩ ![a,b,c,d,e] hinj fun i j hij=>?_
 fin_cases i<;>fin_cases j <;>
  simp [CA,h01,h01.symm,h12,h12.symm,h23,h23.symm,h34,h34.symm,h40,h40.symm,
   h02,h03,h13,h14,h24,
   show ¬G.Adj c a from fun h=>h02 h.symm,
   show ¬G.Adj d a from fun h=>h03 h.symm,
   show ¬G.Adj d b from fun h=>h13 h.symm,
   show ¬G.Adj e b from fun h=>h14 h.symm,
   show ¬G.Adj e c from fun h=>h24 h.symm] at hij ⊢
private lemma j7 {V:Type} {G:SimpleGraph V}
 (hno:∀ k:ℕ, 5≤ k→Odd k→¬Nonempty (cycleGraph k ↪g G))
 (P:IsPrismData G):Even (P.L1+P.L2)∧Even (P.L1+P.L3)∧Even (P.L2+P.L3):=by
 have f9:∀ {A B:ℕ} (hA:1≤ A) (hB:1≤ B)
  (p:Fin (A+1)→V) (q:Fin (B+1)→V),
  IP G A p→IP G B q→(∀ i j,p i≠q j)→
  (∀ i j,G.Adj (p i) (q j)↔(i.val=0∧j.val=0)∨(i.val=A∧j.val=B))→
  Even (A+B):=by
  intro A B hA hB p q hp hq hdj hadj
  by_contra hne;have g1:Odd (A+B):=x7.mp hne
  have g2:5≤ A+B+2:=by
   have:3≤ A+B:=by rw [odd_iff] at g1;omega
   omega
  let f:Fin (A+B+2)→V:=fun i=>
   if h:i.val≤ A then p ⟨i.val,by omega⟩ else q ⟨A+B+1-i.val,by omega⟩
  have f8:Injective f:=fun i j hij=>by
   dsimp only [f] at hij;split_ifs at hij with hi hj
   ·have:=z9 (hp.1 hij);dsimp only at this;exact fe (by omega)
   ·exact absurd hij (hdj _ _)
   ·exact absurd hij.symm (hdj _ _)
   ·have:=z9 (hq.1 hij);dsimp only at this;exact fe (by omega)
  refine q7 hno g2 (by rw [odd_iff] at g1 ⊢;omega) f f8 fun i j hij=>?_
  have g0:∀ u v:Fin (A+B+2),u.val < v.val→(G.Adj (f u) (f v)↔CA (A+B+2) u v):=by
   intro u v huv;dsimp only [f,CA]
   by_cases hu:u.val≤ A<;>by_cases hv:v.val≤ A
   ·simp only [hu,hv,↓reduceDIte];rw [hp.2];dsimp only;constructor<;>(rintro (h|h)<;>(left;omega))
   ·simp only [hu,hv,↓reduceDIte];rw [hadj];dsimp only;omega
   ·omega
   ·simp only [hu,hv,↓reduceDIte];rw [hq.2];dsimp only;omega
  rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
  ·exact g0 i j h
  ·rw [G.adj_comm,g0 j i h];unfold CA;omega
 exact ⟨f9 P.hL1 P.hL2 P.p1 P.p2 P.hp1 P.hp2 P.hd12 P.ha12,
  f9 P.hL1 P.hL3 P.p1 P.p3 P.hp1 P.hp3 P.hd13 P.ha13,
  f9 P.hL2 P.hL3 P.p2 P.p3 P.hp2 P.hp3 P.hd23 P.ha23⟩
private lemma k3 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 (P:IsPrismData G):Even (P.L1+P.L2)∧Even (P.L1+P.L3)∧Even (P.L2+P.L3):=
 j7 hb.1 P
private lemma y3 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {L1 L2 L3:ℕ} (h2:(2≤ L1∧2≤ L2)∨(2≤ L1∧2≤ L3)∨(2≤ L2∧2≤ L3))
 (h1:1≤ L1) (h2':1≤ L2) (h3:1≤ L3)
 (p1:Fin (L1+1)→V) (p2:Fin (L2+1)→V) (p3:Fin (L3+1)→V)
 (hp1:IP G L1 p1) (hp2:IP G L2 p2) (hp3:IP G L3 p3)
 (he12:p1 ⟨L1,by omega⟩=p2 ⟨L2,by omega⟩) (he13:p1 ⟨L1,by omega⟩=p3 ⟨L3,by omega⟩)
 (hd12:∀ i j,i.val < L1→j.val < L2→p1 i≠p2 j)
 (hd13:∀ i j,i.val < L1→j.val < L3→p1 i≠p3 j)
 (hd23:∀ i j,i.val < L2→j.val < L3→p2 i≠p3 j)
 (ha12:∀ i j,i.val < L1→j.val < L2→(G.Adj (p1 i) (p2 j)↔i.val=0∧j.val=0))
 (ha13:∀ i j,i.val < L1→j.val < L3→(G.Adj (p1 i) (p3 j)↔i.val=0∧j.val=0))
 (ha23:∀ i j,i.val < L2→j.val < L3→(G.Adj (p2 i) (p3 j)↔i.val=0∧j.val=0)):False:=by
 have f9:∀ {A B:ℕ} (hA:1≤ A) (hB:1≤ B) (hbig:3≤ A+B) (hpar:Even (A+B))
  (p:Fin (A+1)→V) (q:Fin (B+1)→V),
  IP G A p→IP G B q→p ⟨A,by omega⟩=q ⟨B,by omega⟩→
  (∀ i j,i.val < A→j.val < B→p i≠q j)→
  (∀ i j,i.val < A→j.val < B→(G.Adj (p i) (q j)↔i.val=0∧j.val=0))→False:=by
  intro A B hA hB hbig hpar p q hp hq heq hdj hadj
  let k:=A+B+1
  let f:Fin k→V:=fun i=>if h:i.val≤ A then p ⟨i.val,by omega⟩ else q ⟨A+B-i.val,by omega⟩
  have f8:Injective f:=fun i j hij=>by
   dsimp only [f] at hij;split_ifs at hij with hi hj
   ·have:=z9 (hp.1 hij);dsimp only at this;exact fe (by omega)
   ·by_cases hiA:i.val=A
    ·have h':p ⟨i.val,by omega⟩=q ⟨B,by omega⟩:=(show (⟨i.val,by omega⟩:Fin (A+1))=⟨A,by omega⟩ from fe hiA) ▸ heq
     rw [h'] at hij;have:=z9 (hq.1 hij);dsimp only at this;omega
    ·exact absurd hij (hdj _ _ (by dsimp only;omega) (by dsimp only;omega))
   ·by_cases g3:j.val=A
    ·have h':p ⟨j.val,by omega⟩=q ⟨B,by omega⟩:=(show (⟨j.val,by omega⟩:Fin (A+1))=⟨A,by omega⟩ from fe g3) ▸ heq
     rw [h'] at hij;have:=z9 (hq.1 hij);dsimp only at this;omega
    ·exact absurd hij.symm (hdj _ _ (by dsimp only;omega) (by dsimp only;omega))
   ·have:=z9 (hq.1 hij);dsimp only at this;exact fe (by omega)
  refine j3 hb (by rw [even_iff] at hpar;omega)
   (by rw [even_iff] at hpar;rw [odd_iff];omega) f f8 fun i j hij=>?_
  have g0:∀ u v:Fin k,u.val < v.val→(G.Adj (f u) (f v)↔CA k u v):=by
   intro u v huv;dsimp only [f,CA]
   by_cases hu:u.val≤ A<;>by_cases hv:v.val≤ A
   ·simp only [hu,hv,↓reduceDIte];rw [hp.2];dsimp only;constructor<;>(rintro (h|h)<;>(left;omega))
   ·simp only [hu,hv,↓reduceDIte]
    by_cases huA:u.val=A
    ·have h':p ⟨u.val,by omega⟩=q ⟨B,by omega⟩:=(show (⟨u.val,by omega⟩:Fin (A+1))=⟨A,by omega⟩ from fe huA) ▸ heq
     rw [h',hq.2];dsimp only;omega
    ·rw [hadj _ _ (by dsimp only;omega) (by dsimp only;omega)];dsimp only;exact ⟨fun ⟨h1,h2⟩=>Or.inr (Or.inr (Or.inl ⟨h1,by omega⟩)),fun h=>by rcases h with h|h|⟨h1,h2⟩|⟨h1,h2⟩<;>exact ⟨by omega,by omega⟩⟩
   ·omega
   ·simp only [hu,hv,↓reduceDIte];rw [hq.2];dsimp only;omega
  rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
  ·exact g0 i j h
  ·rw [G.adj_comm,g0 j i h];unfold CA;omega
 by_cases g1:Even (L1+L2)
 ·exact f9 h1 h2' (by rw [even_iff] at g1;omega) g1 p1 p2 hp1 hp2 he12 hd12 ha12
 ·by_cases g4:Even (L1+L3)
  ·exact f9 h1 h3 (by rw [even_iff] at g4;omega) g4 p1 p3 hp1 hp3 he13 hd13 ha13
  ·have g2:Even (L2+L3):=by rw [even_iff] at g1 g4 ⊢;omega
   exact f9 h2' h3 (by rw [even_iff] at g2;omega) g2 p2 p3 hp2 hp3 (he12.symm.trans he13) hd23 ha23
private lemma v6 {V:Type} {G:SimpleGraph V} {D:Set V}
 {a b:↥D} (p:(G.induce D).Walk a b) :
 ∃ (N:ℕ) (q:Fin (N+1)→V),
  (∀ i:Fin (N+1),q i∈D)∧q ⟨0,x5 N⟩=a.1∧
  q ⟨N,x6 N⟩=b.1∧
  ∀ i:Fin N,G.Adj (q ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩) (q ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩):=by
 induction p with
 | @nil u=>exact ⟨0,fun _=>u.1,fun _=>u.2,rfl,rfl,fun i=>Fin.elim0 i⟩
 | @cons u v w huv _ ih=>
  obtain ⟨N,q,hD,hq0,hqN,hadj⟩:=ih
  let q':Fin (N+2)→V:=fun i=>
   if h:i.val=0 then u.1 else q ⟨i.val-1,by omega⟩
  refine ⟨N+1,q',fun i=>by dsimp only [q'];split_ifs;exact u.2;exact hD _,
   by simp [q'],by simp [q',hqN],fun i=>?_⟩
  dsimp only [q']
  by_cases hi:i.val=0
  ·simp only [hi,↓reduceDIte,show (0:ℕ)+1≠0 by omega,Nat.add_sub_cancel];rw [hq0];exact huv
  ·simp only [hi,↓reduceDIte,show i.val+1≠0 by omega,Nat.add_sub_cancel]
   have:=hadj ⟨i.val-1,by omega⟩;convert this using 2;exact fe (by dsimp only;omega)
private lemma q3 {V:Type} {G:SimpleGraph V}
 {D A B:Set V} (hAD:A⊆D) (hBD:B⊆D)
 (hex_reach:∃ (a:V) (ha:a∈A) (b:V) (hb:b∈B),
  (G.induce D).Reachable ⟨a,hAD ha⟩ ⟨b,hBD hb⟩) :
 ∃ (L:ℕ) (q:Fin (L+1)→V),
  (∀ i:Fin (L+1),q i∈D)∧IP G L q∧
  q ⟨0,x5 L⟩∈A∧q ⟨L,x6 L⟩∈B∧
  (∀ i:Fin (L+1), 0 < i.val→q i∉A)∧
  (∀ i:Fin (L+1),i.val < L→q i∉B):=by
 classical
 let Good:ℕ→Prop:=fun N=>
  ∃ q:Fin (N+1)→V,(∀ i:Fin (N+1),q i∈D)∧
   q ⟨0,x5 N⟩∈A∧q ⟨N,x6 N⟩∈B∧
   ∀ i:Fin N,G.Adj (q ⟨i.val,Nat.lt_succ_of_lt i.isLt⟩) (q ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩)
 have hex:∃ N,Good N:=by
  obtain ⟨a,ha,b,hb,⟨wk⟩⟩:=hex_reach
  obtain ⟨N,q,hD,hq0,hqN,hadj⟩:=v6 wk
  exact ⟨N,q,hD,hq0.symm ▸ ha,hqN.symm ▸ hb,hadj⟩
 let N:=Nat.find hex
 have g2:∀ M < N,¬Good M:=fun M hM=>Nat.find_min hex hM
 obtain ⟨q,hD,hq0,hqN,g0⟩:=Nat.find_spec hex
 have g4:∀ i:Fin (N+1), 0 < i.val→q i∉A:=fun i hi hAi=>
  g2 (N-i.val) (by omega) ⟨fun t=>q ⟨t.val+i.val,by omega⟩,
   fun t=>hD _,by simpa using hAi,
   by convert hqN using 2;exact fe (by dsimp only;omega),
   fun t=>by have:=g0 ⟨t.val+i.val,by omega⟩;convert this using 2;exact fe (by dsimp only;omega)⟩
 have g5:∀ i:Fin (N+1),i.val < N→q i∉B:=fun i hi hBi=>
  g2 i.val hi ⟨fun t=>q ⟨t.val,by omega⟩,
   fun t=>hD _,by simpa using hq0,by simpa using hBi,
   fun t=>g0 ⟨t.val,by omega⟩⟩
 have f9:Injective q:=by
  by_contra g9;unfold Injective at g9;push Not at g9
  obtain ⟨i,j,hij,hne⟩:=g9
  have:∃ u v:Fin (N+1),u.val < v.val∧q u=q v:=by
   rcases lt_or_gt_of_ne (fun h=>hne (fe h)) with h|h
   ·exact ⟨i,j,h,hij⟩
   ·exact ⟨j,i,h,hij.symm⟩
  obtain ⟨u,v,huv,g1⟩:=this
  let M:=N-(v.val-u.val)
  let q':Fin (M+1)→V:=fun t=>
   if t.val≤ u.val then q ⟨t.val,by omega⟩ else q ⟨t.val+(v.val-u.val),by omega⟩
  refine g2 M (by omega) ⟨q',
   fun t=>by dsimp only [q'];split_ifs<;>exact hD _,
   by dsimp only [q'];simpa using hq0,
   by
    dsimp only [q']
    by_cases h9:v.val=N
    ·simp only [show M≤ u.val by omega,↓reduceIte]
     rw [show (⟨M,by omega⟩:Fin (N+1))=u from fe (by dsimp only [M];omega),g1,
      show v=⟨N,x6 N⟩ from fe h9];exact hqN
    ·simp only [show ¬(M≤ u.val) by omega,↓reduceIte]
     rw [show (⟨M+(v.val-u.val),by omega⟩:Fin (N+1))=⟨N,x6 N⟩ from fe (by dsimp only [M];omega)];exact hqN,
   fun t=>?_⟩
  dsimp only [q']
  by_cases ht:t.val < u.val
  ·simp only [show t.val≤ u.val by omega,show t.val+1≤ u.val by omega,↓reduceIte];exact g0 ⟨t.val,by omega⟩
  ·by_cases g8:t.val=u.val
   ·simp only [show t.val≤ u.val by omega,show ¬(t.val+1≤ u.val) by omega,↓reduceIte]
    rw [show (⟨t.val,by omega⟩:Fin (N+1))=u from fe g8,g1,
     show (⟨t.val+1+(v.val-u.val),by omega⟩:Fin (N+1))=⟨v.val+1,by omega⟩ from fe (by dsimp only;omega)]
    exact g0 ⟨v.val,by omega⟩
   ·simp only [show ¬(t.val≤ u.val) by omega,show ¬(t.val+1≤ u.val) by omega,↓reduceIte]
    have:=g0 ⟨t.val+(v.val-u.val),by omega⟩;convert this using 2;exact fe (by dsimp only;omega)
 have f8:IP G N q:=by
  refine ⟨f9,fun i j=>?_⟩
  have g6:∀ u v:Fin (N+1),u.val≤ v.val→(G.Adj (q u) (q v)↔u.val+1=v.val):=by
   intro u v huv;constructor
   ·intro hadj;by_contra g7
    have g3:v.val-u.val≥2:=by
     by_contra hlt;have:u=v:=fe (by omega);rw [this] at hadj;exact G.loopless.irrefl _ hadj
    let M:=N-(v.val-u.val-1)
    let q':Fin (M+1)→V:=fun t=>
     if t.val≤ u.val then q ⟨t.val,by omega⟩ else q ⟨t.val+(v.val-u.val-1),by omega⟩
    refine g2 M (by omega) ⟨q',
     fun t=>by dsimp only [q'];split_ifs<;>exact hD _,
     by dsimp only [q'];simpa using hq0,
     by
      dsimp only [q'];simp only [show ¬(M≤ u.val) by omega,↓reduceIte]
      rw [show (⟨M+(v.val-u.val-1),by omega⟩:Fin (N+1))=⟨N,x6 N⟩ from fe (by dsimp only [M];omega)];exact hqN,
     fun t=>?_⟩
    dsimp only [q']
    by_cases ht:t.val < u.val
    ·simp only [show t.val≤ u.val by omega,show t.val+1≤ u.val by omega,↓reduceIte];exact g0 ⟨t.val,by omega⟩
    ·by_cases g8:t.val=u.val
     ·simp only [show t.val≤ u.val by omega,show ¬(t.val+1≤ u.val) by omega,↓reduceIte]
      convert hadj using 2;exact fe g8;exact fe (by dsimp only;omega)
     ·simp only [show ¬(t.val≤ u.val) by omega,show ¬(t.val+1≤ u.val) by omega,↓reduceIte]
      have:=g0 ⟨t.val+(v.val-u.val-1),by omega⟩;convert this using 2;exact fe (by dsimp only;omega)
   ·intro h1;have:=g0 ⟨u.val,by omega⟩;convert this using 2;exact fe h1.symm
  by_cases huv:i.val≤ j.val
  ·rw [g6 i j huv];omega
  ·rw [G.adj_comm,g6 j i (by omega)];omega
 exact ⟨N,q,hD,f8,hq0,hqN,g4,g5⟩
private lemma c5 {V:Type} {G:SimpleGraph V} {D:Set V}
 {a b:V} (ha:a∈D) (hb:b∈D) (hr:(G.induce D).Reachable ⟨a,ha⟩ ⟨b,hb⟩) :
 ∃ (L:ℕ) (q:Fin (L+1)→V),
  (∀ i,q i∈D)∧IP G L q∧q ⟨0,x5 L⟩=a∧q ⟨L,x6 L⟩=b:=by
 obtain ⟨L,q,hD,hq,h0,hL,_,_⟩:=q3
  (Set.singleton_subset_iff.mpr ha) (Set.singleton_subset_iff.mpr hb) ⟨a,rfl,b,rfl,hr⟩
 exact ⟨L,q,hD,hq,h0,hL⟩
private lemma c6 {V:Type} {G:SimpleGraph V} {D:Set V} {N:ℕ}
 {q:Fin (N+1)→V} (hD:∀ i,q i∈D) (hq:IP G N q) :
 (G.induce D).Reachable ⟨q ⟨0,x5 N⟩,hD _⟩ ⟨q ⟨N,x6 N⟩,hD _⟩:=by
 have hgo:∀ i:ℕ,(hi:i≤ N)→
  (G.induce D).Reachable ⟨q ⟨0,x5 N⟩,hD _⟩ ⟨q ⟨i,by omega⟩,hD _⟩:=by
  intro i;induction i with
  | zero=>intro _;exact rr _
  | succ i ih=>
   intro hi;exact (ih (by omega)).trans
    (ar ((hq.2 ⟨i,by omega⟩ ⟨i+1,by omega⟩).mpr (Ol rfl)))
 exact hgo N le_rfl
private lemma q6 {V:Type} {G:SimpleGraph V} {S T:Set V}
 (hST:S⊆T) {a b:V} (ha:a∈S) (hb:b∈S)
 (h:(G.induce S).Reachable ⟨a,ha⟩ ⟨b,hb⟩) :
 (G.induce T).Reachable ⟨a,hST ha⟩ ⟨b,hST hb⟩:=by
 have f8:∀ {pa pb:↥S},(G.induce S).Walk pa pb→
  (G.induce T).Reachable ⟨pa.1,hST pa.2⟩ ⟨pb.1,hST pb.2⟩:=by
  intro pa pb wk
  induction wk with
  | @nil p=>exact rr _
  | @cons p q r hpq _ ih=>
   exact (ar (G:=G.induce T)
    (u:=⟨p.1,hST p.2⟩) (v:=⟨q.1,hST q.2⟩) hpq).trans ih
 exact f8 h.some
private lemma q0 {V:Type} [Fintype V] [DecidableEq V]
 (H:SimpleGraph V) (T:Finset V) (h2:2≤ T.card)
 (hcn:∀ u (hu:u∈T) v (hv:v∈T),(H.induce (T:Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩) :
 ∃ (L:ℕ) (q:Fin (L+1)→V), 1≤ L∧
  (∀ i,q i∈T)∧IP H L q∧
  (∀ u (hu:u∈T.erase (q ⟨0,x5 L⟩)) v (hv:v∈T.erase (q ⟨0,x5 L⟩)),
   (H.induce ((T.erase (q ⟨0,x5 L⟩):Finset V):Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩)∧
  (∀ u (hu:u∈T.erase (q ⟨L,x6 L⟩)) v (hv:v∈T.erase (q ⟨L,x6 L⟩)),
   (H.induce ((T.erase (q ⟨L,x6 L⟩):Finset V):Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩)∧
  (∀ L':ℕ,∀ q':Fin (L'+1)→V,(∀ i,q' i∈T)→IP H L' q'→L'≤ L):=by
 classical
 let Valid:ℕ→Prop:=fun L=>∃ q:Fin (L+1)→V,(∀ i,q i∈T)∧IP H L q
 have g8:∀ L,Valid L→L≤ T.card:=fun L ⟨q,hqT,hq⟩=>by
  have l2:=Fintype.card_le_of_injective (fun i:Fin (L+1)=>(⟨q i,hqT i⟩:↥(T:Set V)))
   (fun i j h=>hq.1 (ca Subtype.val h))
  have l8:Fintype.card ↥(T:Set V)=T.card:=Fintype.card_coe T
  simp only [Fintype.card_fin,l8] at l2;omega
 have l5:Valid 1:=by
  obtain ⟨u,hu⟩:=card_pos.mp (by omega:0 < T.card)
  obtain ⟨v,hv⟩:=card_pos.mp (by rw [card_erase_of_mem hu];omega:0 < (T.erase u).card)
  obtain ⟨L,q,hqT,hq,h0,hL⟩:=c5 hu (u8 hv)
   (hcn u hu v (u8 hv))
  have hL1:1≤ L:=by
   by_contra h0';push Not at h0'
   have:q ⟨0,by omega⟩=q ⟨L,by omega⟩:=ca q (fe (by dsimp only;omega))
   rw [h0,hL] at this;exact Finset.ne_of_mem_erase hv this.symm
  exact ⟨fun i=>q ⟨i.val,by omega⟩,fun i=>hqT _,
   ⟨fun i j h=>fe (by have:=z9 (hq.1 h);dsimp only at this;omega),
    fun i j=>by rw [hq.2]⟩⟩
 let S:Finset ℕ:=(Finset.range (T.card+1)).filter fun L=>Valid L
 have g9:S.Nonempty:=⟨1,u4 ⟨mem_range.mpr (by omega),l5⟩⟩
 obtain ⟨L,hLS,l0⟩:=exists_max_image S id g9
 obtain ⟨q,hqT,hq⟩:=(u3 hLS).2
 have hL1:1≤ L:=by have:=l0 1 (u4 ⟨mem_range.mpr (by omega),l5⟩);dsimp only [id] at this;omega
 have l6:∀ L':ℕ,∀ q':Fin (L'+1)→V,(∀ i,q' i∈T)→IP H L' q'→L'≤ L:=
  fun L' q' hq'T hq'=>l0 L' (u4 ⟨mem_range.mpr (by have:=g8 L' ⟨q',hq'T,hq'⟩;omega),q',hq'T,hq'⟩)
 have f8:∀ (r:Fin (L+1)→V),(∀ i,r i∈T)→IP H L r→
  ∀ u (hu:u∈T.erase (r ⟨L,x6 L⟩)) v (hv:v∈T.erase (r ⟨L,x6 L⟩)),
   (H.induce ((T.erase (r ⟨L,x6 L⟩):Finset V):Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩:=by
  intro r hrT hr
  let z:=r ⟨L,x6 L⟩
  let TE:=T.erase z
  have g6:∀ u (hu:u∈TE),(H.induce (TE:Set V)).Reachable ⟨u,hu⟩
   ⟨r ⟨0,x5 L⟩,u5 ⟨fun h=>by have:=z9 (hr.1 h);dsimp only at this;omega,hrT _⟩⟩:=by
   intro u hu;by_contra hnr
   have huT:u∈T:=u8 hu
   obtain ⟨M,p,hpT,hp,hp0,hpM,_,h9⟩:=q3
    (G:=H) (D:=(T:Set V))
    (A:={w|∃ hw:w∈TE,(H.induce (TE:Set V)).Reachable ⟨u,hu⟩ ⟨w,hw⟩})
    (B:={w|∃ i:Fin (L+1),r i=w})
    (fun w ⟨hw,_⟩=>u8 hw) (fun w ⟨i,hi⟩=>hi ▸ hrT i)
    ⟨u,⟨hu,rr _⟩,r ⟨0,x5 L⟩,⟨⟨0,x5 L⟩,rfl⟩,
     hcn u huT _ (hrT _)⟩
   have hM1:1≤ M:=by
    by_contra h0;push Not at h0
    have heq:p ⟨0,by omega⟩=p ⟨M,by omega⟩:=ca p (fe (by dsimp only;omega))
    obtain ⟨i,hi⟩:=hpM
    rw [←heq] at hi
    have l7:=hp0.choose
    have l3:i.val < L:=by
     by_contra hge;push Not at hge
     have:p ⟨0,by omega⟩=z:=by rw [←hi];congr 1;exact fe (by dsimp only;omega)
     exact Finset.ne_of_mem_erase l7 this
    have g3:(H.induce (TE:Set V)).Reachable ⟨r ⟨i.val,by omega⟩,by simpa [hi] using l7⟩
     ⟨r ⟨0,x5 L⟩,u5 ⟨fun h=>by have:=z9 (hr.1 h);dsimp only at this;omega,hrT _⟩⟩:=by
     have:=c6 (G:=H) (D:=(TE:Set V))
      (q:=fun t:Fin (i.val+1)=>r ⟨i.val-t.val,by omega⟩)
      (fun t=>u5 ⟨fun h=>by have:=z9 (hr.1 h);dsimp only at this;omega,hrT _⟩)
      ⟨fun a b h=>fe (by have:=z9 (hr.1 h);dsimp only at this;omega),
       fun a b=>by rw [hr.2];dsimp only;constructor<;>(rintro (h|h)<;>first|(left;omega)|(right;omega))⟩
     simpa using this
    have l9:(⟨p ⟨0,by omega⟩,l7⟩:↥(TE:Set V))=⟨r ⟨i.val,by omega⟩,by simpa [hi] using l7⟩:=Subtype.ext hi.symm
    exact hnr (hp0.choose_spec.trans (l9 ▸ g3))
   have f9:p ⟨M-1,by omega⟩∈TE:=by
    refine u5 ⟨fun hz'=>?_,hpT _⟩
    exact h9 ⟨M-1,by omega⟩ (by dsimp only;omega) ⟨⟨L,x6 L⟩,hz'.symm⟩
   have g5:∃ i:Fin (L+1),H.Adj (p ⟨M-1,by omega⟩) (r i):=by
    obtain ⟨i,hi⟩:=hpM
    exact ⟨i,hi ▸ (hp.2 ⟨M-1,by omega⟩ ⟨M,by omega⟩).mpr (Or.inl (by dsimp only;omega))⟩
   by_cases l1:∀ i:Fin (L+1),H.Adj (p ⟨M-1,by omega⟩) (r i)→i.val=L
   ·
    have m2:H.Adj (r ⟨L,x6 L⟩) (p ⟨M-1,by omega⟩):=by
     obtain ⟨i,hi⟩:=g5
     have:i=⟨L,x6 L⟩:=fe (l1 i hi)
     exact (this ▸ hi).symm
    have l4:∀ i,p ⟨M-1,by omega⟩≠r i:=fun i h=>h9 ⟨M-1,by omega⟩ (by dsimp only;omega) ⟨i,h.symm⟩
    have m0:=b9 hr (p ⟨M-1,by omega⟩) l4 m2
     (fun i hi h=>by have:=l1 i h.symm;omega)
    have:=l6 (L+1) _ (fun i=>by split_ifs<;>first|exact hpT _|exact hrT _) m0
    omega
   ·
    push Not at l1
    obtain ⟨i,hi_adj,g7⟩:=l1
    have l3:i.val < L:=by have:=i.isLt;omega
    have g0:(H.induce (TE:Set V)).Reachable ⟨u,hu⟩ ⟨p ⟨M-1,by omega⟩,f9⟩:=by
     have g2:∀ k:ℕ,(hk:k≤ M-1)→p ⟨k,by omega⟩∈TE:=fun k hk=>
      u5 ⟨fun hz'=>h9 ⟨k,by omega⟩ (by dsimp only;omega) ⟨⟨L,x6 L⟩,hz'.symm⟩,hpT _⟩
     have hr1:=c6 (G:=H) (D:=(TE:Set V)) (N:=M-1)
      (q:=fun k:Fin (M-1+1)=>p ⟨k.val,by omega⟩)
      (fun k=>g2 k.val (by omega))
      ⟨fun a b h=>fe (by have:=z9 (hp.1 h);dsimp only at this;omega),
       fun a b=>by rw [hp.2]⟩
     exact hp0.choose_spec.trans hr1
    have g1:(H.induce (TE:Set V)).Reachable
     ⟨r i,u5 ⟨fun h=>by have:=z9 (hr.1 h);dsimp only at this;omega,hrT _⟩⟩
     ⟨r ⟨0,x5 L⟩,u5 ⟨fun h=>by have:=z9 (hr.1 h);dsimp only at this;omega,hrT _⟩⟩:=by
     have:=c6 (G:=H) (D:=(TE:Set V))
      (q:=fun t:Fin (i.val+1)=>r ⟨i.val-t.val,by omega⟩)
      (fun t=>u5 ⟨fun h=>by have:=z9 (hr.1 h);dsimp only at this;omega,hrT _⟩)
      ⟨fun a b h=>fe (by have:=z9 (hr.1 h);dsimp only at this;omega),
       fun a b=>by rw [hr.2];dsimp only;constructor<;>(rintro (h|h)<;>first|(left;omega)|(right;omega))⟩
     simpa using this
    have g4:(H.induce (TE:Set V)).Adj ⟨p ⟨M-1,by omega⟩,f9⟩ ⟨r i,u5 ⟨fun h=>by have:=z9 (hr.1 h);dsimp only at this;omega,hrT _⟩⟩:=hi_adj
    exact hnr (g0.trans ((ar g4).trans g1))
  intro u hu v hv;exact (g6 u hu).trans (g6 v hv).symm
 refine ⟨L,q,hL1,hqT,hq,?_,f8 q hqT hq,l6⟩
 have:=f8 (fun i=>q ⟨L-i.val,by omega⟩) (fun i=>hqT _) (b6 hq)
 have m1:(⟨L-L,by omega⟩:Fin (L+1))=⟨0,x5 L⟩:=fe (by dsimp only;omega)
 exact cast (by rw [m1]) this
theorem contract_specialEvenPair_inA {V:Type} {G:SimpleGraph V} {x y:V}
 (hA:IsInA G) (hsp:IsSpecialEvenPair G x y) :
 IsInA (contractGraph G x y):=by
 have qg:EvenPair G x y:=hsp.1
 let x':{w:V // w≠y}:=⟨x,qg.1⟩
 have n3:∀ {k:ℕ} (hk:2≤ k) (i₀:Fin k),∀ a b:Fin k,
  CA k ⟨(i₀.val+a.val) % k,mod_lt _ (by omega)⟩
   ⟨(i₀.val+b.val) % k,mod_lt _ (by omega)⟩↔CA k a b:=by
  intro k hk i₀ a b
  rw [←b0 hk,←b0 hk]
  have:NeZero k:=⟨by omega⟩
  have h1:∀ u v:Fin k,
   (⟨(i₀.val+u.val) % k,mod_lt _ (by omega)⟩:Fin k) -
   ⟨(i₀.val+v.val) % k,mod_lt _ (by omega)⟩=u-v:=fun u v=>by
   have hmk:∀ w:Fin k,(⟨(i₀.val+w.val) % k,mod_lt _ (by omega)⟩:Fin k)=i₀+w:=
    fun w=>fe (by simp [Fin.val_add])
   rw [hmk u,hmk v];exact add_sub_add_left_eq_sub u v i₀
  simp only [SimpleGraph.cycleGraph_adj',h1]
 have l3:∀ {k:ℕ} (i₀:Fin k),Injective
  (fun a:Fin k=>(⟨(i₀.val+a.val) % k,mod_lt _ (by have:=i₀.isLt;omega)⟩:Fin k)):=by
  intro k i₀ a b h
  have hv:=z9 h;dsimp only at hv
  have ha:=a.isLt;have hb:=b.isLt;have hi:=i₀.isLt
  by_cases ha':i₀.val+a.val < k<;>by_cases hb':i₀.val+b.val < k
  ·rw [x4 ha',x4 hb'] at hv;exact fe (by omega)
  ·rw [x4 ha',show i₀.val+b.val=(i₀.val+b.val-k)+k by omega,
    add_mod_right,x4 (by omega)] at hv;exact fe (by omega)
  ·rw [x4 hb',show i₀.val+a.val=(i₀.val+a.val-k)+k by omega,
    add_mod_right,x4 (by omega)] at hv;exact fe (by omega)
  ·rw [show i₀.val+a.val=(i₀.val+a.val-k)+k by omega,
    show i₀.val+b.val=(i₀.val+b.val-k)+k by omega,
    add_mod_right,add_mod_right,x4 (by omega),x4 (by omega)] at hv
   exact fe (by omega)
 have i6:IsBerge G:=y4 hA
 have m3:∀ k:ℕ, 5≤ k→Odd k→¬Nonempty (cycleGraph k ↪g contractGraph G x y):=by
  intro k hk hodd ⟨e⟩
  by_cases p7:∃ i:Fin k,e i=x'
  ·obtain ⟨i₀,hi₀⟩:=p7
   let qd:Fin k→Fin k:=fun a=>⟨(i₀.val+a.val) % k,mod_lt _ (by omega)⟩
   let b:Fin k→V:=fun a=>(e (qd a)).1
   have hb0:b ⟨0,by omega⟩=x:=by
    dsimp only [b,qd]
    rw [show (⟨(i₀.val+0) % k,mod_lt _ (by omega)⟩:Fin k)=i₀ from fe (by simpa using x4 i₀.isLt),hi₀]
   have m4:∀ a:Fin k,a.val≠0→b a≠x:=fun a ha heq=>by
    have h1:e (qd a)=e (qd ⟨0,by omega⟩):=Subtype.ext (by dsimp only [b] at heq hb0;rw [heq,hb0])
    have:=z9 (l3 i₀ (e.injective h1))
    dsimp only at this;omega
   have l9:∀ a:Fin k,b a≠y:=fun a=>(e (qd a)).2
   have r8:Injective b:=fun a₁ a₂ h=>l3 i₀ (e.injective (Subtype.ext h))
   have g7:∀ a₁ a₂:Fin k,a₁.val≠0→a₂.val≠0→(G.Adj (b a₁) (b a₂)↔CA k a₁ a₂):=by
    intro a₁ a₂ h1 h2
    rw [←w0 (z:=x) (w:=y) (m4 a₁ h1) (m4 a₂ h2),
     e.map_rel_iff,b0 (by omega),n3 (by omega) i₀]
   have l1:∀ a:Fin k,a.val≠0→((G.Adj x (b a)∨G.Adj y (b a))↔(a.val=1∨a.val=k-1)):=by
    intro a ha
    rw [←v9 (z:=x) (w:=y) hb0 (m4 a ha),
     e.map_rel_iff,b0 (by omega),n3 (by omega) i₀]
    unfold CA;dsimp only;have:=a.isLt
    constructor
    ·rintro (h|h|⟨_,h2⟩|⟨h1,_⟩)<;>first|(left;omega)|(right;omega)
    ·rintro (h|h)
     ·exact Ol (by omega)
     ·exact u9 (u9 (Ol ⟨rfl,by omega⟩))
   have r5:∀ a:Fin k, 2≤ a.val→a.val < k-1→¬G.Adj x (b a):=fun a h1 h2 hx=>by
    have:=(l1 a (by omega)).mp (Ol hx);omega
   have p8:∀ a:Fin k, 2≤ a.val→a.val < k-1→¬G.Adj y (b a):=fun a h1 h2 hy=>by
    have:=(l1 a (by omega)).mp (u9 hy);omega
   have i9:∀ z:V,(∀ a:Fin k,a.val≠0→b a≠z)→
    G.Adj z (b ⟨1,by omega⟩)→G.Adj z (b ⟨k-1,by omega⟩)→
    (∀ a:Fin k, 2≤ a.val→a.val < k-1→¬G.Adj z (b a))→False:=by
    intro z hzne hz1 hzL hzmid
    let p:Fin (k-2+1)→V:=fun i=>b ⟨i.val+1,by omega⟩
    exact w3 i6 (by omega) (by convert hodd using 1;omega) p
     ⟨fun i j h=>fe (by have:=z9 (r8 h);dsimp only at this;omega),
      fun i j=>by
       dsimp only [p]
       rw [g7 _ _ (by dsimp only;omega) (by dsimp only;omega)];unfold CA;dsimp only
       constructor
       ·rintro (h|h|⟨h1,_⟩|⟨h1,_⟩)<;>first|(left;omega)|(right;omega)
       ·rintro (h|h)<;>first|(left;omega)|(right;left;omega)⟩
     z (fun i=>(hzne _ (by dsimp only;omega)).symm) hz1
     (by convert hzL using 2;exact fe (by dsimp only;omega))
     (fun i hi0 hiL=>hzmid ⟨i.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega))
   have qn:∀ u v:V,EvenPair G u v→
    (∀ a:Fin k,a.val≠0→b a≠u)→(∀ a:Fin k,a.val≠0→b a≠v)→
    G.Adj u (b ⟨1,by omega⟩)→¬G.Adj v (b ⟨1,by omega⟩)→
    G.Adj v (b ⟨k-1,by omega⟩)→¬G.Adj u (b ⟨k-1,by omega⟩)→
    (∀ a:Fin k, 2≤ a.val→a.val < k-1→¬G.Adj u (b a))→
    (∀ a:Fin k, 2≤ a.val→a.val < k-1→¬G.Adj v (b a))→False:=by
    intro u v he' hbu hbv hu1 hv1 hvL huL hmu hmv
    let q:Fin (k-2+1)→V:=fun i=>b ⟨i.val+1,by omega⟩
    have hq:IP G (k-2) q:=
     ⟨fun i j h=>fe (by have:=z9 (r8 h);dsimp only at this;omega),
      fun i j=>by
       dsimp only [q]
       rw [g7 _ _ (by dsimp only;omega) (by dsimp only;omega)];unfold CA;dsimp only
       constructor
       ·rintro (h|h|⟨h1,_⟩|⟨h1,_⟩)<;>first|(left;omega)|(right;omega)
       ·rintro (h|h)<;>first|(left;omega)|(right;left;omega)⟩
    have hq1:=b8 hq u (fun i=>(hbu _ (by dsimp only;omega)).symm) hu1
     (fun i hi=>by
      by_cases hL:i.val=k-2
      ·dsimp only [q];exact (fe (by dsimp only;omega):(⟨i.val+1,by omega⟩:Fin k)=⟨k-1,by omega⟩).symm ▸ huL
      ·exact hmu ⟨i.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega))
    have hq2:=b9 hq1 v
     (fun i=>by split_ifs;exact he'.1.symm;exact (hbv _ (by dsimp only;omega)).symm)
     (by simp only [show k-2+1≠0 by omega,↓reduceDIte];convert hvL.symm using 2;exact fe (by dsimp only;omega))
     (fun i hi=>by
      split_ifs with h0
      ·exact he'.2.1
      ·by_cases h1:i.val=1
       ·dsimp only [q];exact fun h=>hv1 (by have hi':(⟨i.val-1+1,by omega⟩:Fin k)=⟨1,by omega⟩:=fe (by dsimp only;omega);exact (hi' ▸ h).symm)
       ·exact fun h=>hmv ⟨i.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (by dsimp only [q] at h;have h':(⟨i.val-1+1,by omega⟩:Fin k)=⟨i.val,by omega⟩:=fe (by dsimp only;omega);exact (h' ▸ h).symm))
    have e4:=he'.2.2 (k-2+1+1) _ hq2
     (by simp) (by simp)
    rw [even_iff] at e4;rw [odd_iff] at hodd;omega
   have a9:=(l1 ⟨1,by omega⟩ (by dsimp only;omega)).mpr (Or.inl rfl)
   have e0:=(l1 ⟨k-1,by omega⟩ (by dsimp only;omega)).mpr (Or.inr rfl)
   by_cases hx1:G.Adj x (b ⟨1,by omega⟩)
   ·by_cases hxL:G.Adj x (b ⟨k-1,by omega⟩)
    ·exact i9 x m4 hx1 hxL r5
    ·have hyL:=e0.resolve_left hxL
     by_cases hy1:G.Adj y (b ⟨1,by omega⟩)
     ·exact i9 y (fun a _=>l9 a) hy1 hyL p8
     ·exact qn x y qg m4 (fun a _=>l9 a) hx1 hy1 hyL hxL r5 p8
   ·have hy1:=a9.resolve_left hx1
    by_cases hyL:G.Adj y (b ⟨k-1,by omega⟩)
    ·exact i9 y (fun a _=>l9 a) hy1 hyL p8
    ·have hxL:=e0.resolve_right hyL
     exact qn y x (w1 qg) (fun a _=>l9 a) m4 hy1 hx1 hxL hyL p8 r5
  ·push Not at p7
   refine hA.1 k hk hodd ⟨⟨⟨fun i=>(e i).1,fun i j h=>e.injective (Subtype.ext h)⟩,fun {i j}=>?_⟩⟩
   change G.Adj (e i).1 (e j).1↔(cycleGraph k).Adj i j
   rw [←w0 (z:=x) (w:=y) (fun h=>p7 i (Subtype.ext h))
    (fun h=>p7 j (Subtype.ext h)),e.map_rel_iff]
 refine ⟨m3,?_,?_⟩
 ·
  intro k hk ⟨e⟩
  by_cases p7:∃ i:Fin k,e i=x'
  ·obtain ⟨i₀,hi₀⟩:=p7
   let qd:Fin k→Fin k:=fun a=>⟨(i₀.val+a.val) % k,mod_lt _ (by omega)⟩
   let a:Fin k→V:=fun t=>(e (qd t)).1
   have ha0:a ⟨0,by omega⟩=x:=by
    dsimp only [a,qd]
    rw [show (⟨(i₀.val+0) % k,mod_lt _ (by omega)⟩:Fin k)=i₀ from fe (by simpa using x4 i₀.isLt),hi₀]
   have m8:∀ t:Fin k,t.val≠0→a t≠x:=fun t ht heq=>by
    have h1:e (qd t)=e (qd ⟨0,by omega⟩):=Subtype.ext (by dsimp only [a] at heq ha0;rw [heq,ha0])
    have:=z9 (l3 i₀ (e.injective h1))
    dsimp only at this;omega
   have l8:∀ t:Fin k,a t≠y:=fun t=>(e (qd t)).2
   have r7:Injective a:=fun t₁ t₂ h=>l3 i₀ (e.injective (Subtype.ext h))
   have qw:∀ t₁ t₂:Fin k,t₁.val≠0→t₂.val≠0→t₁≠t₂→
    (G.Adj (a t₁) (a t₂)↔¬CA k t₁ t₂):=by
    intro t₁ t₂ h1 h2 hne
    have o7:qd t₁≠qd t₂:=fun h=>hne (l3 i₀ h)
    rw [←w0 (z:=x) (w:=y) (m8 t₁ h1) (m8 t₂ h2),
     e.map_rel_iff,compl_adj,b0 (by omega),n3 (by omega) i₀]
    simp [o7]
   have l4:∀ t:Fin k,t.val≠0→
    ((G.Adj x (a t)∨G.Adj y (a t))↔(2≤ t.val∧t.val≤ k-2)):=by
    intro t ht
    have o9:qd ⟨0,by omega⟩≠qd t:=fun h=>ht (z9 (l3 i₀ h)).symm
    rw [←v9 (z:=x) (w:=y) ha0 (m8 t ht),
     e.map_rel_iff,compl_adj,b0 (by omega),n3 (by omega) i₀]
    simp only [ne_eq,CA,true_and,not_or,not_and];have:=t.isLt
    constructor
    ·rintro ⟨_,h2,h3,h4⟩;omega
    ·rintro ⟨h1,h2⟩;exact ⟨o9,by omega,fun _=>by omega,by omega⟩
   have n6:¬G.Adj x (a ⟨1,by omega⟩):=fun h=>by have:=(l4 ⟨1,by omega⟩ (by dsimp only;omega)).mp (Or.inl h);dsimp only at this;omega
   have r3:¬G.Adj y (a ⟨1,by omega⟩):=fun h=>by have:=(l4 ⟨1,by omega⟩ (by dsimp only;omega)).mp (Or.inr h);dsimp only at this;omega
   have n4:¬G.Adj x (a ⟨k-1,by omega⟩):=fun h=>by have:=(l4 ⟨k-1,by omega⟩ (by dsimp only;omega)).mp (Or.inl h);dsimp only at this;omega
   have s5:¬G.Adj y (a ⟨k-1,by omega⟩):=fun h=>by have:=(l4 ⟨k-1,by omega⟩ (by dsimp only;omega)).mp (Or.inr h);dsimp only at this;omega
   have jq:∀ z:V,(∀ t:Fin k,t.val≠0→a t≠z)→
    ¬G.Adj z (a ⟨1,by omega⟩)→¬G.Adj z (a ⟨k-1,by omega⟩)→
    (∀ t:Fin k, 2≤ t.val→t.val≤ k-2→G.Adj z (a t))→False:=by
    intro z hzne hz1 hzL hzmid
    let p:Fin (k-2+1)→V:=fun i=>a ⟨i.val+1,by omega⟩
    exact q9 hA (by omega) p
     ⟨fun i j h=>fe (by have:=z9 (r7 h);dsimp only at this;omega),
      fun i j=>by
       by_cases hij:i=j
       ·subst hij;simp
       ·have hne:(⟨i.val+1,by omega⟩:Fin k)≠⟨j.val+1,by omega⟩:=fun h=>hij (fe (by have:=z9 h;dsimp only at this;omega))
        have hna:=qw ⟨i.val+1,by omega⟩ ⟨j.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) hne
        simp only [compl_adj,show p i≠p j from fun h=>hij (fe (by have:=z9 (r7 h);dsimp only at this;omega)),ne_eq,not_false_eq_true,true_and]
        rw [hna];unfold CA;dsimp only;rw [not_not]
        exact ⟨by rintro (h|h|⟨h1,_⟩|⟨h1,_⟩)<;>first|(exact Ol (by omega))|(exact u9 (by omega)),by rintro (h|h)<;>first|(exact Ol (by omega))|(exact u9 (Ol (by omega)))⟩⟩
     z (fun i=>(hzne _ (by dsimp only;omega)).symm) hz1
     (by dsimp only [p];exact (fe (by dsimp only;omega):(⟨k-2+1,by omega⟩:Fin k)=⟨k-1,by omega⟩).symm ▸ hzL)
     (fun i hi0 hiL=>hzmid ⟨i.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega))
   have o3:∃ i:Fin k, 2≤ i.val∧i.val≤ k-2∧G.Adj x (a i)∧¬G.Adj y (a i):=by
    by_contra i5;push Not at i5
    exact jq y (fun t _=>l8 t) r3 s5 fun t h1 h2=>
     ((l4 t (by omega)).mpr ⟨h1,h2⟩).elim (i5 t h1 h2) id
   have i7:∃ j:Fin k, 2≤ j.val∧j.val≤ k-2∧G.Adj y (a j)∧¬G.Adj x (a j):=by
    by_contra i5;push Not at i5
    exact jq x m8 n6 n4 fun t h1 h2=>
     ((l4 t (by omega)).mpr ⟨h1,h2⟩).elim id (i5 t h1 h2)
   have jk:∀ u v:V,EvenPair G u v→
    (∀ t:Fin k,t.val≠0→a t≠u)→(∀ t:Fin k,t.val≠0→a t≠v)→
    ∀ i j:Fin k, 2≤ i.val→i.val+2≤ j.val→j.val≤ k-2→
    G.Adj u (a i)→¬G.Adj v (a i)→G.Adj v (a j)→¬G.Adj u (a j)→False:=by
    intro u v he' hau hav i j hi hgap hj hui hvi hvj huj
    have m5:=(qw i j (by omega) (by omega) (fun h=>by have:=z9 h;omega)).mpr (by unfold CA;omega)
    have hp:=c4 u (a i) (a j) v he'.1 (hav i (by omega)) (hau j (by omega)).symm
     hui m5 hvj.symm huj he'.2.1 (fun h=>hvi h.symm)
    have:=he'.2.2 3 ![u,a i,a j,v] hp rfl rfl
    rw [even_iff] at this;omega
   obtain ⟨i,hi1,hi2,hxi,jb⟩:=o3
   obtain ⟨j,hj1,hj2,hyj,hxj⟩:=i7
   have p5:i.val≠j.val:=fun h=>hxj (by rwa [show j=i from fe h.symm])
   have qt:∀ u v:V,IsSpecialEvenPair G u v→
    (∀ t:Fin k,t.val≠0→a t≠u)→(∀ t:Fin k,t.val≠0→a t≠v)→
    ¬G.Adj u (a ⟨1,by omega⟩)→¬G.Adj v (a ⟨1,by omega⟩)→
    ¬G.Adj u (a ⟨k-1,by omega⟩)→¬G.Adj v (a ⟨k-1,by omega⟩)→
    (∀ t:Fin k, 2≤ t.val→t.val≤ k-2→G.Adj u (a t)∨G.Adj v (a t))→
    ∀ i' j':Fin k, 2≤ i'.val→i'.val < j'.val→j'.val≤ k-2→
    G.Adj u (a i')→¬G.Adj v (a i')→G.Adj v (a j')→¬G.Adj u (a j')→False:=by
    intro u v hsp' hau hav hu1 hv1 huL hvL hcov i' j' hi' hlt hj' hui' hvi' hvj' huj'
    by_cases hgap:i'.val+2≤ j'.val
    ·exact jk u v hsp'.1 hau hav i' j' hi' hgap hj' hui' hvi' hvj' huj'
    ·have e5:j'.val=i'.val+1:=by omega
     by_cases hk5:k=5
     ·subst hk5
      have o6:i'=⟨2,by omega⟩:=fe (by dsimp only;omega)
      have qz:j'=⟨3,by omega⟩:=fe (by dsimp only;omega)
      rw [o6] at hui' hvi';rw [qz] at hvj' huj'
      let a1:=a ⟨1,by omega⟩;let a2:=a ⟨2,by omega⟩
      let a3:=a ⟨3,by omega⟩;let a4:=a ⟨4,by omega⟩
      have h24:=(qw ⟨2,by omega⟩ ⟨4,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (by intro h;have:=z9 h;simp at this)).mpr (by unfold CA;simp)
      have qf:=(qw ⟨4,by omega⟩ ⟨1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (by intro h;have:=z9 h;simp at this)).mpr (by unfold CA;simp)
      have h13:=(qw ⟨1,by omega⟩ ⟨3,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (by intro h;have:=z9 h;simp at this)).mpr (by unfold CA;simp)
      have jf:¬G.Adj a2 a1:=fun h=>((qw ⟨2,by omega⟩ ⟨1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (by intro h;have:=z9 h;simp at this)).mp h) (by unfold CA;simp)
      have h23:¬G.Adj a2 a3:=fun h=>((qw ⟨2,by omega⟩ ⟨3,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (by intro h;have:=z9 h;simp at this)).mp h) (by unfold CA;simp)
      have qc:¬G.Adj a4 a3:=fun h=>((qw ⟨4,by omega⟩ ⟨3,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (by intro h;have:=z9 h;simp at this)).mp h) (by unfold CA;simp)
      have t6:Injective ![u,a2,a4,a1,a3,v]:=fun p q hpq=>by
       have hne:∀ s t:Fin 5,s≠t→a s≠a t:=fun s t hst he=>hst (r7 he)
       fin_cases p<;>fin_cases q
       all_goals first
        | rfl
        | exact absurd hpq hsp'.1.1
        | exact absurd hpq.symm hsp'.1.1
        | exact absurd hpq.symm (hau _ (by simp))
        | exact absurd hpq (hau _ (by simp))
        | exact absurd hpq.symm (hav _ (by simp))
        | exact absurd hpq (hav _ (by simp))
        | exact absurd hpq (hne _ _ (by simp))
      have hp:=k0 u a2 a4 a1 a3 v t6 hui' h24 qf h13 hvj'.symm
       huL hu1 huj' hsp'.1.2.1 jf h23 (fun h=>hvi' h.symm) qc (fun h=>hvL h.symm) (fun h=>hv1 h.symm)
      have:=hsp'.1.2.2 5 ![u,a2,a4,a1,a3,v] hp rfl rfl
      rw [even_iff] at this;omega
     ·by_cases qo:k=6
      ·subst qo
       have r9:∀ (u0 v0:V) (b:Fin 6→V),IsSpecialEvenPair G u0 v0→
        Injective b→
        (∀ t₁ t₂:Fin 6,t₁.val≠0→t₂.val≠0→t₁≠t₂→(G.Adj (b t₁) (b t₂)↔¬CA 6 t₁ t₂))→
        (∀ t:Fin 6,t.val≠0→b t≠u0)→(∀ t:Fin 6,t.val≠0→b t≠v0)→
        ¬G.Adj u0 (b ⟨1,by decide⟩)→¬G.Adj v0 (b ⟨1,by decide⟩)→
        ¬G.Adj u0 (b ⟨5,by decide⟩)→¬G.Adj v0 (b ⟨5,by decide⟩)→
        (G.Adj u0 (b ⟨4,by decide⟩)∨G.Adj v0 (b ⟨4,by decide⟩))→
        G.Adj u0 (b ⟨2,by decide⟩)→¬G.Adj v0 (b ⟨2,by decide⟩)→
        G.Adj v0 (b ⟨3,by decide⟩)→¬G.Adj u0 (b ⟨3,by decide⟩)→False:=by
        intro u0 v0 b hsp0 r8 hb_adj hbu hbv hbu1 hbv1 hbu5 hbv5 hb4_or hbu2 hbv2 hbv3 hbu3
        let b1:=b ⟨1,by decide⟩;let b2:=b ⟨2,by decide⟩;let b3:=b ⟨3,by decide⟩
        let b4:=b ⟨4,by decide⟩;let b5:=b ⟨5,by decide⟩
        by_cases i8:G.Adj v0 b4
        ·by_cases o4:G.Adj u0 b4
         ·have qa:=(hb_adj ⟨4,by decide⟩ ⟨2,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
          have h25:=(hb_adj ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
          have qi:=(hb_adj ⟨5,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
          have h45:¬G.Adj b4 b5:=fun h=>((hb_adj ⟨4,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide)).mp h) (by unfold CA;decide)
          have qc:¬G.Adj b4 b3:=fun h=>((hb_adj ⟨4,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide)).mp h) (by unfold CA;decide)
          have h23:¬G.Adj b2 b3:=fun h=>((hb_adj ⟨2,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide)).mp h) (by unfold CA;decide)
          have t6:Injective ![b4,b2,b5,b3,v0]:=fun p q hpq=>by
           have hne:∀ s t:Fin 6,s≠t→b s≠b t:=fun s t hst he=>hst (r8 he)
           fin_cases p<;>fin_cases q
           all_goals first
            | rfl
            | exact absurd hpq (hbv _ (by decide))
            | exact absurd hpq.symm (hbv _ (by decide))
            | exact absurd hpq (hne _ _ (by decide))
          exact k5 i6 b4 b2 b5 b3 v0 t6 qa h25 qi hbv3.symm i8
           h45 qc h23 (fun h=>hbv2 h.symm) (fun h=>hbv5 h.symm)
         ·have l7:=(hb_adj ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
          have hp:=c4 u0 b2 b4 v0 hsp0.1.1 (hbv ⟨2,by decide⟩ (by decide)) (hbu ⟨4,by decide⟩ (by decide)).symm
           hbu2 l7 i8.symm o4 hsp0.1.2.1 (fun h=>hbv2 h.symm)
          have:=hsp0.1.2.2 3 ![u0,b2,b4,v0] hp rfl rfl
          rw [even_iff] at this;omega
        ·have o4:G.Adj u0 b4:=hb4_or.resolve_right i8
         have h24:=(hb_adj ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
         have h25:=(hb_adj ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
         have qf:=(hb_adj ⟨4,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
         have jd:=(hb_adj ⟨5,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
         have qi:=(hb_adj ⟨5,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
         have h13:=(hb_adj ⟨1,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide)).mpr (by unfold CA;decide)
         have jf:¬G.Adj b2 b1:=fun h=>((hb_adj ⟨2,by decide⟩ ⟨1,by decide⟩ (by decide) (by decide) (by decide)).mp h) (by unfold CA;decide)
         have h45:¬G.Adj b4 b5:=fun h=>((hb_adj ⟨4,by decide⟩ ⟨5,by decide⟩ (by decide) (by decide) (by decide)).mp h) (by unfold CA;decide)
         have h23:¬G.Adj b2 b3:=fun h=>((hb_adj ⟨2,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide)).mp h) (by unfold CA;decide)
         have qc:¬G.Adj b4 b3:=fun h=>((hb_adj ⟨4,by decide⟩ ⟨3,by decide⟩ (by decide) (by decide) (by decide)).mp h) (by unfold CA;decide)
         have t7:∀ s t:Fin 6,s≠t→b s≠b t:=fun s t hst he=>hst (r8 he)
         exact hsp0.2 ⟨{
          L1:=0,L2:=1,L3:=1,L4:=1,hL3:=le_rfl,hL4:=le_rfl,
          s1:=![u0],s2:=![v0,b3],s3:=![b2,b5],s4:=![b4,b1],
          hs1:=⟨fun p q _=>by fin_cases p;fin_cases q;rfl,fun p q=>by fin_cases p;fin_cases q;simp⟩,
          hs2:=⟨fun p q h=>by fin_cases p<;>fin_cases q<;>first|rfl|exact absurd h.symm (hbv ⟨3,by decide⟩ (by decide))|exact absurd h (hbv ⟨3,by decide⟩ (by decide)),
           fun p q=>by
            fin_cases p<;>fin_cases q
            ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩
            ·exact ⟨fun _=>by simp,fun _=>hbv3⟩
            ·exact ⟨fun _=>by simp,fun _=>hbv3.symm⟩
            ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩⟩,
          hs3:=⟨fun p q h=>by fin_cases p<;>fin_cases q<;>first|rfl|exact absurd h (t7 ⟨2,by decide⟩ ⟨5,by decide⟩ (by decide))|exact absurd h (t7 ⟨5,by decide⟩ ⟨2,by decide⟩ (by decide)),
           fun p q=>by
            fin_cases p<;>fin_cases q
            ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩
            ·exact ⟨fun _=>by simp,fun _=>h25⟩
            ·exact ⟨fun _=>by simp,fun _=>h25.symm⟩
            ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩⟩,
          hs4:=⟨fun p q h=>by fin_cases p<;>fin_cases q<;>first|rfl|exact absurd h (t7 ⟨4,by decide⟩ ⟨1,by decide⟩ (by decide))|exact absurd h (t7 ⟨1,by decide⟩ ⟨4,by decide⟩ (by decide)),
           fun p q=>by
            fin_cases p<;>fin_cases q
            ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩
            ·exact ⟨fun _=>by simp,fun _=>qf⟩
            ·exact ⟨fun _=>by simp,fun _=>qf.symm⟩
            ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩⟩,
          ha0:=rfl,hb0:=rfl,
          hd12:=fun p q=>by fin_cases p;fin_cases q;exact hsp0.1.1;exact (hbu ⟨3,by decide⟩ (by decide)).symm,
          hd13:=fun p q=>by fin_cases p;fin_cases q;exact (hbu ⟨2,by decide⟩ (by decide)).symm;exact (hbu ⟨5,by decide⟩ (by decide)).symm,
          hd14:=fun p q=>by fin_cases p;fin_cases q;exact (hbu ⟨4,by decide⟩ (by decide)).symm;exact (hbu ⟨1,by decide⟩ (by decide)).symm,
          hd23:=fun p q=>by fin_cases p<;>fin_cases q<;>first|exact (hbv ⟨2,by decide⟩ (by decide)).symm|exact (hbv ⟨5,by decide⟩ (by decide)).symm|exact t7 ⟨3,by decide⟩ ⟨2,by decide⟩ (by decide)|exact t7 ⟨3,by decide⟩ ⟨5,by decide⟩ (by decide),
          hd24:=fun p q=>by fin_cases p<;>fin_cases q<;>first|exact (hbv ⟨4,by decide⟩ (by decide)).symm|exact (hbv ⟨1,by decide⟩ (by decide)).symm|exact t7 ⟨3,by decide⟩ ⟨4,by decide⟩ (by decide)|exact t7 ⟨3,by decide⟩ ⟨1,by decide⟩ (by decide),
          hd34:=fun p q=>by fin_cases p<;>fin_cases q<;>first|exact t7 ⟨2,by decide⟩ ⟨4,by decide⟩ (by decide)|exact t7 ⟨2,by decide⟩ ⟨1,by decide⟩ (by decide)|exact t7 ⟨5,by decide⟩ ⟨4,by decide⟩ (by decide)|exact t7 ⟨5,by decide⟩ ⟨1,by decide⟩ (by decide),
          ha12:=fun p q=>by fin_cases p;fin_cases q;exact hsp0.1.2.1;exact hbu3,
          ha13:=fun p q=>by fin_cases p;fin_cases q<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one,one_ne_zero,and_self,and_false,iff_true,iff_false]<;>first|exact hbu2|exact hbu5,
          ha14:=fun p q=>by fin_cases p;fin_cases q<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one,one_ne_zero,and_self,and_false,iff_true,iff_false]<;>first|exact o4|exact hbu1,
          ha23:=fun p q=>by fin_cases p<;>fin_cases q<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one,zero_ne_one,and_self,and_false,false_and,iff_true,iff_false]<;>first|exact hbv2|exact hbv5|exact qi.symm|exact (fun h=>h23 h.symm),
          ha24:=fun p q=>by fin_cases p<;>fin_cases q<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one,zero_ne_one,and_self,and_false,false_and,iff_true,iff_false]<;>first|exact i8|exact hbv1|exact h13.symm|exact (fun h=>qc h.symm),
          ha34:=fun p q=>by fin_cases p<;>fin_cases q<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one,one_ne_zero,zero_ne_one,and_self,and_false,false_and,or_false,false_or,iff_true,iff_false]<;>first|exact h24|exact jf|exact jd|exact (fun h=>h45 h.symm)},Or.inr le_rfl⟩
       by_cases e9:i'.val=2
       ·have o6:i'=⟨2,by decide⟩:=fe e9
        have qz:j'=⟨3,by decide⟩:=fe (by dsimp only;omega)
        rw [o6] at hui' hvi';rw [qz] at hvj' huj'
        exact r9 u v a hsp' r7 qw hau hav hu1 hv1 huL hvL
         (hcov ⟨4,by decide⟩ (by decide) (by decide)) hui' hvi' hvj' huj'
       ·have o0:i'=⟨3,by decide⟩:=fe (by dsimp only;omega)
        have qx:j'=⟨4,by decide⟩:=fe (by dsimp only;omega)
        rw [o0] at hui' hvi';rw [qx] at hvj' huj'
        let qk:Fin 6→Fin 6:=fun t=>⟨(6-t.val) % 6,mod_lt _ (by decide)⟩
        have l0:Injective qk:=fun p q h=>by
         have hv:=z9 h;dsimp only [qk] at hv;have hp:=p.isLt;have hq:=q.isLt
         fin_cases p<;>fin_cases q<;>first|rfl|(dsimp only at hv;omega)
        have l6:∀ t₁ t₂:Fin 6,CA 6 (qk t₁) (qk t₂)↔CA 6 t₁ t₂:=fun t₁ t₂=>by
         revert t₁ t₂;unfold CA;decide
        have l2:∀ t:Fin 6,t.val≠0→(qk t).val≠0:=fun t ht=>by
         dsimp only [qk];fin_cases t<;>first|exact absurd rfl ht|(dsimp only;omega)
        exact r9 v u (fun t=>a (qk t)) (j5 hsp') (r7.comp l0)
         (fun t₁ t₂ h1 h2 hne=>by
          rw [qw (qk t₁) (qk t₂) (l2 t₁ h1) (l2 t₂ h2) (fun h=>hne (l0 h)),l6])
         (fun t ht=>hav (qk t) (l2 t ht))
         (fun t ht=>hau (qk t) (l2 t ht))
         hvL huL hv1 hu1
         ((hcov ⟨2,by decide⟩ (by decide) (by decide)).symm)
         hvj' huj' hui' hvi'
      ·
       have qp:7≤ k:=by omega
       by_cases e9:i'.val=2
       ·have e8:j'.val=3:=by omega
        have hlen:3≤ k-4:=by omega
        let sub:Fin (k-4+1)→V:=fun t=>a ⟨t.val+3,by omega⟩
        exact q9 hA hlen sub
         ⟨fun p q h=>fe (by have:=z9 (r7 h);dsimp only at this;omega),
          fun p q=>by
           by_cases hpq:p=q
           ·subst hpq;simp
           ·have hne:(⟨p.val+3,by omega⟩:Fin k)≠⟨q.val+3,by omega⟩:=fun h=>hpq (fe (by have:=z9 h;dsimp only at this;omega))
            have hna:=qw ⟨p.val+3,by omega⟩ ⟨q.val+3,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) hne
            simp only [compl_adj,show sub p≠sub q from fun h=>hpq (fe (by have:=z9 (r7 h);dsimp only at this;omega)),ne_eq,not_false_eq_true,true_and]
            rw [hna];unfold CA;dsimp only;omega⟩
         u (fun t=>(hau _ (by dsimp only;omega)).symm)
         (by dsimp only [sub];exact (fe (by dsimp only;omega):(⟨0+3,by omega⟩:Fin k)=j').symm ▸ huj')
         (by dsimp only [sub];exact (fe (by dsimp only;omega):(⟨k-4+3,by omega⟩:Fin k)=⟨k-1,by omega⟩).symm ▸ huL)
         (fun t ht0 htL=>by
          by_contra hnu
          have hvt:=(hcov ⟨t.val+3,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)).resolve_left hnu
          exact jk u v hsp'.1 hau hav i' ⟨t.val+3,by omega⟩ (by omega) (by dsimp only;omega) (by dsimp only;omega) hui' hvi' hvt hnu)
       ·have e7:3≤ i'.val:=by omega
        have f8:∀ (w:V) (m:Fin k), 3≤ m.val→m.val≤ k-3→
         (∀ t:Fin k,t.val≠0→a t≠w)→
         ¬G.Adj w (a ⟨1,by omega⟩)→¬G.Adj w (a ⟨k-1,by omega⟩)→¬G.Adj w (a m)→
         (∀ t:Fin k, 2≤ t.val→t.val≤ k-2→t≠m→G.Adj w (a t))→False:=by
         intro w m hm1 hm2 hwne hw1 hwL hwm hw_oth
         by_cases qe:4≤ m.val
         ·let sub:Fin (m.val-1+1)→V:=fun t=>a ⟨t.val+1,by omega⟩
          exact q9 hA (by omega) sub
           ⟨fun p q h=>fe (by have:=z9 (r7 h);dsimp only at this;omega),
            fun p q=>by
             by_cases hpq:p=q
             ·subst hpq;simp
             ·have hne:(⟨p.val+1,by omega⟩:Fin k)≠⟨q.val+1,by omega⟩:=fun h=>hpq (fe (by have:=z9 h;dsimp only at this;omega))
              have hna:=qw ⟨p.val+1,by omega⟩ ⟨q.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) hne
              simp only [compl_adj,show sub p≠sub q from fun h=>hpq (fe (by have:=z9 (r7 h);dsimp only at this;omega)),ne_eq,not_false_eq_true,true_and]
              rw [hna];unfold CA;dsimp only;omega⟩
           w (fun t=>(hwne _ (by dsimp only;omega)).symm) hw1
           (by dsimp only [sub];exact (fe (by dsimp only;omega):(⟨m.val-1+1,by omega⟩:Fin k)=m).symm ▸ hwm)
           (fun t ht0 htL=>hw_oth ⟨t.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (fun h=>by have:=z9 h;dsimp only at this;omega))
         ·let sub:Fin (k-1-m.val+1)→V:=fun t=>a ⟨m.val+t.val,by omega⟩
          exact q9 hA (by omega) sub
           ⟨fun p q h=>fe (by have:=z9 (r7 h);dsimp only at this;omega),
            fun p q=>by
             by_cases hpq:p=q
             ·subst hpq;simp
             ·have hne:(⟨m.val+p.val,by omega⟩:Fin k)≠⟨m.val+q.val,by omega⟩:=fun h=>hpq (fe (by have:=z9 h;dsimp only at this;omega))
              have hna:=qw ⟨m.val+p.val,by omega⟩ ⟨m.val+q.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) hne
              simp only [compl_adj,show sub p≠sub q from fun h=>hpq (fe (by have:=z9 (r7 h);dsimp only at this;omega)),ne_eq,not_false_eq_true,true_and]
              rw [hna];unfold CA;dsimp only;omega⟩
           w (fun t=>(hwne _ (by dsimp only;omega)).symm)
           (by dsimp only [sub];exact (fe (by dsimp only;omega):(⟨m.val+0,by omega⟩:Fin k)=m).symm ▸ hwm)
           (by dsimp only [sub];exact (fe (by dsimp only;omega):(⟨m.val+(k-1-m.val),by omega⟩:Fin k)=⟨k-1,by omega⟩).symm ▸ hwL)
           (fun t ht0 htL=>hw_oth ⟨m.val+t.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) (fun h=>by have:=z9 h;dsimp only at this;omega))
        by_cases p6:∀ t:Fin k,j'.val+1≤ t.val→t.val≤ k-2→G.Adj v (a t)
        ·exact f8 v i' e7 (by omega) hav hv1 hvL hvi' fun t ht1 ht2 htne=>by
          by_cases qy:t.val < i'.val
          ·by_contra hnv
           have qs:=(hcov t ht1 ht2).resolve_right hnv
           exact jk u v hsp'.1 hau hav t j' ht1 (by omega) hj' qs hnv hvj' huj'
          ·by_cases e6:t.val=j'.val
           ·exact (show t=j' from fe e6) ▸ hvj'
           ·have o7:t.val≠i'.val:=fun h=>htne (fe h)
            exact p6 t (by omega) ht2
        ·push Not at p6
         obtain ⟨t2,ht2a,ht2b,t4⟩:=p6
         have qj:G.Adj u (a t2):=(hcov t2 (by omega) ht2b).resolve_right t4
         have p4:t2.val=j'.val+1:=by
          by_contra o7
          exact jk v u (w1 hsp'.1) hav hau j' t2 (by omega) (by omega) ht2b hvj' huj' qj t4
         exact f8 u j' (by omega) (by omega) hau hu1 huL huj' fun t ht1 ht2 htne=>by
          by_cases qy:t.val < i'.val
          ·by_contra hnu
           have hvt:=(hcov t ht1 ht2).resolve_left hnu
           exact jk v u (w1 hsp'.1) hav hau t t2 ht1 (by omega) ht2b hvt hnu qj t4
          ·by_cases o8:t.val=i'.val
           ·exact (show t=i' from fe o8) ▸ hui'
           ·by_cases qq:t.val=j'.val+1
            ·exact (show t=t2 from fe (by omega)) ▸ qj
            ·by_contra hnu
             have o7:t.val≠j'.val:=fun h=>htne (fe h)
             have hvt:=(hcov t ht1 ht2).resolve_left hnu
             exact jk u v hsp'.1 hau hav i' t hi' (by omega) ht2 hui' hvi' hvt hnu
   rcases lt_or_gt_of_ne p5 with hlt|hgt
   ·exact qt x y hsp m8 (fun t _=>l8 t) n6 r3 n4 s5
     (fun t h1 h2=>(l4 t (by omega)).mpr ⟨h1,h2⟩) i j hi1 hlt hj2 hxi jb hyj hxj
   ·exact qt y x (j5 hsp) (fun t _=>l8 t) m8 r3 n6 s5 n4
     (fun t h1 h2=>((l4 t (by omega)).mpr ⟨h1,h2⟩).symm) j i hj1 hgt hi2 hyj hxj hxi jb
  ·push Not at p7
   refine hA.2.1 k hk ⟨⟨⟨fun i=>(e i).1,fun i j h=>e.injective (Subtype.ext h)⟩,fun {i j}=>?_⟩⟩
   by_cases hij:i=j
   ·subst hij;simp
   ·have hne:(e i).1≠(e j).1:=fun h=>hij (e.injective (Subtype.ext h))
    have h:=e.map_rel_iff (a:=i) (b:=j)
    rw [w0 (z:=x) (w:=y) (fun h0=>p7 i (Subtype.ext h0))
     (fun h0=>p7 j (Subtype.ext h0))] at h
    simp only [compl_adj,hij,ne_eq,not_false_eq_true,true_and] at h ⊢
    tauto
 ·rintro ⟨P⟩
  have g1:∀ Q:IsPrismData (contractGraph G x y),
   (∃ i,Q.p1 i=x')→False:=by
   intro Q ⟨idx,hidx⟩
   have qv:=j7 m3 Q
   have n1:∀ j,(Q.p2 j).1≠x:=fun j h=>by
    exact Q.hd12 idx j (hidx.trans (Subtype.ext h.symm))
   have n8:∀ l,(Q.p3 l).1≠x:=fun l h=>by
    exact Q.hd13 idx l (hidx.trans (Subtype.ext h.symm))
   have n9:∀ i,i≠idx→(Q.p1 i).1≠x:=fun i hi h=>hi (Q.hp1.1 ((Subtype.ext h).trans hidx.symm))
   have s8:∀ i,(Q.p1 i).1≠y:=fun i=>(Q.p1 i).2
   have p9:∀ j,(Q.p2 j).1≠y:=fun j=>(Q.p2 j).2
   have s9:∀ l,(Q.p3 l).1≠y:=fun l=>(Q.p3 l).2
   have s6:∀ R:IsPrismData (contractGraph G x y),Even (R.L1+R.L3)→Even (R.L1+R.L2)→
    R.p1 ⟨0,x5 R.L1⟩=x'→False:=by
    intro R hpar13 hpar12 hR0
    let t2:V:=(R.p2 ⟨0,x5 R.L2⟩).1
    let t3:V:=(R.p3 ⟨0,x5 R.L3⟩).1
    let q1:V:=(R.p1 ⟨1,by have:=R.hL1;omega⟩).1
    have a5:∀ i:Fin (R.L1+1), 0 < i.val→(R.p1 i).1≠x:=fun i hi h=>by
     have:=z9 (R.hp1.1 ((Subtype.ext h).trans hR0.symm));dsimp only at this;omega
    have e3:∀ j,(R.p2 j).1≠x:=fun j h=>R.hd12 _ j (hR0.trans (Subtype.ext h.symm))
    have t9:∀ l,(R.p3 l).1≠x:=fun l h=>R.hd13 _ l (hR0.trans (Subtype.ext h.symm))
    have jj:(R.p1 ⟨0,x5 R.L1⟩).1=x:=ca Subtype.val hR0
    have g9:∀ i:Fin (R.L1+1), 0 < i.val→((G.Adj x (R.p1 i).1∨G.Adj y (R.p1 i).1)↔i.val=1):=fun i hi=>by
     rw [←v9 (z:=x) (w:=y) jj (a5 i hi),R.hp1.2];dsimp only;omega
    have h9:∀ j:Fin (R.L2+1),((G.Adj x (R.p2 j).1∨G.Adj y (R.p2 j).1)↔j.val=0):=fun j=>by
     rw [←v9 (z:=x) (w:=y) jj (e3 j),R.ha12];have:=R.hL1;dsimp only;omega
    have l5:∀ l:Fin (R.L3+1),((G.Adj x (R.p3 l).1∨G.Adj y (R.p3 l).1)↔l.val=0):=fun l=>by
     rw [←v9 (z:=x) (w:=y) jj (t9 l),R.ha13];have:=R.hL1;dsimp only;omega
    have m0:∀ i j:Fin (R.L1+1), 0 < i.val→0 < j.val→
     (G.Adj (R.p1 i).1 (R.p1 j).1↔i.val+1=j.val∨j.val+1=i.val):=fun i j hi hj=>by
     rw [←w0 (z:=x) (w:=y) (a5 i hi) (a5 j hj),R.hp1.2]
    have m1:∀ i j:Fin (R.L2+1),G.Adj (R.p2 i).1 (R.p2 j).1↔i.val+1=j.val∨j.val+1=i.val:=fun i j=>by
     rw [←w0 (z:=x) (w:=y) (e3 i) (e3 j),R.hp2.2]
    have m2:∀ i j:Fin (R.L3+1),G.Adj (R.p3 i).1 (R.p3 j).1↔i.val+1=j.val∨j.val+1=i.val:=fun i j=>by
     rw [←w0 (z:=x) (w:=y) (t9 i) (t9 j),R.hp3.2]
    have ha23:∀ j l,G.Adj (R.p2 j).1 (R.p3 l).1↔(j.val=0∧l.val=0)∨(j.val=R.L2∧l.val=R.L3):=fun j l=>by
     rw [←w0 (z:=x) (w:=y) (e3 j) (t9 l),R.ha23]
    have ha12:∀ i j, 0 < i.val→(G.Adj (R.p1 i).1 (R.p2 j).1↔i.val=R.L1∧j.val=R.L2):=fun i j hi=>by
     rw [←w0 (z:=x) (w:=y) (a5 i hi) (e3 j),R.ha12];omega
    have ha13:∀ i l, 0 < i.val→(G.Adj (R.p1 i).1 (R.p3 l).1↔i.val=R.L1∧l.val=R.L3):=fun i l hi=>by
     rw [←w0 (z:=x) (w:=y) (a5 i hi) (t9 l),R.ha13];omega
    have g2:∀ u:V,(∀ i:Fin (R.L1+1), 0 < i.val→(R.p1 i).1≠u)→
     (∀ j,(R.p2 j).1≠u)→(∀ l,(R.p3 l).1≠u)→
     (∀ i:Fin (R.L1+1), 0 < i.val→(G.Adj u (R.p1 i).1↔i.val=1))→
     (∀ j,G.Adj u (R.p2 j).1↔j.val=0)→
     (∀ l,G.Adj u (R.p3 l).1↔l.val=0)→False:=fun u hu1 hu2 hu3 ha1 ha2 ha3=>
     hA.2.2 ⟨{
      L1:=R.L1,L2:=R.L2,L3:=R.L3,hL1:=R.hL1,hL2:=R.hL2,hL3:=R.hL3,
      p1:=fun i=>if i.val=0 then u else (R.p1 i).1,
      p2:=fun j=>(R.p2 j).1,p3:=fun l=>(R.p3 l).1,
      hp1:=⟨fun i j h=>by
       dsimp only at h;split_ifs at h with hi hj
       ·exact fe (by omega)
       ·exact absurd h.symm (hu1 j (by omega))
       ·exact absurd h (hu1 i (by omega))
       ·exact R.hp1.1 (Subtype.ext h),
       fun i j=>by
        dsimp only;split_ifs with hi hj
        ·simp [hi,hj]
        ·rw [ha1 j (by omega)];omega
        ·rw [G.adj_comm,ha1 i (by omega)];omega
        ·exact m0 i j (by omega) (by omega)⟩,
      hp2:=⟨fun i j h=>R.hp2.1 (Subtype.ext h),m1⟩,
      hp3:=⟨fun i j h=>R.hp3.1 (Subtype.ext h),m2⟩,
      hd12:=fun i j=>by split_ifs with hi;exact (hu2 j).symm;exact fun h=>R.hd12 i j (Subtype.ext h),
      hd13:=fun i l=>by split_ifs with hi;exact (hu3 l).symm;exact fun h=>R.hd13 i l (Subtype.ext h),
      hd23:=fun j l h=>R.hd23 j l (Subtype.ext h),
      ha12:=fun i j=>by split_ifs with hi;rw [ha2 j];have:=R.hL1;omega;rw [ha12 i j (by omega)];have:=R.hL1;omega,
      ha13:=fun i l=>by split_ifs with hi;rw [ha3 l];have:=R.hL1;omega;rw [ha13 i l (by omega)];have:=R.hL1;omega,
      ha23:=ha23}⟩
    have n5:G.Adj t2 t3:=(ha23 ⟨0,by have:=R.hL2;omega⟩ ⟨0,by have:=R.hL3;omega⟩).mpr (Ol ⟨rfl,rfl⟩)
    have g6:∀ u v:V,EvenPair G u v→
     (R.p2 ⟨0,by have:=R.hL2;omega⟩).1≠u→(R.p2 ⟨0,by have:=R.hL2;omega⟩).1≠v→
     (R.p3 ⟨0,by have:=R.hL3;omega⟩).1≠u→(R.p3 ⟨0,by have:=R.hL3;omega⟩).1≠v→
     G.Adj u t2→¬G.Adj v t2→G.Adj v t3→¬G.Adj u t3→False:=
     fun u v he' _ h2v h3u _ hut2 hvt2 hvt3 hut3=>by
      have hp:=c4 u t2 t3 v he'.1 h2v h3u.symm hut2 n5 hvt3.symm hut3 he'.2.1 (fun h=>hvt2 h.symm)
      have:=he'.2.2 3 ![u,t2,t3,v] hp rfl rfl
      rw [even_iff] at this;omega
    have f9:∀ u v:V,IsSpecialEvenPair G u v→
     (∀ i:Fin (R.L1+1), 0 < i.val→(R.p1 i).1≠u)→
     (∀ i:Fin (R.L1+1), 0 < i.val→(R.p1 i).1≠v)→
     (∀ j,(R.p2 j).1≠u)→(∀ j,(R.p2 j).1≠v)→
     (∀ l,(R.p3 l).1≠u)→(∀ l,(R.p3 l).1≠v)→
     G.Adj u t2→G.Adj u t3→¬G.Adj u q1→
     ¬G.Adj v t2→¬G.Adj v t3→G.Adj v q1→
     (∀ i:Fin (R.L1+1), 2≤ i.val→¬G.Adj u (R.p1 i).1∧¬G.Adj v (R.p1 i).1)→
     (∀ j:Fin (R.L2+1), 1≤ j.val→¬G.Adj u (R.p2 j).1∧¬G.Adj v (R.p2 j).1)→
     (∀ l:Fin (R.L3+1), 1≤ l.val→¬G.Adj u (R.p3 l).1∧¬G.Adj v (R.p3 l).1)→False:=
     fun u v hsp' hu1 hv1 hu2 hv2 hu3 hv3 hut2 hut3 huq1 hvt2 hvt3 hvq1 hno1 hno2 hno3=>by
      let a6:Fin (R.L1-1+1)→V:=fun i=>(R.p1 ⟨i.val+1,by have:=R.hL1;omega⟩).1
      have n7:IP G (R.L1-1) a6:=
       ⟨fun i j h=>fe (by have:=z9 (R.hp1.1 (Subtype.ext h));dsimp only at this;omega),
        fun i j=>by rw [m0 _ _ (by dsimp only;omega) (by dsimp only;omega)];dsimp only;omega⟩
      have hs2:=b8 n7 v (fun i=>(hv1 _ (by have:=R.hL1;dsimp only;omega)).symm) hvq1
       (fun i hi=>(hno1 ⟨i.val+1,by have:=R.hL1;omega⟩ (by dsimp only;omega)).2)
      refine hsp'.2 ⟨{
       L1:=0,L2:=R.L1-1+1,L3:=R.L2,L4:=R.L3,hL3:=R.hL2,hL4:=R.hL3,
       s1:=![u],
       s2:=fun i=>if h:i.val=0 then v else a6 ⟨i.val-1,by have:=R.hL1;omega⟩,
       s3:=fun j=>(R.p2 j).1,s4:=fun l=>(R.p3 l).1,
       hs1:=⟨fun i j _=>by fin_cases i;fin_cases j;rfl,fun i j=>by fin_cases i;fin_cases j;simp⟩,
       hs2:=hs2,
       hs3:=⟨fun i j h=>R.hp2.1 (Subtype.ext h),m1⟩,
       hs4:=⟨fun i j h=>R.hp3.1 (Subtype.ext h),m2⟩,
       ha0:=rfl,hb0:=by simp,
       hd12:=fun i j=>by
        fin_cases i;dsimp only [cons_val_zero];split_ifs
        ·exact hsp'.1.1
        ·exact (hu1 _ (by dsimp only;omega)).symm,
       hd13:=fun i j=>by fin_cases i;exact (hu2 j).symm,
       hd14:=fun i l=>by fin_cases i;exact (hu3 l).symm,
       hd23:=fun i j=>by split_ifs;exact (hv2 j).symm;exact fun h=>R.hd12 _ j (Subtype.ext h),
       hd24:=fun i l=>by split_ifs;exact (hv3 l).symm;exact fun h=>R.hd13 _ l (Subtype.ext h),
       hd34:=fun j l h=>R.hd23 j l (Subtype.ext h),
       ha12:=fun i j=>by
        fin_cases i;dsimp only [cons_val_zero];split_ifs with hj
        ·exact hsp'.1.2.1
        ·by_cases h1:j.val=1
         ·simpa [a6,h1] using huq1
         ·dsimp only [a6];exact (fe (by dsimp only;omega):(⟨j.val-1+1,by have:=R.hL1;omega⟩:Fin (R.L1+1))=⟨j.val,by have:=R.hL1;omega⟩).symm ▸ (hno1 ⟨j.val,by have:=R.hL1;omega⟩ (by dsimp only;omega)).1,
       ha13:=fun i j=>by
        fin_cases i;dsimp only [cons_val_zero]
        by_cases hj:j.val=0
        ·simp [show (R.p2 j).1=t2 by rw [show j=⟨0,by have:=R.hL2;omega⟩ from fe hj],hut2,hj]
        ·simp [hj,(hno2 j (by omega)).1],
       ha14:=fun i l=>by
        fin_cases i;dsimp only [cons_val_zero]
        by_cases hl:l.val=0
        ·simp [show (R.p3 l).1=t3 by rw [show l=⟨0,by have:=R.hL3;omega⟩ from fe hl],hut3,hl]
        ·simp [hl,(hno3 l (by omega)).1],
       ha23:=fun i j=>by
        split_ifs with hi
        ·by_cases hj:j.val=0
         ·simp [hi,hj,show (R.p2 j).1=t2 by rw [show j=⟨0,by have:=R.hL2;omega⟩ from fe hj],hvt2]
         ·simp [hi,(hno2 j (by omega)).2]
        ·dsimp only [a6];rw [show (⟨i.val-1+1,by have:=R.hL1;omega⟩:Fin (R.L1+1))=⟨i.val,by have:=R.hL1;omega⟩ from fe (by dsimp only;omega),ha12 ⟨i.val,by have:=R.hL1;omega⟩ j (by dsimp only;omega)];have:=R.hL1;dsimp only;omega,
       ha24:=fun i l=>by
        split_ifs with hi
        ·by_cases hl:l.val=0
         ·simp [hi,hl,show (R.p3 l).1=t3 by rw [show l=⟨0,by have:=R.hL3;omega⟩ from fe hl],hvt3]
         ·simp [hi,(hno3 l (by omega)).2]
        ·dsimp only [a6];rw [show (⟨i.val-1+1,by have:=R.hL1;omega⟩:Fin (R.L1+1))=⟨i.val,by have:=R.hL1;omega⟩ from fe (by dsimp only;omega),ha13 ⟨i.val,by have:=R.hL1;omega⟩ l (by dsimp only;omega)];have:=R.hL1;dsimp only;omega,
       ha34:=ha23},Or.inr (by dsimp only;have:=R.hL1;omega)⟩
    have g3:∀ (LA LB:ℕ) (hLA:1≤ LA) (hLB:1≤ LB) (qv:Even (R.L1+LB))
     (pA:Fin (LA+1)→V) (pB:Fin (LB+1)→V) (v:V),
     IP G LA pA→IP G LB pB→
     (∀ i:Fin (R.L1+1), 0 < i.val→(R.p1 i).1≠v)→
     (∀ j,pA j≠v)→(∀ l,pB l≠v)→
     (∀ i j, 0 < i.val→(R.p1 i).1≠pA j)→(∀ i l, 0 < i.val→(R.p1 i).1≠pB l)→
     (∀ j l,pA j≠pB l)→
     (∀ i j, 0 < i.val→(G.Adj (R.p1 i).1 (pA j)↔i.val=R.L1∧j.val=LA))→
     (∀ i l, 0 < i.val→(G.Adj (R.p1 i).1 (pB l)↔i.val=R.L1∧l.val=LB))→
     (∀ j l,G.Adj (pA j) (pB l)↔(j.val=0∧l.val=0)∨(j.val=LA∧l.val=LB))→
     G.Adj v (pA (mk 0))→¬G.Adj v (pB (mk 0))→G.Adj v q1→
     (∀ i:Fin (R.L1+1), 2≤ i.val→¬G.Adj v (R.p1 i).1)→
     (∀ l:Fin (LB+1), 1≤ l.val→¬G.Adj v (pB l))→False:=
     fun LA LB hLA hLB qv pA pB v hpA hpB hv1 hvA hvB hd1A hd1B hdAB ha1A ha1B haAB hvA0 hvB0 hvq1 hno1 hnoB=>by
      let r1:Fin (R.L1-1+1)→V:=fun i=>(R.p1 ⟨R.L1-i.val,by have:=R.hL1;omega⟩).1
      have hr1:IP G (R.L1-1) r1:=
       ⟨fun i j h=>fe (by have:=z9 (R.hp1.1 (Subtype.ext h));dsimp only at this;omega),
        fun i j=>by rw [m0 _ _ (by have:=R.hL1;dsimp only;omega) (by have:=R.hL1;dsimp only;omega)];dsimp only;omega⟩
      have o5:=c2 hpB hr1 (fun l i h=>hd1B _ l (by have:=R.hL1;dsimp only;omega) h.symm)
       (fun l i=>by rw [G.adj_comm,ha1B _ l (by have:=R.hL1;dsimp only;omega)];dsimp only;omega)
      refine v2 i6 (by have:=R.hL1;omega)
       (by rw [even_iff] at qv;rw [odd_iff];have:=R.hL1;omega)
       _ o5 (pA (mk 0)) v (hvA _) hvA0.symm
       (fun i=>by split_ifs;exact hdAB _ _;exact fun h=>hd1A _ _ (by have:=R.hL1;dsimp only;omega) h.symm)
       (fun i=>by split_ifs;exact (hvB _).symm;exact (hv1 _ (by have:=R.hL1;dsimp only;omega)).symm)
       (by simp;exact (haAB ⟨0,by omega⟩ ⟨0,by omega⟩).mpr (Or.inl ⟨rfl,rfl⟩))
       (by
        simp [show ¬(LB+(R.L1-1)+1≤ LB) by omega];dsimp only [r1]
        have:R.L1-(LB+(R.L1-1)+1-LB-1)=1:=by have:=R.hL1;omega
        exact (fe (by dsimp only;omega):(⟨R.L1-(LB+(R.L1-1)+1-LB-1),by have:=R.hL1;omega⟩:Fin (R.L1+1))=⟨1,by have:=R.hL1;omega⟩).symm ▸ hvq1)
       (fun i hi=>by split_ifs;rw [haAB];dsimp only;omega;rw [G.adj_comm,ha1A _ _ (by have:=R.hL1;dsimp only;omega)];dsimp only;omega)
       (fun i hi=>by
        split_ifs with h
        ·by_cases h0:i.val=0
         ·exact fun hh=>hvB0 (by simpa [h0] using hh)
         ·exact fun hh=>hnoB ⟨i.val,by omega⟩ (by dsimp only;omega) hh
        ·exact fun hh=>hno1 ⟨R.L1-(i.val-LB-1),by have:=R.hL1;omega⟩ (by have:=R.hL1;dsimp only;omega) hh)
    have m7:∀ v:V,(∀ i:Fin (R.L1+1), 0 < i.val→(R.p1 i).1≠v)→
     (∀ j,(R.p2 j).1≠v)→(∀ l,(R.p3 l).1≠v)→
     G.Adj v t2→¬G.Adj v t3→G.Adj v q1→
     (∀ i:Fin (R.L1+1), 2≤ i.val→¬G.Adj v (R.p1 i).1)→
     (∀ l:Fin (R.L3+1), 1≤ l.val→¬G.Adj v (R.p3 l).1)→False:=
     fun v hv1 hv2 hv3=>g3 R.L2 R.L3 R.hL2 R.hL3 hpar13 (fun j=>(R.p2 j).1) (fun l=>(R.p3 l).1) v
      ⟨fun i j h=>R.hp2.1 (Subtype.ext h),m1⟩ ⟨fun i j h=>R.hp3.1 (Subtype.ext h),m2⟩
      hv1 hv2 hv3 (fun i j _ h=>R.hd12 i j (Subtype.ext h)) (fun i l _ h=>R.hd13 i l (Subtype.ext h))
      (fun j l h=>R.hd23 j l (Subtype.ext h)) ha12 ha13 ha23
    have m6:∀ v:V,(∀ i:Fin (R.L1+1), 0 < i.val→(R.p1 i).1≠v)→
     (∀ j,(R.p2 j).1≠v)→(∀ l,(R.p3 l).1≠v)→
     G.Adj v t3→¬G.Adj v t2→G.Adj v q1→
     (∀ i:Fin (R.L1+1), 2≤ i.val→¬G.Adj v (R.p1 i).1)→
     (∀ j:Fin (R.L2+1), 1≤ j.val→¬G.Adj v (R.p2 j).1)→False:=
     fun v hv1 hv2 hv3=>g3 R.L3 R.L2 R.hL3 R.hL2 hpar12 (fun l=>(R.p3 l).1) (fun j=>(R.p2 j).1) v
      ⟨fun i j h=>R.hp3.1 (Subtype.ext h),m2⟩ ⟨fun i j h=>R.hp2.1 (Subtype.ext h),m1⟩
      hv1 hv3 hv2 (fun i l _ h=>R.hd13 i l (Subtype.ext h)) (fun i j _ h=>R.hd12 i j (Subtype.ext h))
      (fun l j h=>R.hd23 j l (Subtype.ext h.symm)) ha13 ha12 (fun l j=>by rw [G.adj_comm,ha23];tauto)
    have r6:∀ i:Fin (R.L1+1), 2≤ i.val→¬G.Adj x (R.p1 i).1:=fun i hi h=>by
     have:=(g9 i (by omega)).mp (Ol h);omega
    have r4:∀ i:Fin (R.L1+1), 2≤ i.val→¬G.Adj y (R.p1 i).1:=fun i hi h=>by
     have:=(g9 i (by omega)).mp (u9 h);omega
    have t1:∀ j:Fin (R.L2+1), 1≤ j.val→¬G.Adj x (R.p2 j).1:=fun j hj h=>by
     have:=(h9 j).mp (Ol h);omega
    have s7:∀ j:Fin (R.L2+1), 1≤ j.val→¬G.Adj y (R.p2 j).1:=fun j hj h=>by
     have:=(h9 j).mp (u9 h);omega
    have m9:∀ l:Fin (R.L3+1), 1≤ l.val→¬G.Adj x (R.p3 l).1:=fun l hl h=>by
     have:=(l5 l).mp (Ol h);omega
    have p0:∀ l:Fin (R.L3+1), 1≤ l.val→¬G.Adj y (R.p3 l).1:=fun l hl h=>by
     have:=(l5 l).mp (u9 h);omega
    have g5:¬(G.Adj x t2∧G.Adj x t3∧G.Adj x q1):=fun ⟨h2,h3,hq⟩=>
     g2 x a5 e3 t9
      (fun i hi=>⟨fun h=>by by_contra hne;exact r6 i (by omega) h,fun h=>by
       have heq:i=⟨1,by have:=R.hL1;omega⟩:=fe h;rw [heq];exact hq⟩)
      (fun j=>⟨fun h=>by by_contra hne;exact t1 j (by omega) h,fun h=>by
       have heq:j=⟨0,x5 R.L2⟩:=fe h;rw [heq];exact h2⟩)
      (fun l=>⟨fun h=>by by_contra hne;exact m9 l (by omega) h,fun h=>by
       have heq:l=⟨0,x5 R.L3⟩:=fe h;rw [heq];exact h3⟩)
    have g8:¬(G.Adj y t2∧G.Adj y t3∧G.Adj y q1):=fun ⟨h2,h3,hq⟩=>
     g2 y (fun i _=>(R.p1 i).2) (fun j=>(R.p2 j).2) (fun l=>(R.p3 l).2)
      (fun i hi=>⟨fun h=>by by_contra hne;exact r4 i (by omega) h,fun h=>by
       have heq:i=⟨1,by have:=R.hL1;omega⟩:=fe h;rw [heq];exact hq⟩)
      (fun j=>⟨fun h=>by by_contra hne;exact s7 j (by omega) h,fun h=>by
       have heq:j=⟨0,x5 R.L2⟩:=fe h;rw [heq];exact h2⟩)
      (fun l=>⟨fun h=>by by_contra hne;exact p0 l (by omega) h,fun h=>by
       have heq:l=⟨0,x5 R.L3⟩:=fe h;rw [heq];exact h3⟩)
    have n2:G.Adj x t2∨G.Adj y t2:=(h9 ⟨0,x5 R.L2⟩).mpr rfl
    have n0:G.Adj x t3∨G.Adj y t3:=(l5 ⟨0,x5 R.L3⟩).mpr rfl
    have r2:G.Adj x q1∨G.Adj y q1:=(g9 ⟨1,by have:=R.hL1;omega⟩ (by dsimp only;omega)).mpr rfl
    by_cases hx2:G.Adj x t2
    ·by_cases qh:G.Adj x t3
     ·have i4:¬G.Adj x q1:=fun h=>g5 ⟨hx2,qh,h⟩
      have i3:G.Adj y q1:=r2.resolve_left i4
      by_cases hy2:G.Adj y t2
      ·by_cases qb:G.Adj y t3
       ·exact g8 ⟨hy2,qb,i3⟩
       ·exact m7 y (fun i _=>(R.p1 i).2) (fun j=>(R.p2 j).2) (fun l=>(R.p3 l).2) hy2 qb i3 r4 p0
      ·by_cases qb:G.Adj y t3
       ·exact m6 y (fun i _=>(R.p1 i).2) (fun j=>(R.p2 j).2) (fun l=>(R.p3 l).2) qb hy2 i3 r4 s7
       ·exact f9 x y hsp a5 (fun i _=>(R.p1 i).2) e3 (fun j=>(R.p2 j).2) t9 (fun l=>(R.p3 l).2)
         hx2 qh i4 hy2 qb i3 (fun i hi=>⟨r6 i hi,r4 i hi⟩)
         (fun j hj=>⟨t1 j hj,s7 j hj⟩) (fun l hl=>⟨m9 l hl,p0 l hl⟩)
     ·have qb:G.Adj y t3:=n0.resolve_left qh
      by_cases hy2:G.Adj y t2
      ·have i3:¬G.Adj y q1:=fun h=>g8 ⟨hy2,qb,h⟩
       have i4:G.Adj x q1:=r2.resolve_right i3
       exact m7 x a5 e3 t9 hx2 qh i4 r6 m9
      ·exact g6 x y qg (e3 _) (R.p2 _).2 (t9 _) (R.p3 _).2 hx2 hy2 qb qh
    ·have hy2:G.Adj y t2:=n2.resolve_left hx2
     by_cases qh:G.Adj x t3
     ·by_cases qb:G.Adj y t3
      ·have i3:¬G.Adj y q1:=fun h=>g8 ⟨hy2,qb,h⟩
       have i4:G.Adj x q1:=r2.resolve_right i3
       exact m6 x a5 e3 t9 qh hx2 i4 r6 t1
      ·exact g6 y x (w1 qg) (R.p2 _).2 (e3 _) (R.p3 _).2 (t9 _) hy2 hx2 qh qb
     ·have qb:G.Adj y t3:=n0.resolve_left qh
      have i3:¬G.Adj y q1:=fun h=>g8 ⟨hy2,qb,h⟩
      have i4:G.Adj x q1:=r2.resolve_right i3
      exact f9 y x (j5 hsp) (fun i _=>(R.p1 i).2) a5
       (fun j=>(R.p2 j).2) e3 (fun l=>(R.p3 l).2) t9
       hy2 qb i3 hx2 qh i4 (fun i hi=>⟨r4 i hi,r6 i hi⟩)
       (fun j hj=>⟨s7 j hj,t1 j hj⟩) (fun l hl=>⟨p0 l hl,m9 l hl⟩)
   by_cases h0:idx.val=0
   ·exact s6 Q qv.2.1 qv.1 (by convert hidx using 2;exact fe h0.symm)
   ·by_cases hL:idx.val=Q.L1
    ·let R:IsPrismData (contractGraph G x y):={
      L1:=Q.L1,L2:=Q.L2,L3:=Q.L3,hL1:=Q.hL1,hL2:=Q.hL2,hL3:=Q.hL3,
      p1:=fun i=>Q.p1 ⟨Q.L1-i.val,by omega⟩,
      p2:=fun j=>Q.p2 ⟨Q.L2-j.val,by omega⟩,
      p3:=fun l=>Q.p3 ⟨Q.L3-l.val,by omega⟩,
      hp1:=b6 Q.hp1,hp2:=b6 Q.hp2,hp3:=b6 Q.hp3,
      hd12:=fun i j=>Q.hd12 _ _,hd13:=fun i l=>Q.hd13 _ _,hd23:=fun j l=>Q.hd23 _ _,
      ha12:=fun i j=>by rw [Q.ha12];dsimp only;omega,
      ha13:=fun i l=>by rw [Q.ha13];dsimp only;omega,
      ha23:=fun j l=>by rw [Q.ha23];dsimp only;omega}
     exact s6 R qv.2.1 qv.1 (by dsimp only [R];convert hidx using 2;exact fe (by dsimp only;omega))
    ·have a8:1≤ idx.val:=by omega
     have t5:idx.val < Q.L1:=by have:=idx.isLt;omega
     have jj:(Q.p1 idx).1=x:=ca Subtype.val hidx
     let lv:V:=(Q.p1 (mk (idx.val-1))).1
     let rv:V:=(Q.p1 (mk (idx.val+1))).1
     have g9:∀ i:Fin (Q.L1+1),i≠idx→
      ((G.Adj x (Q.p1 i).1∨G.Adj y (Q.p1 i).1)↔(i.val+1=idx.val∨idx.val+1=i.val)):=fun i hi=>by
      rw [←v9 (z:=x) (w:=y) jj (n9 i hi),Q.hp1.2];exact or_comm
     have h9:∀ j,¬G.Adj x (Q.p2 j).1∧¬G.Adj y (Q.p2 j).1:=fun j=>by
      have:¬(contractGraph G x y).Adj (Q.p1 idx) (Q.p2 j):=by rw [Q.ha12];omega
      rw [v9 (z:=x) (w:=y) jj (n1 j)] at this;tauto
     have l5:∀ l,¬G.Adj x (Q.p3 l).1∧¬G.Adj y (Q.p3 l).1:=fun l=>by
      have:¬(contractGraph G x y).Adj (Q.p1 idx) (Q.p3 l):=by rw [Q.ha13];omega
      rw [v9 (z:=x) (w:=y) jj (n8 l)] at this;tauto
     have m0:∀ i j:Fin (Q.L1+1),i≠idx→j≠idx→
      (G.Adj (Q.p1 i).1 (Q.p1 j).1↔i.val+1=j.val∨j.val+1=i.val):=fun i j hi hj=>by
      rw [←w0 (z:=x) (w:=y) (n9 i hi) (n9 j hj),Q.hp1.2]
     have m1:∀ i j,G.Adj (Q.p2 i).1 (Q.p2 j).1↔i.val+1=j.val∨j.val+1=i.val:=fun i j=>by
      rw [←w0 (z:=x) (w:=y) (n1 i) (n1 j),Q.hp2.2]
     have m2:∀ i j,G.Adj (Q.p3 i).1 (Q.p3 j).1↔i.val+1=j.val∨j.val+1=i.val:=fun i j=>by
      rw [←w0 (z:=x) (w:=y) (n8 i) (n8 j),Q.hp3.2]
     have g4:∀ u:V,(∀ i,i≠idx→(Q.p1 i).1≠u)→(∀ j,(Q.p2 j).1≠u)→(∀ l,(Q.p3 l).1≠u)→
      G.Adj u lv→G.Adj u rv→(∀ i,i≠idx→i.val+1≠idx.val→idx.val+1≠i.val→¬G.Adj u (Q.p1 i).1)→
      (∀ j,¬G.Adj u (Q.p2 j).1)→(∀ l,¬G.Adj u (Q.p3 l).1)→False:=
      fun u hu1 hu2 hu3 hul hur huno1 huno2 huno3=>hA.2.2 ⟨{
       L1:=Q.L1,L2:=Q.L2,L3:=Q.L3,hL1:=Q.hL1,hL2:=Q.hL2,hL3:=Q.hL3,
       p1:=fun i=>if i=idx then u else (Q.p1 i).1,
       p2:=fun j=>(Q.p2 j).1,p3:=fun l=>(Q.p3 l).1,
       hp1:=⟨fun i j h=>by
        dsimp only at h;split_ifs at h with hi hj
        ·rw [hi,hj]
        ·exact absurd h.symm (hu1 j hj)
        ·exact absurd h (hu1 i hi)
        ·exact Q.hp1.1 (Subtype.ext h),
        fun i j=>by
         dsimp only;by_cases hi:i=idx<;>by_cases hj:j=idx<;>simp only [hi,hj,↓reduceIte]
         ·subst hi hj;simp
         ·constructor
          ·intro h;by_contra hne;exact huno1 j hj (by omega) (by omega) h
          ·intro h;rcases h with h1|h1
           ·have:j=⟨idx.val+1,by omega⟩:=fe (by dsimp only;omega);rw [this];exact hur
           ·have:j=⟨idx.val-1,by omega⟩:=fe (by dsimp only;omega);rw [this];exact hul
         ·rw [G.adj_comm];constructor
          ·intro h;by_contra hne;exact huno1 i hi (by omega) (by omega) h
          ·intro h;rcases h with h1|h1
           ·have:i=⟨idx.val-1,by omega⟩:=fe (by dsimp only;omega);rw [this];exact hul
           ·have:i=⟨idx.val+1,by omega⟩:=fe (by dsimp only;omega);rw [this];exact hur
         ·exact m0 i j hi hj⟩,
       hp2:=⟨fun i j h=>Q.hp2.1 (Subtype.ext h),m1⟩,
       hp3:=⟨fun i j h=>Q.hp3.1 (Subtype.ext h),m2⟩,
       hd12:=fun i j=>by split_ifs;exact (hu2 j).symm;exact fun h=>Q.hd12 i j (Subtype.ext h),
       hd13:=fun i l=>by split_ifs;exact (hu3 l).symm;exact fun h=>Q.hd13 i l (Subtype.ext h),
       hd23:=fun j l h=>Q.hd23 j l (Subtype.ext h),
       ha12:=fun i j=>by
        split_ifs with hi
        ·exact ⟨fun h=>absurd h (huno2 j),by simp only [hi];intro h;rcases h with ⟨h1,_⟩|⟨h1,_⟩;exact (h0 h1).elim;exact (hL h1).elim⟩
        ·rw [←w0 (z:=x) (w:=y) (n9 i hi) (n1 j),Q.ha12],
       ha13:=fun i l=>by
        split_ifs with hi
        ·exact ⟨fun h=>absurd h (huno3 l),by simp only [hi];intro h;rcases h with ⟨h1,_⟩|⟨h1,_⟩;exact (h0 h1).elim;exact (hL h1).elim⟩
        ·rw [←w0 (z:=x) (w:=y) (n9 i hi) (n8 l),Q.ha13],
       ha23:=fun j l=>by rw [←w0 (z:=x) (w:=y) (n1 j) (n8 l),Q.ha23]}⟩
     have g0:∀ u v:V,IsSpecialEvenPair G u v→
      (∀ i,i≠idx→(Q.p1 i).1≠u)→(∀ i,i≠idx→(Q.p1 i).1≠v)→
      (∀ j,(Q.p2 j).1≠u)→(∀ j,(Q.p2 j).1≠v)→
      (∀ l,(Q.p3 l).1≠u)→(∀ l,(Q.p3 l).1≠v)→
      G.Adj u lv→¬G.Adj v lv→G.Adj v rv→¬G.Adj u rv→
      (∀ i,i≠idx→i.val+1≠idx.val→idx.val+1≠i.val→¬G.Adj u (Q.p1 i).1∧¬G.Adj v (Q.p1 i).1)→
      (∀ j,¬G.Adj u (Q.p2 j).1∧¬G.Adj v (Q.p2 j).1)→
      (∀ l,¬G.Adj u (Q.p3 l).1∧¬G.Adj v (Q.p3 l).1)→False:=
      fun u v hsp' hu1 hv1 hu2 hv2 hu3 hv3 hul hvl hvr hur hno1 hno2 hno3=>by
       let lp:Fin (idx.val-1+1)→V:=fun i=>(Q.p1 ⟨idx.val-1-i.val,by omega⟩).1
       let rp:Fin (Q.L1-idx.val-1+1)→V:=fun i=>(Q.p1 ⟨idx.val+1+i.val,by omega⟩).1
       have jw:IP G (idx.val-1) lp:=
        ⟨fun i j h=>fe (by have:=z9 (Q.hp1.1 (Subtype.ext h));dsimp only at this;omega),
         fun i j=>by rw [m0 _ _ (fun h=>by have:=z9 h;dsimp only at this;omega) (fun h=>by have:=z9 h;dsimp only at this;omega)];dsimp only;omega⟩
       have hrp:IP G (Q.L1-idx.val-1) rp:=
        ⟨fun i j h=>fe (by have:=z9 (Q.hp1.1 (Subtype.ext h));dsimp only at this;omega),
         fun i j=>by rw [m0 _ _ (fun h=>by have:=z9 h;dsimp only at this;omega) (fun h=>by have:=z9 h;dsimp only at this;omega)];dsimp only;omega⟩
       have hs1:=b8 jw u (fun i=>(hu1 _ (fun h=>by have:=z9 h;dsimp only at this;omega)).symm) hul
        (fun i hi=>(hno1 _ (fun h=>by have:=z9 h;dsimp only at this;omega) (by dsimp only;omega) (by dsimp only;omega)).1)
       have hs2:=b8 hrp v (fun i=>(hv1 _ (fun h=>by have:=z9 h;dsimp only at this;omega)).symm) hvr
        (fun i hi=>(hno1 _ (fun h=>by have:=z9 h;dsimp only at this;omega) (by dsimp only;omega) (by dsimp only;omega)).2)
       refine hsp'.2 ⟨{
        L1:=idx.val-1+1,L2:=Q.L1-idx.val-1+1,L3:=Q.L2,L4:=Q.L3,hL3:=Q.hL2,hL4:=Q.hL3,
        s1:=fun i=>if h:i.val=0 then u else lp ⟨i.val-1,by omega⟩,
        s2:=fun i=>if h:i.val=0 then v else rp ⟨i.val-1,by omega⟩,
        s3:=fun j=>(Q.p2 j).1,s4:=fun l=>(Q.p3 l).1,
        hs1:=hs1,hs2:=hs2,
        hs3:=⟨fun i j h=>Q.hp2.1 (Subtype.ext h),m1⟩,
        hs4:=⟨fun i j h=>Q.hp3.1 (Subtype.ext h),m2⟩,
        ha0:=by simp,hb0:=by simp,
        hd12:=fun i j=>by
         split_ifs with hi hj
         ·exact hsp'.1.1
         ·exact (hu1 _ (fun h=>by have:=z9 h;dsimp only at this;omega)).symm
         ·exact hv1 _ (fun h=>by have:=z9 h;dsimp only at this;omega)
         ·exact fun h=>by have:=z9 (Q.hp1.1 (Subtype.ext h));dsimp only at this;omega,
        hd13:=fun i j=>by split_ifs;exact (hu2 j).symm;exact fun h=>Q.hd12 _ j (Subtype.ext h),
        hd14:=fun i l=>by split_ifs;exact (hu3 l).symm;exact fun h=>Q.hd13 _ l (Subtype.ext h),
        hd23:=fun i j=>by split_ifs;exact (hv2 j).symm;exact fun h=>Q.hd12 _ j (Subtype.ext h),
        hd24:=fun i l=>by split_ifs;exact (hv3 l).symm;exact fun h=>Q.hd13 _ l (Subtype.ext h),
        hd34:=fun j l h=>Q.hd23 j l (Subtype.ext h),
        ha12:=fun i j=>by
         split_ifs with hi hj
         ·exact hsp'.1.2.1
         ·by_cases hj1:j.val=1
          ·simpa [rp,hj1] using hur
          ·exact (hno1 _ (fun h=>by have:=z9 h;dsimp only at this;omega) (by have:=Q.hL1;dsimp only;omega) (by have:=Q.hL1;dsimp only;omega)).1
         ·by_cases hi1:i.val=1
          ·simpa [lp,hi1] using fun hh=>hvl hh.symm
          ·exact fun hh=>(hno1 _ (fun h=>by have:=z9 h;dsimp only at this;omega) (by have:=Q.hL1;dsimp only;omega) (by have:=Q.hL1;dsimp only;omega)).2 hh.symm
         ·rw [m0 _ _ (fun h=>by have:=z9 h;dsimp only at this;omega) (fun h=>by have:=z9 h;dsimp only at this;omega)];dsimp only;omega,
        ha13:=fun i j=>by
         split_ifs with hi
         ·simp [(hno2 j).1];omega
         ·rw [←w0 (z:=x) (w:=y) (n9 _ (fun h=>by have:=z9 h;dsimp only at this;omega)) (n1 j),Q.ha12];dsimp only;omega,
        ha14:=fun i l=>by
         split_ifs with hi
         ·simp [(hno3 l).1];omega
         ·rw [←w0 (z:=x) (w:=y) (n9 _ (fun h=>by have:=z9 h;dsimp only at this;omega)) (n8 l),Q.ha13];dsimp only;omega,
        ha23:=fun i j=>by
         split_ifs with hi
         ·simp [(hno2 j).2];omega
         ·rw [←w0 (z:=x) (w:=y) (n9 _ (fun h=>by have:=z9 h;dsimp only at this;omega)) (n1 j),Q.ha12];dsimp only;omega,
        ha24:=fun i l=>by
         split_ifs with hi
         ·simp [(hno3 l).2];omega
         ·rw [←w0 (z:=x) (w:=y) (n9 _ (fun h=>by have:=z9 h;dsimp only at this;omega)) (n8 l),Q.ha13];dsimp only;omega,
        ha34:=fun j l=>by rw [←w0 (z:=x) (w:=y) (n1 j) (n8 l),Q.ha23]},Or.inl (by dsimp only;omega)⟩
     have r6:∀ i,i≠idx→i.val+1≠idx.val→idx.val+1≠i.val→¬G.Adj x (Q.p1 i).1:=
      fun i hi h1 h2 h=>by rcases (g9 i hi).mp (Or.inl h) with h'|h'<;>omega
     have r4:∀ i,i≠idx→i.val+1≠idx.val→idx.val+1≠i.val→¬G.Adj y (Q.p1 i).1:=
      fun i hi h1 h2 h=>by rcases (g9 i hi).mp (Or.inr h) with h'|h'<;>omega
     have a7:G.Adj x lv∨G.Adj y lv:=
      (g9 ⟨idx.val-1,by omega⟩ (fun h=>by have:=z9 h;dsimp only at this;omega)).mpr (Or.inl (by dsimp only;omega))
     have t8:G.Adj x rv∨G.Adj y rv:=
      (g9 ⟨idx.val+1,by omega⟩ (fun h=>by have:=z9 h;dsimp only at this;omega)).mpr (Or.inr rfl)
     by_cases jc:G.Adj x lv
     ·by_cases hxr:G.Adj x rv
      ·exact g4 x n9 n1 n8 jc hxr r6 (fun j=>(h9 j).1) (fun l=>(l5 l).1)
      ·have qm:G.Adj y rv:=t8.resolve_left hxr
       by_cases ql:G.Adj y lv
       ·exact g4 y (fun i _=>s8 i) (fun j=>p9 j) (fun l=>s9 l) ql qm r4 (fun j=>(h9 j).2) (fun l=>(l5 l).2)
       ·exact g0 x y hsp n9 (fun i _=>s8 i) n1 (fun j=>p9 j) n8 (fun l=>s9 l)
         jc ql qm hxr (fun i hi h1 h2=>⟨r6 i hi h1 h2,r4 i hi h1 h2⟩) h9 l5
     ·have ql:G.Adj y lv:=a7.resolve_left jc
      by_cases qm:G.Adj y rv
      ·exact g4 y (fun i _=>s8 i) (fun j=>p9 j) (fun l=>s9 l) ql qm r4 (fun j=>(h9 j).2) (fun l=>(l5 l).2)
      ·have hxr:G.Adj x rv:=t8.resolve_right qm
       exact g0 y x (j5 hsp) (fun i _=>s8 i) n9 (fun j=>p9 j) n1 (fun l=>s9 l) n8
        ql jc hxr qm (fun i hi h1 h2=>⟨r4 i hi h1 h2,r6 i hi h1 h2⟩)
        (fun j=>(h9 j).symm) (fun l=>(l5 l).symm)
  by_cases h1:∃ i,P.p1 i=x'
  ·exact g1 P h1
  ·by_cases h2:∃ j,P.p2 j=x'
   ·exact g1 {
     L1:=P.L2,L2:=P.L1,L3:=P.L3,hL1:=P.hL2,hL2:=P.hL1,hL3:=P.hL3,
     p1:=P.p2,p2:=P.p1,p3:=P.p3,hp1:=P.hp2,hp2:=P.hp1,hp3:=P.hp3,
     hd12:=fun i j h=>P.hd12 j i h.symm,hd13:=P.hd23,hd23:=P.hd13,
     ha12:=fun i j=>by rw [SimpleGraph.adj_comm,P.ha12];tauto,ha13:=P.ha23,ha23:=P.ha13} h2
   ·by_cases h3:∃ l,P.p3 l=x'
    ·exact g1 {
      L1:=P.L3,L2:=P.L2,L3:=P.L1,hL1:=P.hL3,hL2:=P.hL2,hL3:=P.hL1,
      p1:=P.p3,p2:=P.p2,p3:=P.p1,hp1:=P.hp3,hp2:=P.hp2,hp3:=P.hp1,
      hd12:=fun i j h=>P.hd23 j i h.symm,hd13:=fun i j h=>P.hd13 j i h.symm,
      hd23:=fun i j h=>P.hd12 j i h.symm,
      ha12:=fun i j=>by rw [SimpleGraph.adj_comm,P.ha23];tauto,
      ha13:=fun i j=>by rw [SimpleGraph.adj_comm,P.ha13];tauto,
      ha23:=fun i j=>by rw [SimpleGraph.adj_comm,P.ha12];tauto} h3
    ·push Not at h1 h2 h3
     exact hA.2.2 ⟨{
      L1:=P.L1,L2:=P.L2,L3:=P.L3,hL1:=P.hL1,hL2:=P.hL2,hL3:=P.hL3,
      p1:=fun i=>(P.p1 i).1,p2:=fun i=>(P.p2 i).1,p3:=fun i=>(P.p3 i).1,
      hp1:=⟨fun i j h=>P.hp1.1 (Subtype.ext h),fun i j=>by
       rw [←w0 (z:=x) (w:=y) (fun h0=>h1 i (Subtype.ext h0)) (fun h0=>h1 j (Subtype.ext h0))];exact P.hp1.2 i j⟩,
      hp2:=⟨fun i j h=>P.hp2.1 (Subtype.ext h),fun i j=>by
       rw [←w0 (z:=x) (w:=y) (fun h0=>h2 i (Subtype.ext h0)) (fun h0=>h2 j (Subtype.ext h0))];exact P.hp2.2 i j⟩,
      hp3:=⟨fun i j h=>P.hp3.1 (Subtype.ext h),fun i j=>by
       rw [←w0 (z:=x) (w:=y) (fun h0=>h3 i (Subtype.ext h0)) (fun h0=>h3 j (Subtype.ext h0))];exact P.hp3.2 i j⟩,
      hd12:=fun i j h=>P.hd12 i j (Subtype.ext h),
      hd13:=fun i j h=>P.hd13 i j (Subtype.ext h),
      hd23:=fun i j h=>P.hd23 i j (Subtype.ext h),
      ha12:=fun i j=>by rw [←w0 (z:=x) (w:=y) (fun h0=>h1 i (Subtype.ext h0)) (fun h0=>h2 j (Subtype.ext h0))];exact P.ha12 i j,
      ha13:=fun i j=>by rw [←w0 (z:=x) (w:=y) (fun h0=>h1 i (Subtype.ext h0)) (fun h0=>h3 j (Subtype.ext h0))];exact P.ha13 i j,
      ha23:=fun i j=>by rw [←w0 (z:=x) (w:=y) (fun h0=>h2 i (Subtype.ext h0)) (fun h0=>h3 j (Subtype.ext h0))];exact P.ha23 i j}⟩
theorem prism_no_true_twins {V:Type} {G:SimpleGraph V} (P:IsPrismData G)
 (u v:V) (huv:u≠v) (hadj:G.Adj u v)
 (hu:(∃ i,P.p1 i=u)∨(∃ i,P.p2 i=u)∨(∃ i,P.p3 i=u))
 (hv:(∃ i,P.p1 i=v)∨(∃ i,P.p2 i=v)∨(∃ i,P.p3 i=v)) :
 ∃ w:V,w≠u∧w≠v ∧
  ((∃ i,P.p1 i=w)∨(∃ i,P.p2 i=w)∨(∃ i,P.p3 i=w)) ∧
  ¬ (G.Adj u w↔G.Adj v w):=by
 have f8:∀ {A B:ℕ} (hA:1≤ A) (hB:1≤ B)
  (p:Fin (A+1)→V) (q:Fin (B+1)→V),
  IP G A p→IP G B q→(∀ i j,p i≠q j)→
  (∀ i j,G.Adj (p i) (q j)↔(i.val=0∧j.val=0)∨(i.val=A∧j.val=B))→
  ∀ i j:Fin (A+1),G.Adj (p i) (p j)→
  ∃ w:V,w≠p i∧w≠p j∧((∃ t,p t=w)∨(∃ t,q t=w))∧¬(G.Adj (p i) w↔G.Adj (p j) w):=by
  intro A B hA hB p q hp hq hdj hadj' i j hij
  have f9:=(hp.2 i j).mp hij
  by_cases hi0:i.val=0
  ·refine ⟨q ⟨0,by omega⟩,(hdj i _).symm,(hdj j _).symm,u9 ⟨⟨0,by omega⟩,rfl⟩,?_⟩
   intro hiff
   have h1:G.Adj (p i) (q ⟨0,by omega⟩):=(hadj' i _).mpr (Ol ⟨hi0,rfl⟩)
   have h2:=(hadj' j _).mp (hiff.mp h1);dsimp only at h2;omega
  ·by_cases hj0:j.val=0
   ·refine ⟨q ⟨0,by omega⟩,(hdj i _).symm,(hdj j _).symm,u9 ⟨⟨0,by omega⟩,rfl⟩,?_⟩
    intro hiff
    have h1:G.Adj (p j) (q ⟨0,by omega⟩):=(hadj' j _).mpr (Ol ⟨hj0,rfl⟩)
    have h2:=(hadj' i _).mp (hiff.mpr h1);dsimp only at h2;omega
   ·rcases f9 with hlt|hgt
    ·refine ⟨p ⟨i.val-1,by omega⟩,
      fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega,
      fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega,
      Ol ⟨⟨i.val-1,by omega⟩,rfl⟩,?_⟩
     intro hiff
     have h1:G.Adj (p i) (p ⟨i.val-1,by omega⟩):=(hp.2 _ _).mpr (Or.inr (by dsimp only;omega))
     have h2:=(hp.2 _ _).mp (hiff.mp h1);dsimp only at h2;omega
    ·refine ⟨p ⟨j.val-1,by omega⟩,
      fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega,
      fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega,
      Ol ⟨⟨j.val-1,by omega⟩,rfl⟩,?_⟩
     intro hiff
     have h1:G.Adj (p j) (p ⟨j.val-1,by omega⟩):=(hp.2 _ _).mpr (Or.inr (by dsimp only;omega))
     have h2:=(hp.2 _ _).mp (hiff.mpr h1);dsimp only at h2;omega
 have g0:∀ {A B:ℕ} (hA:1≤ A) (hB:1≤ B)
  (p:Fin (A+1)→V) (q:Fin (B+1)→V),
  IP G A p→IP G B q→(∀ i j,p i≠q j)→
  (∀ i j,G.Adj (p i) (q j)↔(i.val=0∧j.val=0)∨(i.val=A∧j.val=B))→
  ∀ (i:Fin (A+1)) (j:Fin (B+1)),G.Adj (p i) (q j)→
  ∃ w:V,w≠p i∧w≠q j∧(∃ t,p t=w)∧¬(G.Adj (p i) w↔G.Adj (q j) w):=by
  intro A B hA hB p q hp hq hdj hadj' i j hij
  rcases (hadj' i j).mp hij with ⟨hi0,hj0⟩|⟨hiA,hjB⟩
  ·refine ⟨p ⟨1,by omega⟩,
    fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega,
    hdj _ j,⟨⟨1,by omega⟩,rfl⟩,?_⟩
   intro hiff
   have h1:G.Adj (p i) (p ⟨1,by omega⟩):=(hp.2 _ _).mpr (Or.inl (by dsimp only;omega))
   have h2:=(hadj' _ j).mp (hiff.mp h1).symm;dsimp only at h2;omega
  ·refine ⟨p ⟨A-1,by omega⟩,
    fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega,
    hdj _ j,⟨⟨A-1,by omega⟩,rfl⟩,?_⟩
   intro hiff
   have h1:G.Adj (p i) (p ⟨A-1,by omega⟩):=(hp.2 _ _).mpr (Or.inr (by dsimp only;omega))
   have h2:=(hadj' _ j).mp (hiff.mp h1).symm;dsimp only at h2;omega
 rcases hu with ⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩<;>rcases hv with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=f8 P.hL1 P.hL2 P.p1 P.p2 P.hp1 P.hp2 P.hd12 P.ha12 i j hadj
  exact ⟨w,h1,h2,hw.elim Ol (u9 ∘ Ol),hd⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=g0 P.hL1 P.hL2 P.p1 P.p2 P.hp1 P.hp2 P.hd12 P.ha12 i j hadj
  exact ⟨w,h1,h2,Ol hw,hd⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=g0 P.hL1 P.hL3 P.p1 P.p3 P.hp1 P.hp3 P.hd13 P.ha13 i j hadj
  exact ⟨w,h1,h2,Ol hw,hd⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=g0 P.hL2 P.hL1 P.p2 P.p1 P.hp2 P.hp1 (fun a b h=>P.hd12 b a h.symm)
   (fun a b=>by rw [G.adj_comm,P.ha12];tauto) i j hadj
  exact ⟨w,h1,h2,u9 (Ol hw),hd⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=f8 P.hL2 P.hL1 P.p2 P.p1 P.hp2 P.hp1 (fun a b h=>P.hd12 b a h.symm)
   (fun a b=>by rw [G.adj_comm,P.ha12];tauto) i j hadj
  exact ⟨w,h1,h2,hw.elim (u9 ∘ Ol) Ol,hd⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=g0 P.hL2 P.hL3 P.p2 P.p3 P.hp2 P.hp3 P.hd23 P.ha23 i j hadj
  exact ⟨w,h1,h2,u9 (Ol hw),hd⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=g0 P.hL3 P.hL1 P.p3 P.p1 P.hp3 P.hp1 (fun a b h=>P.hd13 b a h.symm)
   (fun a b=>by rw [G.adj_comm,P.ha13];tauto) i j hadj
  exact ⟨w,h1,h2,u9 (u9 hw),hd⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=g0 P.hL3 P.hL2 P.p3 P.p2 P.hp3 P.hp2 (fun a b h=>P.hd23 b a h.symm)
   (fun a b=>by rw [G.adj_comm,P.ha23];tauto) i j hadj
  exact ⟨w,h1,h2,u9 (u9 hw),hd⟩
 ·obtain ⟨w,h1,h2,hw,hd⟩:=f8 P.hL3 P.hL1 P.p3 P.p1 P.hp3 P.hp1 (fun a b h=>P.hd13 b a h.symm)
   (fun a b=>by rw [G.adj_comm,P.ha13];tauto) i j hadj
  exact ⟨w,h1,h2,hw.elim (u9 ∘ u9) Ol,hd⟩
def repGraph {V:Type} (G:SimpleGraph V) (a:V→ℕ) :
 SimpleGraph (Σ v:V,Fin (a v)) where
 Adj p q:=p≠q∧(p.1=q.1∨G.Adj p.1 q.1)
 symm:=⟨fun _ _ ⟨hne,h⟩=>⟨hne.symm,h.elim (fun he=>Ol he.symm) (fun ha=>u9 ha.symm)⟩⟩
 loopless:=⟨fun _ ⟨h,_⟩=>h rfl⟩
theorem repGraph_prismFree {V:Type} {G:SimpleGraph V} {a:V→ℕ}
 (hnp:¬ Nonempty (IsPrismData G)) :
 ¬ Nonempty (IsPrismData (repGraph G a)):=by
 rintro ⟨P⟩
 have f9:∀ u v:Σ v:V,Fin (a v),
  ((∃ i,P.p1 i=u)∨(∃ i,P.p2 i=u)∨(∃ i,P.p3 i=u))→
  ((∃ i,P.p1 i=v)∨(∃ i,P.p2 i=v)∨(∃ i,P.p3 i=v))→
  u.1=v.1→u=v:=by
  intro u v hu hv hfst
  by_contra hne
  have hadj:(repGraph G a).Adj u v:=⟨hne,Ol hfst⟩
  obtain ⟨w,hwu,hwv,_,g1⟩:=prism_no_true_twins P u v hne hadj hu hv
  by_cases g0:w.1=u.1
  ·exact g1 ⟨fun _=>⟨hwv.symm,Ol (hfst.symm.trans g0.symm)⟩,
    fun _=>⟨hwu.symm,Ol g0.symm⟩⟩
  ·have h1:(repGraph G a).Adj u w↔G.Adj u.1 w.1:=
    ⟨fun h=>h.2.resolve_left (Ne.symm g0),fun h=>⟨hwu.symm,u9 h⟩⟩
   have h2:(repGraph G a).Adj v w↔G.Adj v.1 w.1:=
    ⟨fun h=>h.2.resolve_left (fun he=>g0 (he.symm.trans hfst.symm)),fun h=>⟨hwv.symm,u9 h⟩⟩
   exact g1 (by rw [h1,h2,hfst])
 have f8:∀ u v:Σ v:V,Fin (a v),
  ((∃ i,P.p1 i=u)∨(∃ i,P.p2 i=u)∨(∃ i,P.p3 i=u))→
  ((∃ i,P.p1 i=v)∨(∃ i,P.p2 i=v)∨(∃ i,P.p3 i=v))→
  (G.Adj u.1 v.1↔(repGraph G a).Adj u v):=fun u v hu hv=>by
  constructor
  ·intro h;exact ⟨fun he=>G.loopless.irrefl u.1 (he ▸ h),u9 h⟩
  ·rintro ⟨hne,hfst|ha⟩;exact absurd (f9 u v hu hv hfst) hne;exact ha
 exact hnp ⟨{
  L1:=P.L1,L2:=P.L2,L3:=P.L3,hL1:=P.hL1,hL2:=P.hL2,hL3:=P.hL3,
  p1:=fun i=>(P.p1 i).1,p2:=fun i=>(P.p2 i).1,p3:=fun i=>(P.p3 i).1,
  hp1:=⟨fun i j h=>P.hp1.1 (f9 _ _ (Ol ⟨i,rfl⟩) (Ol ⟨j,rfl⟩) h),
   fun i j=>(f8 _ _ (Ol ⟨i,rfl⟩) (Ol ⟨j,rfl⟩)).trans (P.hp1.2 i j)⟩,
  hp2:=⟨fun i j h=>P.hp2.1 (f9 _ _ (u9 (Ol ⟨i,rfl⟩)) (u9 (Ol ⟨j,rfl⟩)) h),
   fun i j=>(f8 _ _ (u9 (Ol ⟨i,rfl⟩)) (u9 (Ol ⟨j,rfl⟩))).trans (P.hp2.2 i j)⟩,
  hp3:=⟨fun i j h=>P.hp3.1 (f9 _ _ (u9 (u9 ⟨i,rfl⟩)) (u9 (u9 ⟨j,rfl⟩)) h),
   fun i j=>(f8 _ _ (u9 (u9 ⟨i,rfl⟩)) (u9 (u9 ⟨j,rfl⟩))).trans (P.hp3.2 i j)⟩,
  hd12:=fun i j h=>P.hd12 i j (f9 _ _ (Ol ⟨i,rfl⟩) (u9 (Ol ⟨j,rfl⟩)) h),
  hd13:=fun i j h=>P.hd13 i j (f9 _ _ (Ol ⟨i,rfl⟩) (u9 (u9 ⟨j,rfl⟩)) h),
  hd23:=fun i j h=>P.hd23 i j (f9 _ _ (u9 (Ol ⟨i,rfl⟩)) (u9 (u9 ⟨j,rfl⟩)) h),
  ha12:=fun i j=>(f8 _ _ (Ol ⟨i,rfl⟩) (u9 (Ol ⟨j,rfl⟩))).trans (P.ha12 i j),
  ha13:=fun i j=>(f8 _ _ (Ol ⟨i,rfl⟩) (u9 (u9 ⟨j,rfl⟩))).trans (P.ha13 i j),
  ha23:=fun i j=>(f8 _ _ (u9 (Ol ⟨i,rfl⟩)) (u9 (u9 ⟨j,rfl⟩))).trans (P.ha23 i j)}⟩
open scoped Classical in
private def IC {V:Type} (G:SimpleGraph V) (T:Finset V) (x:V):Prop:=
 ∀ t∈T,G.Adj x t
private def y7 {V:Type} (G:SimpleGraph V) (T:Finset V):Prop:=
 ∀ u (hu:u∈T) v (hv:v∈T),(Gᶜ.induce (T:Set V)).Reachable ⟨u,hu⟩ ⟨v,hv⟩
private lemma c7 {V:Type} (G:SimpleGraph V) (v:V):y7 G {v}:=by
 intro a ha b hb
 have ha':a=v:=ms ha
 have hb':b=v:=ms hb
 subst ha' hb';exact rr _
open scoped Classical in
private lemma k6 {V:Type} {G:SimpleGraph V} {T:Finset V} {z:V}
 (hT:y7 G T) (hnc:¬IC G T z) (hz:z∉T) :
 y7 G (insert z T):=by
 unfold IC at hnc;push Not at hnc
 obtain ⟨t,htT,g0⟩:=hnc
 have f8:(Gᶜ.induce ((insert z T:Finset V):Set V)).Reachable
  ⟨z,Finset.mem_insert_self z T⟩ ⟨t,Finset.mem_insert_of_mem htT⟩:=
  ar ⟨fun h=>hz (by change z=t at h;rw [h];exact htT),g0⟩
 have f9:∀ u (hu:u∈insert z T),
  (Gᶜ.induce ((insert z T:Finset V):Set V)).Reachable ⟨u,hu⟩ ⟨t,Finset.mem_insert_of_mem htT⟩:=by
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl|huT
  ·exact f8
  ·exact q6 (G:=Gᶜ) (fun w hw=>Finset.mem_insert_of_mem hw) huT htT (hT u huT t htT)
 intro u hu v hv;exact (f9 u hu).trans (f9 v hv).symm
private lemma q8 {V:Type} [DecidableEq V] {G:SimpleGraph V} {T:Finset V}
 (hst:∀ a∈T,∀ b∈T,¬G.Adj a b) (t:V):y7 G (T.erase t):=by
 intro a ha b hb
 by_cases hab:a=b
 ·subst hab;exact rr _
 ·exact ar ⟨hab,hst a (u8 ha) b (u8 hb)⟩
private lemma c8 {V:Type} {G:SimpleGraph V} {T:Finset V} {x:V}
 (hc:IC G T x):x∉T:=fun hx=>G.loopless.irrefl x (hc x hx)
private lemma c9 {V:Type} {G:SimpleGraph V} {U T:Finset V} {x:V}
 (hUT:U⊆T) (hc:IC G T x):IC G U x:=fun t ht=>hc t (hUT ht)
open scoped Classical in
private noncomputable def tc {V:Type} (G:SimpleGraph V) (T:Finset V)
 {L:ℕ} (p:Fin (L+1)→V):ℕ:=
 (Finset.univ.filter fun i:Fin L=>
  IC G T (p ⟨i.val,by omega⟩)∧IC G T (p ⟨i.val+1,by omega⟩)).card
private lemma d2 {V:Type} {G:SimpleGraph V} {T:Finset V}
 {L1 L2:ℕ} {p1:Fin (L1+1)→V} {p2:Fin (L2+1)→V}
 (heq:L1=L2) (hp:∀ i:Fin (L1+1),p1 i=p2 ⟨i.val,by omega⟩) :
 tc G T p1=tc G T p2:=by
 subst heq
 have:p1=p2:=funext hp
 subst this;rfl
open scoped Classical in
private lemma v3 {V:Type} {G:SimpleGraph V} {T:Finset V}
 (p:Fin 1→V):tc G T p=0:=by
 simp [tc]
open scoped Classical in
private lemma d3 {V:Type} {G:SimpleGraph V} {T:Finset V}
 (p:Fin 2→V) :
 tc G T p =
  if IC G T (p ⟨0,by omega⟩)∧IC G T (p ⟨1,by omega⟩) then 1 else 0:=by
 classical
 unfold tc
 by_cases h:IC G T (p ⟨0,by omega⟩)∧IC G T (p ⟨1,by omega⟩)
 ·rw [if_pos h]
  have:(Finset.univ.filter fun i:Fin 1=>
   IC G T (p ⟨i.val,by omega⟩)∧IC G T (p ⟨i.val+1,by omega⟩))={⟨0,by omega⟩}:=by
   ext i;fin_cases i;exact ⟨fun _=>u1 _,fun _=>u4 ⟨mem_univ _,h⟩⟩
  rw [this];simp
 ·simp only [h,↓reduceIte,card_eq_zero,filter_eq_empty_iff]
  exact fun i _=>by fin_cases i;exact h
open scoped Classical in
private lemma d4 {V:Type} {G:SimpleGraph V} {T:Finset V}
 {L:ℕ} {p:Fin (L+1)→V}
 (h:∀ i:Fin L,¬(IC G T (p ⟨i.val,by omega⟩)∧IC G T (p ⟨i.val+1,by omega⟩))) :
 tc G T p=0:=by
 classical
 unfold tc;rw [card_eq_zero,filter_eq_empty_iff]
 exact fun i _=>h i
private lemma w4 {V:Type} {G:SimpleGraph V} {T:Finset V}
 {L:ℕ} {p:Fin (L+1)→V} (hL:2≤ L)
 (h:∀ i:Fin (L+1), 0 < i.val→i.val < L→¬IC G T (p i)) :
 tc G T p=0:=by
 refine d4 fun i ⟨h1,h2⟩=>?_
 by_cases hi0:i.val=0
 ·exact h ⟨i.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) h2
 ·exact h ⟨i.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) h1
private lemma d5 {V:Type} {G:SimpleGraph V} {T:Finset V}
 {L:ℕ} (p:Fin (L+1)→V) :
 tc G T (fun i:Fin (L+1)=>p ⟨L-i.val,by omega⟩)=tc G T p:=by
 classical
 unfold tc
 let e:Fin L ≃ Fin L:=
  ⟨fun i=>⟨L-1-i.val,by omega⟩,fun i=>⟨L-1-i.val,by omega⟩,
   fun i=>fe (by dsimp only;omega),fun i=>fe (by dsimp only;omega)⟩
 refine Finset.card_bij (fun i _=>e i) ?_ ?_ ?_
 ·intro i hi
  simp only [mem_filter,mem_univ,true_and] at hi ⊢
  have h1:(⟨L-i.val,by omega⟩:Fin (L+1))=⟨(e i).val+1,by omega⟩:=fe (by simp only [e,Equiv.coe_fn_mk];omega)
  have h2:(⟨L-(i.val+1),by omega⟩:Fin (L+1))=⟨(e i).val,by omega⟩:=fe (by simp only [e,Equiv.coe_fn_mk];omega)
  rw [h1,h2] at hi;exact hi.symm
 ·intro i j _ _ h;exact e.injective h
 ·intro j hj
  refine ⟨e j,?_,fe (by simp only [e,Equiv.coe_fn_mk];omega)⟩
  simp only [mem_filter,mem_univ,true_and] at hj ⊢
  have h1:(⟨L-(e j).val,by omega⟩:Fin (L+1))=⟨j.val+1,by omega⟩:=fe (by simp only [e,Equiv.coe_fn_mk];omega)
  have h2:(⟨L-((e j).val+1),by omega⟩:Fin (L+1))=⟨j.val,by omega⟩:=fe (by simp only [e,Equiv.coe_fn_mk];omega)
  rw [h1,h2];exact hj.symm
private lemma d6 {V:Type} {G:SimpleGraph V} {T:Finset V}
 {L k:ℕ} (hk:k≤ L) (p:Fin (L+1)→V) :
 tc G T p =
  tc G T (fun i:Fin (k+1)=>p ⟨i.val,by omega⟩) +
  tc G T (fun i:Fin (L-k+1)=>p ⟨k+i.val,by omega⟩):=by
 classical
 unfold tc
 let P:Fin L→Prop:=fun i=>
  IC G T (p ⟨i.val,by omega⟩)∧IC G T (p ⟨i.val+1,by omega⟩)
 let sA:=(Finset.univ.filter fun i:Fin k=>P ⟨i.val,by omega⟩).image (fun i:Fin k=>(⟨i.val,by omega⟩:Fin L))
 let sB:=(Finset.univ.filter fun i:Fin (L-k)=>P ⟨k+i.val,by omega⟩).image (fun i:Fin (L-k)=>(⟨k+i.val,by omega⟩:Fin L))
 have hdj:Disjoint sA sB:=by
  rw [disjoint_left];intro x hxA hxB
  obtain ⟨a,_,rfl⟩:=Finset.mem_image.mp hxA
  obtain ⟨b,_,hab⟩:=Finset.mem_image.mp hxB
  have:=z9 hab;dsimp only at this;omega
 have f8:Finset.univ.filter P=sA∪sB:=by
  ext i;simp only [mem_filter,mem_univ,true_and,Finset.mem_union,sA,sB,Finset.mem_image]
  constructor
  ·intro hi
   by_cases hlt:i.val < k
   ·exact Ol ⟨⟨i.val,hlt⟩,hi,fe rfl⟩
   ·refine Or.inr ⟨⟨i.val-k,by omega⟩,?_,fe (by dsimp only;omega)⟩;dsimp only [P] at hi ⊢;exact ⟨(show p ⟨k+(i.val-k),by omega⟩=p ⟨i.val,by omega⟩ by congr 1;exact fe (by dsimp only;omega)) ▸ hi.1,(show p ⟨k+(i.val-k)+1,by omega⟩=p ⟨i.val+1,by omega⟩ by congr 1;exact fe (by dsimp only;omega)) ▸ hi.2⟩
  ·rintro (⟨a,ha,rfl⟩|⟨b,hb,rfl⟩)
   ·exact ha
   ·exact hb
 have hA:sA.card=(Finset.univ.filter fun i:Fin k=>
  IC G T (p ⟨i.val,by omega⟩)∧IC G T (p ⟨i.val+1,by omega⟩)).card:=by
  rw [Finset.card_image_of_injective _ (fun a b h=>fe (by have:=z9 h;dsimp only at this;omega))]
 have hB:sB.card=(Finset.univ.filter fun i:Fin (L-k)=>
  IC G T (p ⟨k+i.val,by omega⟩)∧IC G T (p ⟨k+(i.val+1),by omega⟩)).card:=by
  rw [Finset.card_image_of_injective _ (fun a b h=>fe (by have:=z9 h;dsimp only at this;omega))]
  exact ca Finset.card (Finset.filter_congr fun i _=>by dsimp only [P];rw [show (⟨k+i.val+1,by omega⟩:Fin (L+1))=⟨k+(i.val+1),by omega⟩ from fe (by dsimp only;omega)])
 change (Finset.univ.filter P).card=_
 rw [f8,card_union_of_disjoint hdj,hA,hB]
private lemma v7 {V:Type} {G:SimpleGraph V} {T:Finset V}
 {L:ℕ} {p:Fin (L+1)→V} (ho:Odd (tc G T p)) :
 ∃ i:Fin L,IC G T (p ⟨i.val,by omega⟩)∧IC G T (p ⟨i.val+1,by omega⟩):=by
 classical
 have f8:0 < tc G T p:=by rw [odd_iff] at ho;omega
 obtain ⟨i,hi⟩:=card_pos.mp f8
 exact ⟨i,(u3 hi).2⟩
private lemma d7 {V:Type} {G:SimpleGraph V} {T:Finset V}
 (Q:V→Prop):∀ (L:ℕ) (p:Fin (L+1)→V),
  1≤ L→Q (p ⟨0,by omega⟩)→Q (p ⟨L,by omega⟩)→Odd (tc G T p)→
  ∃ (r s:ℕ) (hrs:r < s) (hsL:s≤ L),Q (p ⟨r,by omega⟩)∧Q (p ⟨s,by omega⟩)∧
   (∀ (i:ℕ),r < i→(his:i < s)→¬Q (p ⟨i,by omega⟩))∧
   Odd (tc G T (fun i:Fin (s-r+1)=>p ⟨r+i.val,by omega⟩)):=by
 intro L
 induction L using Nat.strong_induction_on with
 | h L ih=>
  intro p hL hQ0 hQL hodd
  classical
  let S:Finset ℕ:=(Finset.range (L+1)).filter fun k=>0 < k∧∃ hk:k≤ L,Q (p ⟨k,by omega⟩)
  have g5:S.Nonempty:=⟨L,u4 ⟨mem_range.mpr (by omega),by omega,le_rfl,hQL⟩⟩
  obtain ⟨s,hsS,g1⟩:=exists_min_image S id g5
  obtain ⟨_,hs_pos,hs_le,g6⟩:=u3 hsS
  have f8:∀ (i:ℕ), 0 < i→(his:i < s)→¬Q (p ⟨i,by omega⟩):=fun i hi0 his hQi=>by
   have:=g1 i (u4 ⟨mem_range.mpr (by omega),hi0,by omega,hQi⟩)
   dsimp only [id] at this;omega
  have hsp:=d6 (G:=G) (T:=T) hs_le p
  by_cases g2:Odd (tc G T (fun i:Fin (s+1)=>p ⟨i.val,by omega⟩))
  ·refine ⟨0,s,hs_pos,hs_le,hQ0,g6,f8,?_⟩
   rwa [d2 (p1:=fun i:Fin (s-0+1)=>p ⟨0+i.val,by omega⟩) (p2:=fun i:Fin (s+1)=>p ⟨i.val,by omega⟩) (by omega) (fun i=>by dsimp only;congr 1;exact fe (by dsimp only;omega))]
  ·have f9:Odd (tc G T (fun i:Fin (L-s+1)=>p ⟨s+i.val,by omega⟩)):=by
    rw [odd_iff] at hodd ⊢;rw [x8,even_iff] at g2;omega
   have g4:s < L:=by
    by_contra hge;have heq:s=L:=by omega
    have g0:tc G T (fun i:Fin (L-s+1)=>p ⟨s+i.val,by omega⟩)=0:=
     d4 fun i=>by have:=i.isLt;omega
    rw [g0] at f9;exact x9 f9
   obtain ⟨r',s',hlt',hle',hQr',hQs',hno',g3⟩:=
    ih (L-s) (by omega) (fun i=>p ⟨s+i.val,by omega⟩) (by omega)
     (by simpa using g6) (by convert hQL using 2;exact fe (by dsimp only;omega)) f9
   refine ⟨s+r',s+s',by omega,by omega,hQr',hQs',
    fun i h1 h2=>by
     have:=hno' (i-s) (by omega) (by omega)
     rwa [show (⟨s+(i-s),by omega⟩:Fin (L+1))=⟨i,by omega⟩ from fe (by dsimp only;omega)] at this,?_⟩
   rwa [d2 (p1:=fun i:Fin (s+s'-(s+r')+1)=>p ⟨s+r'+i.val,by omega⟩) (p2:=fun i:Fin (s'-r'+1)=>p ⟨s+(r'+i.val),by omega⟩) (by omega) (fun i=>by dsimp only;congr 1;exact fe (by dsimp only;omega))]
private lemma w5 {V:Type} (Q:V→Prop) {L:ℕ} (p:Fin (L+1)→V)
 (hex:∃ i:Fin (L+1),Q (p i)) :
 ∃ m:Fin (L+1),Q (p m)∧∀ i:Fin (L+1),i.val < m.val→¬Q (p i):=by
 classical
 let S:Finset (Fin (L+1)):=Finset.univ.filter fun i=>Q (p i)
 obtain ⟨i₀,hi₀⟩:=hex
 obtain ⟨m,hmS,f8⟩:=exists_min_image S Fin.val ⟨i₀,u4 ⟨mem_univ _,hi₀⟩⟩
 refine ⟨m,(u3 hmS).2,fun i hi hQi=>?_⟩
 have:=f8 i (u4 ⟨mem_univ _,hQi⟩);omega
private lemma w6 {V:Type} (Q:V→Prop) {L:ℕ} (p:Fin (L+1)→V)
 (hex:∃ i:Fin (L+1),Q (p i)) :
 ∃ m:Fin (L+1),Q (p m)∧∀ i:Fin (L+1),m.val < i.val→¬Q (p i):=by
 classical
 let S:Finset (Fin (L+1)):=Finset.univ.filter fun i=>Q (p i)
 obtain ⟨i₀,hi₀⟩:=hex
 obtain ⟨m,hmS,f8⟩:=exists_max_image S Fin.val ⟨i₀,u4 ⟨mem_univ _,hi₀⟩⟩
 refine ⟨m,(u3 hmS).2,fun i hi hQi=>?_⟩
 have:=f8 i (u4 ⟨mem_univ _,hQi⟩);omega
structure IH {V:Type} (G:SimpleGraph V) where
 len:ℕ
 hlen:4≤ len
 f:Fin len→V
 hinj:Injective f
 hadj:∀ i j:Fin len,i≠j→(G.Adj (f i) (f j)↔CA len i j)
private lemma d8 {V:Type} {G:SimpleGraph V} (hb:IsBerge G) (H:IH G) :
 Even H.len:=by
 by_contra hne
 exact j3 hb (by have:=x7.mp hne;rw [odd_iff] at this;have:=H.hlen;omega)
  (x7.mp hne) H.f H.hinj H.hadj
private def w7 {V:Type} {G:SimpleGraph V} (H:IH G) (i0:Fin H.len):IH G where
 len:=H.len
 hlen:=H.hlen
 f:=fun a=>H.f ⟨(i0.val+a.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩
 hinj:=fun a b h=>by
  have hv:=z9 (H.hinj h);dsimp only at hv
  have ha:=a.isLt;have hb:=b.isLt;have hi:=i0.isLt
  by_cases ha':i0.val+a.val < H.len<;>by_cases hb':i0.val+b.val < H.len
  ·rw [x4 ha',x4 hb'] at hv;exact fe (by omega)
  ·rw [x4 ha',show i0.val+b.val=(i0.val+b.val-H.len)+H.len by omega,
    add_mod_right,x4 (by omega)] at hv;exact fe (by omega)
  ·rw [x4 hb',show i0.val+a.val=(i0.val+a.val-H.len)+H.len by omega,
    add_mod_right,x4 (by omega)] at hv;exact fe (by omega)
  ·rw [show i0.val+a.val=(i0.val+a.val-H.len)+H.len by omega,
    show i0.val+b.val=(i0.val+b.val-H.len)+H.len by omega,
    add_mod_right,add_mod_right,x4 (by omega),x4 (by omega)] at hv
   exact fe (by omega)
 hadj:=fun a b hab=>by
  have hk:2≤ H.len:=by have:=H.hlen;omega
  have hne:(⟨(i0.val+a.val) % H.len,mod_lt _ (by omega)⟩:Fin H.len) ≠
   ⟨(i0.val+b.val) % H.len,mod_lt _ (by omega)⟩:=fun h=>by
   have hv:=z9 h;dsimp only at hv
   have ha:=a.isLt;have hb:=b.isLt;have hi:=i0.isLt
   by_cases ha':i0.val+a.val < H.len<;>by_cases hb':i0.val+b.val < H.len
   ·rw [x4 ha',x4 hb'] at hv;exact hab (fe (by omega))
   ·rw [x4 ha',show i0.val+b.val=(i0.val+b.val-H.len)+H.len by omega,
     add_mod_right,x4 (by omega)] at hv;omega
   ·rw [x4 hb',show i0.val+a.val=(i0.val+a.val-H.len)+H.len by omega,
     add_mod_right,x4 (by omega)] at hv;omega
   ·rw [show i0.val+a.val=(i0.val+a.val-H.len)+H.len by omega,
     show i0.val+b.val=(i0.val+b.val-H.len)+H.len by omega,
     add_mod_right,add_mod_right,x4 (by omega),x4 (by omega)] at hv
    exact hab (fe (by omega))
  rw [H.hadj _ _ hne,←b0 hk,←b0 hk]
  have:NeZero H.len:=⟨by omega⟩
  have hmk:∀ w:Fin H.len,(⟨(i0.val+w.val) % H.len,mod_lt _ (by omega)⟩:Fin H.len)=i0+w:=
   fun w=>fe (by simp [Fin.val_add])
  simp only [SimpleGraph.cycleGraph_adj',hmk,add_sub_add_left_eq_sub]
private lemma d9 {V:Type} {G:SimpleGraph V} (H:IH G)
 {a b:ℕ} (hab:a≤ b) (hb:b < H.len) (hnot:b-a < H.len-1) :
 IP G (b-a) (fun i=>H.f ⟨a+i.val,by omega⟩):=
 ⟨fun i j h=>fe (by have:=z9 (H.hinj h);dsimp only at this;omega),
  fun i j=>by
   by_cases hij:i=j
   ·subst hij;simp
   ·have hne:(⟨a+i.val,by omega⟩:Fin H.len)≠⟨a+j.val,by omega⟩:=
     fun h=>hij (fe (by have:=z9 h;dsimp only at this;omega))
    rw [H.hadj _ _ hne];unfold CA;dsimp only;omega⟩
private noncomputable def w8 {V:Type} (G:SimpleGraph V) (T:Finset V)
 (H:IH G):ℕ:=
 letI:=Classical.decPred fun i:Fin H.len=>
  IC G T (H.f i)∧IC G T (H.f ⟨(i.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩)
 (Finset.univ.filter fun i:Fin H.len=>
  IC G T (H.f i)∧IC G T (H.f ⟨(i.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩)).card
private lemma w9 {V:Type} {G:SimpleGraph V} {D:Set V}
 (H:IH G) (hD:∀ i:Fin H.len,H.f i∈D) (a b:Fin H.len) :
 (G.induce D).Reachable ⟨H.f a,hD a⟩ ⟨H.f b,hD b⟩:=by
 have h0:∀ x:Fin H.len,(G.induce D).Reachable ⟨H.f ⟨0,by have:=H.hlen;omega⟩,hD _⟩ ⟨H.f x,hD x⟩:=fun x=>by
  have hgo:∀ k:ℕ,(hk:k < H.len)→
   (G.induce D).Reachable ⟨H.f ⟨0,by have:=H.hlen;omega⟩,hD _⟩ ⟨H.f ⟨k,hk⟩,hD _⟩:=by
   intro k;induction k with
   | zero=>intro _;exact rr _
   | succ k ihk=>
    intro hk
    exact (ihk (by omega)).trans (ar ((H.hadj ⟨k,by omega⟩ ⟨k+1,hk⟩ (fun h=>by have:=z9 h;dsimp only at this;omega)).mpr (Or.inl rfl)))
  exact hgo x.val x.isLt
 exact (h0 a).symm.trans (h0 b)
private lemma f0 {V:Type} {G:SimpleGraph V} {T:Finset V}
 (H:IH G) (i0:Fin H.len) :
 w8 G T (w7 H i0)=w8 G T H:=by
 classical
 unfold w8
 have g0:0 < H.len:=by have:=H.hlen;omega
 refine Finset.card_bij (fun a _=>(⟨(i0.val+a.val) % H.len,mod_lt _ g0⟩:Fin H.len)) ?_ ?_ ?_
 ·intro a ha
  have ha':=((@mem_filter _ _ (Classical.decPred _) Finset.univ a).mp ha).2
  dsimp only [w7] at ha'
  have f8:(⟨(i0.val+(a.val+1) % H.len) % H.len,mod_lt _ g0⟩:Fin H.len) =
   ⟨((i0.val+a.val) % H.len+1) % H.len,mod_lt _ g0⟩:=
   fe (by dsimp only;rw [add_mod i0.val,mod_mod,←add_mod,add_mod _ 1,mod_mod,←add_mod,Nat.add_assoc])
  exact (@mem_filter _ _ (Classical.decPred _) Finset.univ _).mpr ⟨mem_univ _,ha'.1,by rw [←f8];exact ha'.2⟩
 ·intro a _ b _ h
  have hv:=z9 h;dsimp only at hv
  have ha:a.val < H.len:=a.isLt;have hb:b.val < H.len:=b.isLt;have hi:i0.val < H.len:=i0.isLt
  by_cases ha':i0.val+a.val < H.len<;>by_cases hb':i0.val+b.val < H.len
  ·rw [x4 ha',x4 hb'] at hv;exact fe (by omega)
  ·rw [x4 ha',show i0.val+b.val=(i0.val+b.val-H.len)+H.len by omega,
    add_mod_right,x4 (by omega)] at hv;exact fe (by omega)
  ·rw [x4 hb',show i0.val+a.val=(i0.val+a.val-H.len)+H.len by omega,
    add_mod_right,x4 (by omega)] at hv;exact fe (by omega)
  ·rw [show i0.val+a.val=(i0.val+a.val-H.len)+H.len by omega,
    show i0.val+b.val=(i0.val+b.val-H.len)+H.len by omega,
    add_mod_right,add_mod_right,x4 (by omega),x4 (by omega)] at hv
   exact fe (by omega)
 ·intro b hb
  let a:Fin H.len:=⟨(b.val+H.len-i0.val) % H.len,mod_lt _ g0⟩
  have f9:(⟨(i0.val+a.val) % H.len,mod_lt _ g0⟩:Fin H.len)=b:=
   fe (by
    dsimp only [a]
    rw [add_mod,mod_mod,←add_mod,show i0.val+(b.val+H.len-i0.val)=b.val+H.len by have:=i0.isLt;omega,
     add_mod_right,x4 b.isLt])
  refine ⟨a,?_,f9⟩
  have hb':=((@mem_filter _ _ (Classical.decPred _) Finset.univ b).mp hb).2
  refine (@mem_filter _ _ (Classical.decPred _) Finset.univ a).mpr ⟨mem_univ _,?_⟩
  dsimp only [w7]
  have f8:(⟨(i0.val+(a.val+1) % H.len) % H.len,mod_lt _ g0⟩:Fin H.len) =
   ⟨(b.val+1) % H.len,mod_lt _ g0⟩:=by
   rw [←f9];exact fe (by dsimp only;rw [add_mod i0.val,mod_mod,←add_mod,add_mod _ 1,mod_mod,←add_mod,Nat.add_assoc])
  exact ⟨by rw [f9];exact hb'.1,by rw [f8];exact hb'.2⟩
private lemma x2 {V:Type} {G:SimpleGraph V} {T:Finset V} (H:IH G) :
 w8 G T H =
  tc G T (fun i:Fin (H.len+1)=>H.f ⟨i.val % H.len,mod_lt _ (by have:=H.hlen;omega)⟩):=by
 classical
 unfold w8 tc
 have f8:0 < H.len:=by have:=H.hlen;omega
 refine Finset.card_bij (fun i _=>i) ?_ (fun _ _ _ _ h=>h) ?_
 ·intro i hi
  simp only [mem_filter,mem_univ,true_and] at hi ⊢
  simpa [x4 i.isLt] using hi
 ·intro i hi
  refine ⟨i,?_,rfl⟩
  simp only [mem_filter,mem_univ,true_and] at hi ⊢
  simpa [x4 i.isLt] using hi
private lemma f1 {V:Type} {G:SimpleGraph V} {T:Finset V}
 (H:IH G) {k:ℕ} (_hk0:0 < k) (hkL:k < H.len) :
 w8 G T H =
  tc G T (fun i:Fin (k+1)=>H.f ⟨i.val,by omega⟩) +
  tc G T (fun i:Fin (H.len-k+1)=>H.f ⟨(k+i.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩):=by
 rw [x2,d6 (by omega:k≤ H.len)]
 congr 1
 refine d2 rfl fun i=>by dsimp only;congr 1;exact fe (x4 (by omega))
private def z3 {V:Type} (G:SimpleGraph V) (T:Finset V) {L:ℕ} (p:Fin (L+1)→V):Prop:=
 3≤ L∧Odd L∧∃ u∈T,∃ v∈T,u≠v∧¬G.Adj u v∧
  (∀ i:Fin (L+1),G.Adj u (p i)↔i.val=0∨i.val=1∨i.val=L)∧
  (∀ i:Fin (L+1),G.Adj v (p i)↔i.val=0∨i.val=L-1∨i.val=L)
private def z6 {V:Type} (G:SimpleGraph V) (T:Finset V) {L:ℕ} (p:Fin (L+1)→V):Prop:=
 ∃ (hL:L=3) (M:ℕ) (q:Fin (M+1)→V), 3≤ M∧Odd M∧IP Gᶜ M q∧
  q ⟨0,by omega⟩=p ⟨1,by omega⟩∧
  q ⟨M,by omega⟩=p ⟨2,by omega⟩∧
  (∀ i:Fin (M+1), 0 < i.val→i.val < M→q i∈T)
private lemma y5 {V:Type} {G:SimpleGraph V} {T:Finset V} {L:ℕ} {p:Fin (L+1)→V}
 (h:z3 G T (fun i:Fin (L+1)=>p ⟨L-i.val,by omega⟩)):z3 G T p:=by
 obtain ⟨hL,ho,u,hu,v,hv,huv,hna,hu_a,f8⟩:=h
 refine ⟨hL,ho,v,hv,u,hu,huv.symm,fun ha=>hna ha.symm,fun i=>?_,fun i=>?_⟩
 ·have:=f8 ⟨L-i.val,by omega⟩;dsimp only at this
  rw [show (⟨L-(L-i.val),by omega⟩:Fin (L+1))=i from fe (by dsimp only;omega)] at this;rw [this];omega
 ·have:=hu_a ⟨L-i.val,by omega⟩;dsimp only at this
  rw [show (⟨L-(L-i.val),by omega⟩:Fin (L+1))=i from fe (by dsimp only;omega)] at this;rw [this];omega
private lemma y6 {V:Type} {G:SimpleGraph V} {T:Finset V} {L:ℕ} {p:Fin (L+1)→V}
 (h:z6 G T (fun i:Fin (L+1)=>p ⟨L-i.val,by omega⟩)):z6 G T p:=by
 obtain ⟨hL,M,q,hM,ho,hq,h0,hM',hT⟩:=h
 refine ⟨hL,M,fun i=>q ⟨M-i.val,by omega⟩,hM,ho,b6 hq,?_,?_,fun i hi0 hiM=>hT _ (by dsimp only;omega) (by dsimp only;omega)⟩
 ·dsimp only;rw [show (⟨M-0,by omega⟩:Fin (M+1))=⟨M,by omega⟩ from fe (by dsimp only;omega),hM'];exact ca p (fe (by dsimp only;omega))
 ·dsimp only;rw [show (⟨M-M,by omega⟩:Fin (M+1))=⟨0,by omega⟩ from fe (by dsimp only;omega),h0];exact ca p (fe (by dsimp only;omega))
private lemma j8 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {M:ℕ} (hM:2≤ M) (hMe:Even M) (q:Fin (M+1)→V) (hq:IP Gᶜ M q)
 (a0 a1 a2 a3:V) (hp:IP G 3 ![a0,a1,a2,a3])
 (hdj:∀ i j,q i≠![a0,a1,a2,a3] j)
 (ha0:∀ i,G.Adj a0 (q i)) (ha3:∀ i,G.Adj a3 (q i))
 (ha1_0:¬G.Adj a1 (q ⟨0,by omega⟩)) (ha1_pos:∀ i:Fin (M+1), 0 < i.val→G.Adj a1 (q i))
 (ha2_M:¬G.Adj a2 (q ⟨M,by omega⟩)) (ha2_lt:∀ i:Fin (M+1),i.val < M→G.Adj a2 (q i)):False:=by
 let f:Fin (M+5)→V:=fun i=>
  if h:i.val≤ M then q ⟨i.val,by omega⟩
  else if i.val=M+1 then a2
  else if i.val=M+2 then a0
  else if i.val=M+3 then a3
  else a1
 have f8:Injective f:=fun i j hij=>by
  dsimp only [f] at hij;have hi:=i.isLt;have hj:=j.isLt
  split_ifs at hij with h1 h2 h3 h4 h5 h6 h7 h8
  ·exact fe (by have:=z9 (hq.1 hij);dsimp only at this;omega)
  ·exact absurd hij (hdj _ ⟨2,by omega⟩)
  ·exact absurd hij (hdj _ ⟨0,by omega⟩)
  ·exact absurd hij (hdj _ ⟨3,by omega⟩)
  ·exact absurd hij (hdj _ ⟨1,by omega⟩)
  ·exact absurd hij.symm (hdj _ ⟨2,by omega⟩)
  ·exact fe (by omega)
  ·exact absurd (z9 (hp.1 (a₁:=⟨2,by omega⟩) (a₂:=⟨0,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd (z9 (hp.1 (a₁:=⟨2,by omega⟩) (a₂:=⟨3,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd (z9 (hp.1 (a₁:=⟨2,by omega⟩) (a₂:=⟨1,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd hij.symm (hdj _ ⟨0,by omega⟩)
  ·exact absurd (z9 (hp.1 (a₁:=⟨0,by omega⟩) (a₂:=⟨2,by omega⟩) (by simpa using hij))) (by simp)
  ·exact fe (by omega)
  ·exact absurd (z9 (hp.1 (a₁:=⟨0,by omega⟩) (a₂:=⟨3,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd (z9 (hp.1 (a₁:=⟨0,by omega⟩) (a₂:=⟨1,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd hij.symm (hdj _ ⟨3,by omega⟩)
  ·exact absurd (z9 (hp.1 (a₁:=⟨3,by omega⟩) (a₂:=⟨2,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd (z9 (hp.1 (a₁:=⟨3,by omega⟩) (a₂:=⟨0,by omega⟩) (by simpa using hij))) (by simp)
  ·exact fe (by omega)
  ·exact absurd (z9 (hp.1 (a₁:=⟨3,by omega⟩) (a₂:=⟨1,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd hij.symm (hdj _ ⟨1,by omega⟩)
  ·exact absurd (z9 (hp.1 (a₁:=⟨1,by omega⟩) (a₂:=⟨2,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd (z9 (hp.1 (a₁:=⟨1,by omega⟩) (a₂:=⟨0,by omega⟩) (by simpa using hij))) (by simp)
  ·exact absurd (z9 (hp.1 (a₁:=⟨1,by omega⟩) (a₂:=⟨3,by omega⟩) (by simpa using hij))) (by simp)
  ·exact fe (by omega)
 have h01:G.Adj a0 a1:=by simpa using (hp.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl)
 have h12:G.Adj a1 a2:=by simpa using (hp.2 ⟨1,by omega⟩ ⟨2,by omega⟩).mpr (Or.inl rfl)
 have h23:G.Adj a2 a3:=by simpa using (hp.2 ⟨2,by omega⟩ ⟨3,by omega⟩).mpr (Or.inl rfl)
 have h02:¬G.Adj a0 a2:=by intro h;have:=(hp.2 ⟨0,by omega⟩ ⟨2,by omega⟩).mp (by simpa using h);simp at this
 have h03:¬G.Adj a0 a3:=by intro h;have:=(hp.2 ⟨0,by omega⟩ ⟨3,by omega⟩).mp (by simpa using h);simp at this
 have h13:¬G.Adj a1 a3:=by intro h;have:=(hp.2 ⟨1,by omega⟩ ⟨3,by omega⟩).mp (by simpa using h);simp at this
 refine q5 hb (by omega) (by rw [even_iff] at hMe;rw [odd_iff];omega) f f8 fun i j hij=>?_
 have g5:∀ x y:Fin (M+5),x.val < y.val→(G.Adj (f x) (f y)↔¬CA (M+5) x y):=by
  intro x y hxy;dsimp only [f,CA];have hx:=x.isLt;have hy:=y.isLt
  by_cases hxM:x.val≤ M
  ·simp only [hxM,↓reduceDIte]
   by_cases hyM:y.val≤ M
   ·simp only [hyM,↓reduceDIte]
    have hne:q ⟨x.val,by omega⟩≠q ⟨y.val,by omega⟩:=fun h=>by have:=z9 (hq.1 h);dsimp only at this;omega
    have hcp:=hq.2 ⟨x.val,by omega⟩ ⟨y.val,by omega⟩
    simp only [compl_adj,hne,ne_eq,not_false_eq_true,true_and] at hcp
    exact ⟨fun h hc=>(hcp.mpr (by left;omega)) h,fun hnc=>by by_contra hna;exact absurd (hcp.mp hna) (by omega)⟩
   ·simp only [hyM,↓reduceDIte]
    split_ifs with h1 h2 h3
    ·by_cases g6:x.val=M
     ·rw [show (⟨x.val,by omega⟩:Fin (M+1))=⟨M,by omega⟩ from fe g6,G.adj_comm];simp [ha2_M];omega
     ·rw [G.adj_comm];simp [ha2_lt ⟨x.val,by omega⟩ (by dsimp only;omega)];omega
    ·rw [G.adj_comm];simp [ha0];omega
    ·rw [G.adj_comm];simp [ha3];omega
    ·by_cases hx0:x.val=0
     ·rw [show (⟨x.val,by omega⟩:Fin (M+1))=⟨0,by omega⟩ from fe hx0,G.adj_comm];exact ⟨fun h=>absurd h ha1_0,fun h=>absurd (Or.inr (Or.inr (Or.inl ⟨hx0,by omega⟩))) h⟩
     ·rw [G.adj_comm];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>ha1_pos ⟨x.val,by omega⟩ (by dsimp only;omega)⟩
  ·simp only [hxM,↓reduceDIte,show ¬(y.val≤ M) by omega]
   have g7:(x.val=M+1∧y.val=M+2)∨(x.val=M+1∧y.val=M+3)∨
    (x.val=M+1∧y.val=M+4)∨(x.val=M+2∧y.val=M+3)∨
    (x.val=M+2∧y.val=M+4)∨(x.val=M+3∧y.val=M+4):=by omega
   have f9:M+2≠M+1:=by omega
   have g0:M+3≠M+1:=by omega
   have g1:M+3≠M+2:=by omega
   have g2:M+4≠M+1:=by omega
   have g3:M+4≠M+2:=by omega
   have g4:M+4≠M+3:=by omega
   rcases g7 with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
   ·simp only [h1,h2,f9,↓reduceIte];exact ⟨fun h=>absurd h.symm h02,fun h=>False.elim (h (Or.inl trivial))⟩
   ·simp only [h1,h2,g0,g1,↓reduceIte];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>h23⟩
   ·simp only [h1,h2,g2,g3,g4,↓reduceIte];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>h12.symm⟩
   ·simp only [h1,h2,f9,g0,g1,↓reduceIte];exact ⟨fun h=>absurd h h03,fun h=>False.elim (h (Or.inl trivial))⟩
   ·simp only [h1,h2,f9,g2,g3,g4,↓reduceIte];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>h01⟩
   ·simp only [h1,h2,g0,g1,g2,g3,g4,↓reduceIte];exact ⟨fun h=>absurd h.symm h13,fun h=>False.elim (h (Or.inl trivial))⟩
 rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
 ·exact g5 i j h
 ·rw [G.adj_comm,g5 j i h];unfold CA;omega
private lemma j9 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {M:ℕ} (hM:3≤ M) (hMo:Odd M) (q:Fin (M+1)→V) (hq:IP Gᶜ M q)
 (a b c:V) (hne_ab:a≠b) (hne_ac:a≠c) (hne_bc:b≠c)
 (hdisj_a:∀ i,a≠q i) (hdisj_b:∀ i,b≠q i) (hdisj_c:∀ i,c≠q i)
 (hab:¬G.Adj a b) (hbc:¬G.Adj b c) (hac:G.Adj a c)
 (hb_all:∀ i,G.Adj b (q i))
 (ha_M:¬G.Adj a (q ⟨M,by omega⟩)) (ha_lt:∀ i:Fin (M+1),i.val < M→G.Adj a (q i))
 (hc_0:¬G.Adj c (q ⟨0,by omega⟩)) (hc_pos:∀ i:Fin (M+1), 0 < i.val→G.Adj c (q i)):False:=by
 let f:Fin (M+4)→V:=fun i=>
  if h:i.val≤ M then q ⟨i.val,by omega⟩
  else if i.val=M+1 then a
  else if i.val=M+2 then b
  else c
 have f8:Injective f:=fun i j hij=>by
  dsimp only [f] at hij;have hi:=i.isLt;have hj:=j.isLt
  split_ifs at hij with h1 h2 h3 h4 h5 h6
  ·exact fe (by have:=z9 (hq.1 hij);dsimp only at this;omega)
  ·exact absurd hij.symm (hdisj_a _)
  ·exact absurd hij.symm (hdisj_b _)
  ·exact absurd hij.symm (hdisj_c _)
  ·exact absurd hij (hdisj_a _)
  ·exact fe (by omega)
  ·exact absurd hij hne_ab
  ·exact absurd hij hne_ac
  ·exact absurd hij (hdisj_b _)
  ·exact absurd hij.symm hne_ab
  ·exact fe (by omega)
  ·exact absurd hij hne_bc
  ·exact absurd hij (hdisj_c _)
  ·exact absurd hij.symm hne_ac
  ·exact absurd hij.symm hne_bc
  ·exact fe (by omega)
 refine q5 hb (by omega) (by rw [odd_iff] at hMo ⊢;omega) f f8 fun i j hij=>?_
 have g3:∀ x y:Fin (M+4),x.val < y.val→(G.Adj (f x) (f y)↔¬CA (M+4) x y):=by
  intro x y hxy;dsimp only [f,CA];have hx:=x.isLt;have hy:=y.isLt
  by_cases hxM:x.val≤ M
  ·simp only [hxM,↓reduceDIte]
   by_cases hyM:y.val≤ M
   ·simp only [hyM,↓reduceDIte]
    have hne:q ⟨x.val,by omega⟩≠q ⟨y.val,by omega⟩:=fun h=>by have:=z9 (hq.1 h);dsimp only at this;omega
    have hcp:=hq.2 ⟨x.val,by omega⟩ ⟨y.val,by omega⟩
    simp only [compl_adj,hne,ne_eq,not_false_eq_true,true_and] at hcp
    exact ⟨fun h hc=>(hcp.mpr (by left;omega)) h,fun hnc=>by by_contra hna;exact absurd (hcp.mp hna) (by omega)⟩
   ·simp only [hyM,↓reduceDIte]
    split_ifs with h1 h2
    ·by_cases g2:x.val=M
     ·rw [show (⟨x.val,by omega⟩:Fin (M+1))=⟨M,by omega⟩ from fe g2,G.adj_comm];simp [ha_M];omega
     ·rw [G.adj_comm];simp [ha_lt ⟨x.val,by omega⟩ (by dsimp only;omega)];omega
    ·rw [G.adj_comm];simp [hb_all];omega
    ·by_cases hx0:x.val=0
     ·rw [show (⟨x.val,by omega⟩:Fin (M+1))=⟨0,by omega⟩ from fe hx0,G.adj_comm];exact ⟨fun h=>absurd h hc_0,fun h=>absurd (Or.inr (Or.inr (Or.inl ⟨hx0,by omega⟩))) h⟩
     ·rw [G.adj_comm];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hc_pos ⟨x.val,by omega⟩ (by dsimp only;omega)⟩
  ·simp only [hxM,↓reduceDIte,show ¬(y.val≤ M) by omega]
   have hp3:(x.val=M+1∧y.val=M+2)∨(x.val=M+1∧y.val=M+3)∨(x.val=M+2∧y.val=M+3):=by omega
   have f9:M+2≠M+1:=by omega
   have g0:M+3≠M+1:=by omega
   have g1:M+3≠M+2:=by omega
   rcases hp3 with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
   ·simp only [h1,h2,f9,↓reduceIte];exact ⟨fun h=>absurd h hab,fun h=>False.elim (h (Or.inl trivial))⟩
   ·simp only [h1,h2,g0,g1,↓reduceIte];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hac⟩
   ·simp only [h1,h2,f9,g0,g1,↓reduceIte];exact ⟨fun h=>absurd h hbc,fun h=>False.elim (h (Or.inl trivial))⟩
 rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
 ·exact g3 i j h
 ·rw [G.adj_comm,g3 j i h];unfold CA;omega
private lemma v8 {V:Type} {G:SimpleGraph V} (hA:IsInA G)
 {M:ℕ} (hM:1≤ M) (R:Fin (M+1)→V) (hR:IP Gᶜ M R)
 (α b β:V) (hαb:α≠b) (hαβ:α≠β) (hbβ:b≠β)
 (hdα:∀ i,α≠R i) (hdb:∀ i,b≠R i) (hdβ:∀ i,β≠R i)
 (h_αb:¬G.Adj α b) (h_bβ:¬G.Adj b β) (h_αβ:G.Adj α β)
 (hb_all:∀ i,G.Adj b (R i))
 (hα0:¬G.Adj α (R ⟨0,by omega⟩)) (hα_pos:∀ i:Fin (M+1), 0 < i.val→G.Adj α (R i))
 (hβM:¬G.Adj β (R ⟨M,by omega⟩)) (hβ_lt:∀ i:Fin (M+1),i.val < M→G.Adj β (R i)):False:=by
 let f:Fin (M+4)→V:=fun i=>
  if h:i.val≤ M then R ⟨i.val,by omega⟩
  else if i.val=M+1 then β
  else if i.val=M+2 then b
  else α
 have f8:Injective f:=fun i j hij=>by
  dsimp only [f] at hij;have hi:=i.isLt;have hj:=j.isLt
  split_ifs at hij with h1 h2 h3 h4 h5 h6
  ·exact fe (by have:=z9 (hR.1 hij);dsimp only at this;omega)
  ·exact absurd hij.symm (hdβ _)
  ·exact absurd hij.symm (hdb _)
  ·exact absurd hij.symm (hdα _)
  ·exact absurd hij (hdβ _)
  ·exact fe (by omega)
  ·exact absurd hij hbβ.symm
  ·exact absurd hij hαβ.symm
  ·exact absurd hij (hdb _)
  ·exact absurd hij hbβ
  ·exact fe (by omega)
  ·exact absurd hij hαb.symm
  ·exact absurd hij (hdα _)
  ·exact absurd hij hαβ
  ·exact absurd hij hαb
  ·exact fe (by omega)
 refine j4 hA (by omega) f f8 fun i j hij=>?_
 have g3:∀ x y:Fin (M+4),x.val < y.val→(G.Adj (f x) (f y)↔¬CA (M+4) x y):=by
  intro x y hxy;dsimp only [f,CA];have hx:=x.isLt;have hy:=y.isLt
  by_cases hxM:x.val≤ M
  ·simp only [hxM,↓reduceDIte]
   by_cases hyM:y.val≤ M
   ·simp only [hyM,↓reduceDIte]
    have hne:R ⟨x.val,by omega⟩≠R ⟨y.val,by omega⟩:=fun h=>by have:=z9 (hR.1 h);dsimp only at this;omega
    have hcp:=hR.2 ⟨x.val,by omega⟩ ⟨y.val,by omega⟩
    simp only [compl_adj,hne,ne_eq,not_false_eq_true,true_and] at hcp
    exact ⟨fun h hc=>(hcp.mpr (by left;omega)) h,fun hnc=>by by_contra hna;exact absurd (hcp.mp hna) (by omega)⟩
   ·simp only [hyM,↓reduceDIte]
    split_ifs with h1 h2
    ·by_cases g2:x.val=M
     ·rw [show (⟨x.val,by omega⟩:Fin (M+1))=⟨M,by omega⟩ from fe g2,G.adj_comm];simp [hβM];omega
     ·rw [G.adj_comm];simp [hβ_lt ⟨x.val,by omega⟩ (by dsimp only;omega)];omega
    ·rw [G.adj_comm];simp [hb_all];omega
    ·by_cases hx0:x.val=0
     ·rw [show (⟨x.val,by omega⟩:Fin (M+1))=⟨0,by omega⟩ from fe hx0,G.adj_comm];exact ⟨fun h=>absurd h hα0,fun h=>absurd (Or.inr (Or.inr (Or.inl ⟨hx0,by omega⟩))) h⟩
     ·rw [G.adj_comm];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hα_pos ⟨x.val,by omega⟩ (by dsimp only;omega)⟩
  ·simp only [hxM,↓reduceDIte,show ¬(y.val≤ M) by omega]
   have hp3:(x.val=M+1∧y.val=M+2)∨(x.val=M+1∧y.val=M+3)∨(x.val=M+2∧y.val=M+3):=by omega
   have f9:M+2≠M+1:=by omega
   have g0:M+3≠M+1:=by omega
   have g1:M+3≠M+2:=by omega
   rcases hp3 with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
   ·simp only [h1,h2,f9,↓reduceIte];exact ⟨fun h=>absurd h.symm h_bβ,fun h=>False.elim (h (Or.inl trivial))⟩
   ·simp only [h1,h2,g0,g1,↓reduceIte];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>h_αβ.symm⟩
   ·simp only [h1,h2,f9,g0,g1,↓reduceIte];exact ⟨fun h=>absurd h.symm h_αb,fun h=>False.elim (h (Or.inl trivial))⟩
 rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
 ·exact g3 i j h
 ·rw [G.adj_comm,g3 j i h];unfold CA;omega
private lemma v1 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {M:ℕ} (hM:3≤ M) (hMo:Odd M) (q:Fin (M+1)→V) (hq:IP Gᶜ M q)
 (z:V) (hdz:∀ i,z≠q i)
 (hz0:¬G.Adj z (q ⟨0,by omega⟩)) (hzM:¬G.Adj z (q ⟨M,by omega⟩))
 (hz_mid:∀ i:Fin (M+1), 0 < i.val→i.val < M→G.Adj z (q i)):False:=by
 have hb':=k8 hb
 exact w3 hb' hM (by rw [odd_iff] at hMo ⊢;omega) q hq z hdz
  ⟨hdz _,hz0⟩ ⟨hdz _,hzM⟩ (fun i hi0 hiM h=>h.2 (hz_mid i hi0 hiM))
private lemma j6 {V:Type} {G:SimpleGraph V} (hb:IsBerge G)
 {M:ℕ} (hM:2≤ M) (hMe:Even M) (q:Fin (M+1)→V) (hq:IP Gᶜ M q)
 (z w:V) (hzw_ne:z≠w) (hzw:¬G.Adj z w)
 (hdz:∀ i,z≠q i) (hdw:∀ i,w≠q i)
 (hz0:¬G.Adj z (q ⟨0,by omega⟩)) (hwM:¬G.Adj w (q ⟨M,by omega⟩))
 (hz_pos:∀ i:Fin (M+1), 0 < i.val→G.Adj z (q i))
 (hw_lt:∀ i:Fin (M+1),i.val < M→G.Adj w (q i)):False:=by
 have hb':=k8 hb
 exact v2 hb' hM (by rw [even_iff] at hMe;rw [odd_iff];omega) q hq z w hzw_ne ⟨hzw_ne,hzw⟩
  hdz hdw ⟨hdz _,hz0⟩ ⟨hdw _,hwM⟩
  (fun i hi h=>h.2 (hz_pos i hi)) (fun i hi h=>h.2 (hw_lt i hi))
private lemma k4 {V:Type} {G:SimpleGraph V} (hA:IsInA G)
 {M:ℕ} (hM:1≤ M) (R:Fin (M+1)→V) (hR:IP Gᶜ M R)
 (a b c d y:V) (hinj5:Injective ![a,b,c,d,y])
 (hda:∀ i,a≠R i) (hdb:∀ i,b≠R i) (hdc:∀ i,c≠R i)
 (hdd:∀ i,d≠R i) (hdy:∀ i,y≠R i)
 (hab:G.Adj a b) (hac:G.Adj a c) (hay:G.Adj a y)
 (hbd:G.Adj b d) (hby:G.Adj b y) (hcd:G.Adj c d)
 (had:¬G.Adj a d) (hbc:¬G.Adj b c) (hcy:¬G.Adj c y) (hdy_na:¬G.Adj d y)
 (hc_all:∀ i,G.Adj c (R i)) (hd_all:∀ i,G.Adj d (R i)) (hy_all:∀ i,G.Adj y (R i))
 (ha0:¬G.Adj a (R ⟨0,by omega⟩)) (ha_pos:∀ i:Fin (M+1), 0 < i.val→G.Adj a (R i))
 (hbM:¬G.Adj b (R ⟨M,by omega⟩)) (hb_lt:∀ i:Fin (M+1),i.val < M→G.Adj b (R i)):False:=by
 let v5:Fin 5→V:=![b,c,y,d,a]
 let f:Fin (M+6)→V:=fun i=>
  if h:i.val≤ M then R ⟨i.val,by omega⟩ else v5 ⟨i.val-(M+1),by omega⟩
 have f9:Injective v5:=fun p q hpq=>by
  have hne:∀ s t:Fin 5,s≠t→(![a,b,c,d,y]:Fin 5→V) s≠![a,b,c,d,y] t:=
   fun s t hst h=>hst (hinj5 h)
  fin_cases p<;>fin_cases q<;>simp only [v5] at hpq
  all_goals first|rfl|exact absurd hpq (hne 0 1 (by decide))|exact absurd hpq (hne 0 2 (by decide))|exact absurd hpq (hne 0 3 (by decide))|exact absurd hpq (hne 0 4 (by decide))|exact absurd hpq (hne 1 0 (by decide))|exact absurd hpq (hne 1 2 (by decide))|exact absurd hpq (hne 1 3 (by decide))|exact absurd hpq (hne 1 4 (by decide))|exact absurd hpq (hne 2 0 (by decide))|exact absurd hpq (hne 2 1 (by decide))|exact absurd hpq (hne 2 3 (by decide))|exact absurd hpq (hne 2 4 (by decide))|exact absurd hpq (hne 3 0 (by decide))|exact absurd hpq (hne 3 1 (by decide))|exact absurd hpq (hne 3 2 (by decide))|exact absurd hpq (hne 3 4 (by decide))|exact absurd hpq (hne 4 0 (by decide))|exact absurd hpq (hne 4 1 (by decide))|exact absurd hpq (hne 4 2 (by decide))|exact absurd hpq (hne 4 3 (by decide))
 have g5:∀ (i:Fin (M+1)) (k:Fin 5),v5 k≠R i:=fun i k=>by
  fin_cases k<;>simp only [v5]
  ·exact hdb i
  ·exact hdc i
  ·exact hdy i
  ·exact hdd i
  ·exact hda i
 have g0:Injective f:=fun i j hij=>by
  dsimp only [f] at hij;split_ifs at hij with hi hj
  ·exact fe (by have:=z9 (hR.1 hij);dsimp only at this;omega)
  ·exact absurd hij.symm (g5 _ _)
  ·exact absurd hij (g5 _ _)
  ·have:=z9 (f9 hij);dsimp only at this;exact fe (by omega)
 refine j4 hA (by omega) f g0 fun i j hij=>?_
 have g3:∀ x y':Fin (M+6),x.val < y'.val→(G.Adj (f x) (f y')↔¬CA (M+6) x y'):=by
  intro x y' hxy;dsimp only [f,CA];have hx:=x.isLt;have hy:=y'.isLt
  by_cases hxM:x.val≤ M
  ·simp only [hxM,↓reduceDIte]
   by_cases hyM:y'.val≤ M
   ·simp only [hyM,↓reduceDIte]
    have hne:R ⟨x.val,by omega⟩≠R ⟨y'.val,by omega⟩:=fun h=>by have:=z9 (hR.1 h);dsimp only at this;omega
    have hcp:=hR.2 ⟨x.val,by omega⟩ ⟨y'.val,by omega⟩
    simp only [compl_adj,hne,ne_eq,not_false_eq_true,true_and] at hcp
    exact ⟨fun h hc=>(hcp.mpr (by left;omega)) h,fun hnc=>by by_contra hna;exact absurd (hcp.mp hna) (by omega)⟩
   ·simp only [hyM,↓reduceDIte]
    have hk5:y'.val=M+1∨y'.val=M+2∨y'.val=M+3∨y'.val=M+4∨y'.val=M+5:=by omega
    rcases hk5 with hk|hk|hk|hk|hk
    ·have g4:v5 ⟨y'.val-(M+1),by omega⟩=b:=by simp [v5,hk]
     rw [g4];by_cases g1:x.val=M
     ·rw [show (⟨x.val,by omega⟩:Fin (M+1))=⟨M,by omega⟩ from fe g1,G.adj_comm];simp [hbM];omega
     ·rw [G.adj_comm];simp [hb_lt ⟨x.val,by omega⟩ (by dsimp only;omega)];omega
    ·have g4:v5 ⟨y'.val-(M+1),by omega⟩=c:=by simp [v5,hk]
     rw [g4,G.adj_comm];simp [hc_all];omega
    ·have g4:v5 ⟨y'.val-(M+1),by omega⟩=y:=by simp [v5,hk]
     rw [g4,G.adj_comm];simp [hy_all];omega
    ·have g4:v5 ⟨y'.val-(M+1),by omega⟩=d:=by simp [v5,hk]
     rw [g4,G.adj_comm];simp [hd_all];omega
    ·have g4:v5 ⟨y'.val-(M+1),by omega⟩=a:=by simp [v5,hk]
     rw [g4];by_cases hx0:x.val=0
     ·rw [show (⟨x.val,by omega⟩:Fin (M+1))=⟨0,by omega⟩ from fe hx0,G.adj_comm];exact ⟨fun h=>absurd h ha0,fun h=>absurd (Or.inr (Or.inr (Or.inl ⟨hx0,by omega⟩))) h⟩
     ·rw [G.adj_comm];simp only [ha_pos ⟨x.val,by omega⟩ (by dsimp only;omega),hk,true_iff,not_or,not_and];exact ⟨by omega,by omega,fun h=>absurd h hx0,fun h=>by omega⟩
  ·simp only [hxM,↓reduceDIte,show ¬(y'.val≤ M) by omega]
   have g2:(x.val=M+1∧y'.val=M+2)∨(x.val=M+1∧y'.val=M+3)∨
    (x.val=M+1∧y'.val=M+4)∨(x.val=M+1∧y'.val=M+5)∨
    (x.val=M+2∧y'.val=M+3)∨(x.val=M+2∧y'.val=M+4)∨
    (x.val=M+2∧y'.val=M+5)∨(x.val=M+3∧y'.val=M+4)∨
    (x.val=M+3∧y'.val=M+5)∨(x.val=M+4∧y'.val=M+5):=by omega
   have f8:∀ n:ℕ,M+n-(M+1)=n-1:=fun n=>by omega
   rcases g2 with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ |
    ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun h=>False.elim (hbc h),fun h=>False.elim (h (Or.inl trivial))⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hby⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hbd⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hab.symm⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun h=>False.elim (hcy h),fun h=>False.elim (h (Or.inl trivial))⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hcd⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hac.symm⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun h=>False.elim (hdy_na h.symm),fun h=>False.elim (h (Or.inl trivial))⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun _ hc=>by rcases hc with hc|hc|⟨hc,_⟩|⟨hc,_⟩<;>omega,fun _=>hay.symm⟩
   ·simp only [h1,h2,f8,v5];exact ⟨fun h=>False.elim (had h.symm),fun h=>False.elim (h (Or.inl trivial))⟩
 rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
 ·exact g3 i j h
 ·rw [G.adj_comm,g3 j i h];unfold CA;omega
private theorem wl {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hb:IsBerge G) :
 ∀ (sz:ℕ) (L:ℕ) (p:Fin (L+1)→V) (T:Finset V),
  L+1+T.card=sz→
  IP G L p→T.Nonempty→y7 G T→
  (∀ i:Fin (L+1),p i∉T)→
  IC G T (p ⟨0,x5 L⟩)→
  IC G T (p ⟨L,x6 L⟩)→
  (Even L∧Even (tc G T p))∨
  (Odd L∧Odd (tc G T p))∨
  z3 G T p∨
  z6 G T p:=by
 intro sz
 induction sz using Nat.strong_induction_on with
 | h sz ih=>
  intro L p T hsz hp hTne hTcc hdj h0c hLc
  by_cases hL0:L=0
  ·subst hL0;exact Or.inl ⟨⟨0,rfl⟩,by rw [v3];exact ⟨0,rfl⟩⟩
  by_cases hL1:L=1
  ·subst hL1
   refine u9 (Ol ⟨⟨0,rfl⟩,?_⟩)
   rw [d3,if_pos ⟨h0c,hLc⟩];exact ⟨0,rfl⟩
  have hL2:2≤ L:=by omega
  by_cases o9:∃ i:Fin (L+1), 0 < i.val∧i.val < L∧IC G T (p i)
  ·
   obtain ⟨k,hk0,hkL,hkc⟩:=o9
   have a9:∀ (K:ℕ) (q:Fin (K+1)→V) (y:V),
    IP G K q→(∀ i,q i∉T)→(∀ i,y≠q i)→
    IC G T y→(∀ i:Fin (K+1),i.val < K→¬G.Adj y (q i))→
    z3 G T q∨z6 G T q→False:=by
    intro K q y hq hqdisj hyne hyc hynoadj hbad
    rcases hbad with ⟨hK3,hKo,u,huT,v,hvT,huv,hna,hua,hva⟩|⟨hK3,N,r,hN3,hNo,hr,hr0,hrN,hrT⟩
    ·let jm:Fin (K-2+1)→V:=fun i=>q ⟨i.val+1,by omega⟩
     have e9:IP G (K-2) jm:=⟨fun i j h=>fe (by have:=z9 (hq.1 h);dsimp only [jm] at this;omega),fun i j=>by rw [hq.2];dsimp only [jm];omega⟩
     have hm1:=b8 e9 u (fun i he=>hqdisj _ (he ▸ huT))
      ((hua ⟨1,by omega⟩).mpr (u9 (Ol rfl)))
      (fun i hi=>by rw [hua ⟨i.val+1,by omega⟩];dsimp only;omega)
     have hm2:=b9 hm1 v
      (fun i=>by split_ifs;exact huv.symm;exact fun he=>hqdisj _ (he ▸ hvT))
      (by
       simp only [show K-2+1≠0 by omega,↓reduceDIte]
       have:=(hva ⟨K-1,by omega⟩).mpr (u9 (Ol rfl))
       have heq:(⟨K-2+1-1+1,by omega⟩:Fin (K+1))=⟨K-1,by omega⟩:=fe (by dsimp only;omega)
       exact (show jm ⟨K-2,by omega⟩=q ⟨K-1,by omega⟩ by dsimp only [jm];congr 1) ▸ this.symm)
      (fun i hi=>by
       split_ifs with h0
       ·exact hna
       ·intro hh;have:=(hva ⟨i.val,by omega⟩).mp (by convert hh.symm using 2;exact fe (by dsimp only;omega));dsimp only at this;omega)
     exact w3 hb (by omega) (by rw [odd_iff] at hKo ⊢;omega) _ hm2 y
      (fun i=>by
       dsimp only;split_ifs
       ·exact fun he=>c8 hyc (he ▸ hvT)
       ·exact fun he=>c8 hyc (he ▸ huT)
       ·exact hyne _)
      (by simp [hyc u huT])
      (by simp [hyc v hvT])
      (fun i hi0 hiL=>by
       dsimp only;split_ifs with h1 h2
       ·omega
       ·omega
       ·exact fun ha=>hynoadj ⟨i.val,by omega⟩ (by dsimp only;omega) (by dsimp only [jm] at ha;have ql:q ⟨i.val-1+1,by omega⟩=q ⟨i.val,by omega⟩:=ca q (fe (by dsimp only;omega));rw [ql] at ha;exact ha))
    ·exact v1 hb hN3 hNo r hr y
      (fun i=>by
       by_cases h0:i.val=0
       ·rw [show i=⟨0,by omega⟩ from fe h0,hr0];exact hyne _
       ·by_cases hN:i.val=N
        ·rw [show i=⟨N,by omega⟩ from fe hN,hrN];exact hyne _
        ·exact fun he=>c8 hyc (he ▸ hrT i (by omega) (by omega)))
      (by rw [hr0];exact hynoadj ⟨1,by omega⟩ (by dsimp only;omega))
      (by rw [hrN];exact hynoadj ⟨2,by omega⟩ (by dsimp only;omega))
      (fun i hi0 hiN=>hyc _ (hrT i hi0 hiN))
   let p1:Fin (k.val+1)→V:=fun i=>p ⟨i.val,by omega⟩
   let p2:Fin (L-k.val+1)→V:=fun i=>p ⟨k.val+i.val,by omega⟩
   have hp1:IP G k.val p1:=by simpa only [sub_zero,Nat.zero_add] using b7 hp (a:=0) (b:=k.val) (zero_le k.val) (by omega)
   have hp2:IP G (L-k.val) p2:=b7 hp (by omega) le_rfl
   have e6:=ih (k.val+1+T.card) (by omega) k.val p1 T rfl hp1 hTne hTcc (fun i=>hdj _) h0c hkc
   have a5:(Even k.val∧Even (tc G T p1))∨(Odd k.val∧Odd (tc G T p1)):=by
    rcases e6 with h|h|h|h
    ·exact Ol h
    ·exact u9 h
    ·exact False.elim (a9 k.val p1 (p ⟨L,x6 L⟩) hp1 (fun i=>hdj _)
      (fun i he=>by have:=z9 (hp.1 he);dsimp only [p1] at this;omega)
      hLc (fun i hi=>by rw [hp.2];dsimp only [p1];omega) (Or.inl h))
    ·exact False.elim (a9 k.val p1 (p ⟨L,x6 L⟩) hp1 (fun i=>hdj _)
      (fun i he=>by have:=z9 (hp.1 he);dsimp only [p1] at this;omega)
      hLc (fun i hi=>by rw [hp.2];dsimp only [p1];omega) (Or.inr h))
   have a8:=ih (L-k.val+1+T.card) (by omega) (L-k.val) p2 T rfl hp2 hTne hTcc (fun i=>hdj _)
    (by simpa [p2] using hkc)
    (by dsimp only [p2];rw [show (⟨k.val+(L-k.val),by omega⟩:Fin (L+1))=⟨L,x6 L⟩ from fe (by dsimp only;omega)];exact hLc)
   let jq:Fin (L-k.val+1)→V:=fun i=>p ⟨L-i.val,by omega⟩
   have m1:IP G (L-k.val) jq:=by
    have h:=b6 hp2
    have heq:(fun i:Fin (L-k.val+1)=>p2 (mk (L-k.val-i.val)))=jq:=
     funext fun i=>by dsimp only [jq,p2];congr 1;exact fe (by dsimp only;omega)
    rwa [heq] at h
   have e8:(Even (L-k.val)∧Even (tc G T p2))∨(Odd (L-k.val)∧Odd (tc G T p2)):=by
    rcases a8 with h|h|h|h
    ·exact Ol h
    ·exact u9 h
    ·exact False.elim (a9 (L-k.val) jq (p ⟨0,x5 L⟩) m1 (fun i=>hdj _)
      (fun i he=>by have:=z9 (hp.1 he);dsimp only [jq] at this;omega)
      h0c (fun i hi=>by rw [hp.2];dsimp only [jq];omega)
      (Ol (y5 (by
       have heq:(fun i:Fin (L-k.val+1)=>jq ⟨L-k.val-i.val,by omega⟩)=p2:=
        funext fun i=>by dsimp only [jq,p2];congr 1;exact fe (by dsimp only;omega)
       rwa [heq]))))
    ·exact False.elim (a9 (L-k.val) jq (p ⟨0,x5 L⟩) m1 (fun i=>hdj _)
      (fun i he=>by have:=z9 (hp.1 he);dsimp only [jq] at this;omega)
      h0c (fun i hi=>by rw [hp.2];dsimp only [jq];omega)
      (u9 (y6 (by
       have heq:(fun i:Fin (L-k.val+1)=>jq ⟨L-k.val-i.val,by omega⟩)=p2:=
        funext fun i=>by dsimp only [jq,p2];congr 1;exact fe (by dsimp only;omega)
       rwa [heq]))))
   have hsp:=d6 (G:=G) (T:=T) (by omega:k.val≤ L) p
   have o8:k.val≤ L:=by omega
   have n0:tc G T p1=tc G T (fun i:Fin (k.val+1)=>p (mk i.val)):=rfl
   have m6:tc G T p2=tc G T (fun i:Fin (L-k.val+1)=>p (mk (k.val+i.val))):=rfl
   rcases a5 with ⟨e1,ec1⟩|⟨o1,oc1⟩<;>rcases e8 with ⟨e2,ec2⟩|⟨o2,oc2⟩
   ·exact Or.inl ⟨by rw [even_iff] at e1 e2 ⊢;omega,by rw [hsp,←n0,←m6,even_iff];rw [even_iff] at ec1 ec2;omega⟩
   ·exact Or.inr (Or.inl ⟨by rw [even_iff] at e1;rw [odd_iff] at o2 ⊢;omega,by rw [hsp,←n0,←m6,odd_iff];rw [even_iff] at ec1;rw [odd_iff] at oc2;omega⟩)
   ·exact Or.inr (Or.inl ⟨by rw [odd_iff] at o1;rw [even_iff] at e2;rw [odd_iff];omega,by rw [hsp,←n0,←m6,odd_iff];rw [odd_iff] at oc1;rw [even_iff] at ec2;omega⟩)
   ·exact Or.inl ⟨by rw [odd_iff] at o1 o2;rw [even_iff];omega,by rw [hsp,←n0,←m6,even_iff];rw [odd_iff] at oc1 oc2;omega⟩
  ·
   push Not at o9
   by_cases hLe:Even L
   ·exact Or.inl ⟨hLe,by rw [w4 hL2 o9];exact ⟨0,rfl⟩⟩
   have hLo:Odd L:=x7.mp hLe
   have hL3:3≤ L:=by rw [odd_iff] at hLo;omega
   by_cases jk:T.card=1
   ·obtain ⟨t,rfl⟩:=Finset.card_eq_one.mp jk
    exact False.elim (w3 hb (by omega) (by rw [odd_iff] at hLo ⊢;omega) p hp t
     (fun i he=>hdj i (he ▸ u1 t))
     (h0c t (u1 t)).symm
     (hLc t (u1 t)).symm
     (fun i hi0 hiL ha=>o9 i hi0 hiL (fun w hw=>by rw [ms hw];exact ha.symm)))
   have jf:2≤ T.card:=by have:=hTne.card_pos;omega
   by_contra hno;push Not at hno
   have l8:¬z3 G T p:=fun h=>hno.2.2.1 h
   have p0:¬z6 G T p:=fun h=>hno.2.2.2 h
   have m5:∀ U:Finset V,U ⊂ T→U.Nonempty→y7 G U→Odd (tc G U p):=by
    intro U hUT hUne hUcc
    have m0:U.card < T.card:=card_lt_card hUT
    have qh:=ih (L+1+U.card) (by omega) L p U rfl hp hUne hUcc
     (fun i hm=>hdj i (hUT.subset hm))
     (c9 hUT.subset h0c) (c9 hUT.subset hLc)
    rcases qh with ⟨eL,_⟩|⟨_,oc⟩|hl|hh
    ·exact False.elim (hLe eL)
    ·exact oc
    ·obtain ⟨h3,ho,u,hu,v,hv,huv,hna,hua,hva⟩:=hl
     exact False.elim (l8 ⟨h3,ho,u,hUT.subset hu,v,hUT.subset hv,huv,hna,hua,hva⟩)
    ·obtain ⟨h3,M,q,hM3,hMo,hq,hq0,hqM,hqT⟩:=hh
     exact False.elim (p0 ⟨h3,M,q,hM3,hMo,hq,hq0,hqM,fun i hi0 hiM=>hUT.subset (hqT i hi0 hiM)⟩)
   by_cases hst:∀ a∈T,∀ b∈T,¬G.Adj a b
   ·
    have g3:∀ t∈T,
     (∀ i:Fin (L+1),G.Adj t (p i)↔i.val=0∨i.val=1∨i.val=L)∨
     (∀ i:Fin (L+1),G.Adj t (p i)↔i.val=0∨i.val=L-1∨i.val=L):=by
     intro t htT
     let U:=T.erase t
     have hUT:U ⊂ T:=erase_ssubset htT
     have hUne:U.Nonempty:=card_pos.mp (by rw [card_erase_of_mem htT];omega)
     have hUcc:y7 G U:=q8 hst t
     have t8:Odd (tc G U p):=m5 U hUT hUne hUcc
     obtain ⟨r,s,hrs,hsL,htr,hts,htnomid,l2⟩:=
      d7 (fun w=>G.Adj t w) L p (by omega) (h0c t htT).symm (hLc t htT).symm t8
     have qn:r+2≤ s:=by
      by_contra hlt;have heq:s=r+1:=by omega
      obtain ⟨i,h1,h2⟩:=v7 l2
      have hi0:i.val=0:=by omega
      have hc1:IC G T (p ⟨r,by omega⟩):=fun w hw=>by
       by_cases jg:w=t;exact jg ▸ htr.symm;exact (show (p ⟨r+i.val,by omega⟩)=p ⟨r,by omega⟩ by congr 1;exact fe (by dsimp only;omega)) ▸ h1 w (u5 ⟨jg,hw⟩)
      have hc2:IC G T (p ⟨s,by omega⟩):=fun w hw=>by
       by_cases jg:w=t;exact jg ▸ hts.symm;exact (show (p ⟨r+(i.val+1),by omega⟩)=p ⟨s,by omega⟩ by congr 1;exact fe (by dsimp only;omega)) ▸ h2 w (u5 ⟨jg,hw⟩)
      by_cases hr0:r=0
      ·exact o9 ⟨s,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) hc2
      ·exact o9 ⟨r,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) hc1
     have l6:Even (s-r):=by
      by_contra hne;have ho:Odd (s-r):=x7.mp hne
      exact w3 hb (by rw [odd_iff] at ho;omega) (by rw [odd_iff] at ho ⊢;omega)
       (fun i:Fin (s-r+1)=>p (mk (r+i.val))) (b7 hp (by omega) hsL) t
       (fun i he=>hdj _ (he ▸ htT)) (by simpa using htr) (by convert hts using 2;exact fe (by dsimp only;omega))
       (fun i hi0 hiL=>htnomid (r+i.val) (by omega) (by omega))
     obtain ⟨i_e,hie1,qf⟩:=v7 l2
     let jl:Fin (s-r+1)→V:=fun i=>p ⟨r+i.val,by omega⟩
     obtain ⟨r',hr'c,s7⟩:=w5 (IC G U) jl ⟨⟨i_e.val,by omega⟩,hie1⟩
     obtain ⟨s',hs'c,p8⟩:=w6 (IC G U) jl ⟨⟨i_e.val+1,by omega⟩,qf⟩
     have g9:r'.val < s'.val:=by
      by_contra hge
      have h1:=s7 ⟨i_e.val,by omega⟩;have h2:=p8 ⟨i_e.val+1,by omega⟩
      have:i_e.val≥ r'.val:=by by_contra hlt;exact h1 (by dsimp only;omega) hie1
      have:i_e.val+1≤ s'.val:=by by_contra hgt;exact h2 (by dsimp only;omega) qf
      omega
     have n6:tc G U jl =
      tc G U (fun i:Fin (s'.val-r'.val+1)=>jl ⟨r'.val+i.val,by omega⟩):=by
      rw [d6 (G:=G) (T:=U) (by omega:r'.val≤ s-r) jl]
      have hz1:tc G U (fun i:Fin (r'.val+1)=>jl ⟨i.val,by omega⟩)=0:=
       d4 fun j ⟨h1,_⟩=>s7 ⟨j.val,by omega⟩ (by dsimp only;omega) h1
      rw [hz1,zero_add,d6 (G:=G) (T:=U) (by omega:s'.val-r'.val≤ s-r-r'.val)]
      have jh:tc G U (fun i:Fin (s-r-r'.val-(s'.val-r'.val)+1)=>
       jl ⟨r'.val+(s'.val-r'.val+i.val),by omega⟩)=0:=
       d4 fun j ⟨_,h2⟩=>
        p8 ⟨r'.val+(s'.val-r'.val+(j.val+1)),by omega⟩ (by dsimp only;omega) h2
      rw [jh,add_zero]
     have l3:Odd (tc G U (fun i:Fin (s'.val-r'.val+1)=>jl ⟨r'.val+i.val,by omega⟩)):=by
      rwa [←n6]
     have l5:Odd (s'.val-r'.val):=by
      have qh:=ih (s'.val-r'.val+1+U.card)
       (by have:=card_lt_card hUT;omega)
       (s'.val-r'.val) (fun i=>jl ⟨r'.val+i.val,by omega⟩) U rfl
       (b7 (b7 hp (by omega) hsL) (by omega) (by omega))
       hUne hUcc (fun i hm=>hdj _ (hUT.subset hm)) hr'c (by convert hs'c using 2;exact fe (by dsimp only;omega))
      rcases qh with ⟨_,ec⟩|⟨oo,_⟩|⟨_,oo,_⟩|⟨heq,_⟩
      ·exact False.elim ((x7.mpr l3) ec)
      ·exact oo
      ·exact oo
      ·rw [heq];exact ⟨1,rfl⟩
     have e3:∀ (q:Fin (L+1)→V),IP G L q→
      (∀ i,q i∉T)→IC G T (q (mk 0))→IC G T (q (mk L))→
      (∀ i:Fin (L+1), 0 < i.val→i.val < L→¬IC G T (q i))→
      ∀ (ra sa ra' sa':ℕ) (h1:ra < ra') (h2:ra' < sa') (h3:sa'≤ sa) (h4:sa≤ L),
      G.Adj t (q (mk ra))→G.Adj t (q (mk sa))→
      (∀ (i:ℕ),ra < i→(his:i < sa)→¬G.Adj t (q (mk i)))→
      IC G U (q (mk ra'))→
      (∀ (i:ℕ),ra≤ i→(hir:i < ra')→¬IC G U (q (mk i)))→
      Odd (ra'-ra)→
      (∀ i:Fin (L+1),G.Adj t (q i)↔i.val=0∨i.val=1∨i.val=L):=by
      intro q hq hqdisj hq0c hqLc hqmid ra sa ra' sa' h1 h2 h3 h4 htra htsa htnm hra'c hminr' hodd_rr
      have m7:0 < ra:=by
       by_contra h0;push Not at h0
       exact hminr' 0 (by omega) (by omega) (c9 hUT.subset (by simpa [show ra=0 by omega] using hq0c))
      have g2:∀ (endv:V),(∀ (i:ℕ),ra≤ i→(hir:i≤ ra')→endv≠q (mk i))→
       endv≠t→IC G T endv→
       (∀ (i:ℕ),ra≤ i→(hir:i≤ ra')→¬G.Adj endv (q (mk i)))→False:=by
       intro endv hendne hendt hendc hendno
       let qj:Fin (ra'-ra+1)→V:=fun i=>q ⟨ra'-i.val,by omega⟩
       have i4:IP G (ra'-ra) qj:=by
        have h:=b6 (b7 hq (a:=ra) (b:=ra') (by omega) (by omega))
        have heq:(fun i:Fin (ra'-ra+1)=>q ⟨ra+(ra'-ra-i.val),by omega⟩)=qj:=funext fun i=>by dsimp only [qj];congr 1;exact fe (by dsimp only;omega)
        rwa [heq] at h
       have h1':=b9 i4 t (fun i he=>hqdisj _ (he ▸ htT))
        (by dsimp only [qj];convert htra.symm using 2;exact fe (by dsimp only;omega))
        (fun i hi ha=>htnm (ra'-i.val) (by omega) (by omega) ha.symm)
       have h2':=b9 h1' endv
        (fun i=>by split_ifs;exact hendt;exact hendne _ (by omega) (by omega))
        (by simp only [↓reduceDIte];exact (hendc t htT).symm)
        (fun i hi=>by
         split_ifs with h0
         ·exfalso;exact absurd h0 (by omega)
         ·exact fun ha=>hendno (ra'-i.val) (by omega) (by omega) ha.symm)
       have i6:ra'-ra+2≤ L:=by omega
       have qh:=ih (ra'-ra+1+1+1+U.card)
        (by have:=card_lt_card hUT;omega)
        (ra'-ra+1+1) _ U rfl h2' hUne hUcc
        (fun i hm=>by
         dsimp only at hm;split_ifs at hm
         ·exact c8 hendc (hUT.subset hm)
         ·exact notMem_erase t T hm
         ·exact hqdisj _ (hUT.subset hm))
        (by simp [qj,hra'c])
        (by simp [c9 hUT.subset hendc])
       have ht0:tc G U (fun i:Fin (ra'-ra+1+1+1)=>
        if h:i.val=ra'-ra+1+1 then endv
        else if h':i.val=ra'-ra+1 then t
        else qj ⟨i.val,by omega⟩)=0:=
        w4 (by omega) fun i hi0 hiL hc=>by
         split_ifs at hc with h1'' h2''
         ·omega
         ·obtain ⟨u,hu⟩:=hUne;exact hst t htT u (u8 hu) (hc u hu)
         ·exact hminr' (ra'-i.val) (by omega) (by omega) hc
       rcases qh with ⟨eM,_⟩|⟨_,oc⟩|⟨_,_,_,_,v,hv,_,_,_,hva⟩|⟨hM3,N,rn,hN3,hNo,hrn,_,hrnN,hrnU⟩
       ·rw [even_iff] at eM;rw [odd_iff] at hodd_rr;omega
       ·rw [ht0] at oc;exact x9 oc
       ·have hvt:G.Adj v t:=by
         have:=(hva ⟨ra'-ra+1,by omega⟩).mpr (u9 (Ol rfl))
         simpa using this
        exact hst v (u8 hv) t htT hvt
       ·
        have m8:rn ⟨N,by omega⟩=t:=by
         rw [hrnN];dsimp only
         rw [dif_neg (by omega),dif_pos (by omega)]
        have p6:Gᶜ.Adj (rn ⟨1,by omega⟩) (rn ⟨N,by omega⟩):=
         ⟨fun he=>notMem_erase t T (by have h1:rn ⟨1,by omega⟩∈U:=hrnU ⟨1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega);rw [m8] at he;rwa [he] at h1),
          by rw [m8];exact hst _ (u8 (hrnU ⟨1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega))) t htT⟩
        have:=(hrn.2 ⟨1,by omega⟩ ⟨N,by omega⟩).mp p6
        dsimp only at this;omega
      have m9:ra'=L-1:=by
       by_contra hne
       have n7:ra' < L-1:=by omega
       exact False.elim (g2 (q (mk L))
        (fun i _ hi he=>by have:=z9 (hq.1 he);dsimp only at this;omega)
        (fun he=>hqdisj _ (he ▸ htT)) hqLc
        (fun i _ hi ha=>by rw [hq.2] at ha;dsimp only at ha;omega))
      have l9:sa=L:=by omega
      have r6:ra=1:=by
       by_contra hne
       exact False.elim (g2 (q (mk 0))
        (fun i hi _ he=>by have:=z9 (hq.1 he);dsimp only at this;omega)
        (fun he=>hqdisj _ (he ▸ htT)) hq0c
        (fun i hi _ ha=>by rw [hq.2] at ha;dsimp only at ha;omega))
      intro i;constructor
      ·intro hi
       by_contra hno'
       exact htnm i.val (by omega) (by omega) hi
      ·rintro (h0'|h1'|hL')
       ·rw [show i=⟨0,by omega⟩ from fe h0'];exact (hq0c t htT).symm
       ·rw [show i=⟨1,by omega⟩ from fe h1'];simpa [r6] using htra
       ·rw [show i=⟨L,by omega⟩ from fe hL'];exact (hqLc t htT).symm
     have g6:Odd (r'.val)∨Odd ((s-r)-s'.val):=by
      by_contra hne;push Not at hne
      obtain ⟨he1,qa⟩:=hne
      rw [x8,even_iff] at he1 qa
      rw [even_iff] at l6;rw [odd_iff] at l5
      have:=s'.isLt;have:=r'.isLt;omega
     rcases g6 with hleft_odd|hright_odd
     ·exact Ol (e3 p hp hdj h0c hLc o9 r s (r+r'.val) (r+s'.val)
       (by
        by_contra h0;push Not at h0
        have qp:r'.val=0:=by omega
        rw [qp] at hleft_odd;exact x9 hleft_odd)
       (by omega) (by omega) hsL htr hts htnomid
       (by convert hr'c using 2) (fun i hi1 hi2=>by have:=s7 ⟨i-r,by omega⟩ (by dsimp only;omega);convert this using 2;exact ca p (fe (by dsimp only;omega)))
       (by rw [show r+r'.val-r=r'.val by omega];exact hleft_odd))
     ·let pr:Fin (L+1)→V:=fun i=>p ⟨L-i.val,by omega⟩
      have o4:=e3 pr (b6 hp) (fun i=>hdj _)
       (by simpa [pr] using hLc) (by simpa [pr] using h0c)
       (fun i hi0 hiL=>o9 ⟨L-i.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega))
       (L-s) (L-r) (L-(r+s'.val)) (L-(r+r'.val))
       (by
        by_contra h0;push Not at h0
        have:s-r-s'.val=0:=by omega
        rw [this] at hright_odd;exact x9 hright_odd)
       (by omega) (by omega) (by omega)
       (by dsimp only [pr];convert hts using 2;exact fe (by dsimp only;omega)) (by dsimp only [pr];convert htr using 2;exact fe (by dsimp only;omega))
       (fun i hi1 hi2=>by simpa [pr] using htnomid (L-i) (by omega) (by omega))
       (by dsimp only [pr,jl];convert hs'c using 2;exact fe (by dsimp only;omega))
       (fun i hi1 hi2=>by
        have:=p8 ⟨L-i-r,by omega⟩ (by dsimp only;omega)
        dsimp only [pr,jl] at this ⊢;convert this using 2;exact ca p (fe (by dsimp only;omega)))
       (by rw [show L-(r+s'.val)-(L-s)=s-r-s'.val by omega];exact hright_odd)
      refine u9 fun i=>?_
      have:=o4 ⟨L-i.val,by omega⟩;dsimp only [pr] at this
      rw [show (⟨L-(L-i.val),by omega⟩:Fin (L+1))=i from fe (by dsimp only;omega)] at this
      rw [this];omega
    have e5:¬IC G T (p ⟨1,by omega⟩):=o9 ⟨1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)
    have r3:¬IC G T (p ⟨L-1,by omega⟩):=o9 ⟨L-1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)
    unfold IC at e5 r3;push Not at e5 r3
    obtain ⟨u,huT,t6⟩:=r3
    obtain ⟨v,hvT,e7⟩:=e5
    have p7:∀ i:Fin (L+1),G.Adj u (p i)↔i.val=0∨i.val=1∨i.val=L:=
     (g3 u huT).resolve_right fun h=>t6 ((h ⟨L-1,by omega⟩).mpr (u9 (Ol rfl))).symm
    have t1:∀ i:Fin (L+1),G.Adj v (p i)↔i.val=0∨i.val=L-1∨i.val=L:=
     (g3 v hvT).resolve_left fun h=>e7 ((h ⟨1,by omega⟩).mpr (u9 (Ol rfl))).symm
    have huv:u≠v:=fun he=>e7 (he ▸ ((p7 ⟨1,by omega⟩).mpr (u9 (Ol rfl))).symm)
    exact l8 ⟨hL3,hLo,u,huT,v,hvT,huv,hst u huT v hvT,p7,t1⟩
   ·
    push Not at hst
    obtain ⟨sa,hsa,sb,hsb,qz⟩:=hst
    obtain ⟨M,Q,hM1,hQT,hQ,hnc0,hncM,t5⟩:=q0 Gᶜ T jf hTcc
    have hM2:2≤ M:=by
     obtain ⟨M',q',hq'T,hq',hq'0,i5⟩:=c5 (G:=Gᶜ) hsa hsb (hTcc sa hsa sb hsb)
     have qw:2≤ M':=by
      by_contra hlt
      have h01:M'=0∨M'=1:=by omega
      rcases h01 with h0|h1
      ·subst h0;exact G.ne_of_adj qz (hq'0.symm.trans i5)
      ·subst h1
       have:=(hq'.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Ol rfl)
       rw [hq'0,i5] at this;exact this.2 qz
     have:=t5 M' q' hq'T hq';omega
    let u:=Q (mk 0);let v:=Q (mk M)
    have huT:u∈T:=hQT _;have hvT:v∈T:=hQT _
    have huv:u≠v:=fun he=>by have:=z9 (hQ.1 he);dsimp only at this;omega
    have p5:(T.erase u).Nonempty:=card_pos.mp (by rw [card_erase_of_mem huT];omega)
    have r9:(T.erase v).Nonempty:=card_pos.mp (by rw [card_erase_of_mem hvT];omega)
    have n9:Odd (tc G (T.erase u) p):=m5 (T.erase u) (erase_ssubset huT) p5 hnc0
    have n1:Odd (tc G (T.erase v) p):=m5 (T.erase v) (erase_ssubset hvT) r9 hncM
    have m3:∀ i:Fin (L+1), 0 < i.val→i.val < L→
     ¬(IC G (T.erase u) (p i)∧IC G (T.erase v) (p i)):=fun i hi0 hiL ⟨h1,h2⟩=>
     o9 i hi0 hiL fun w hw=>by
      by_cases hwu:w=u
      ·exact hwu ▸ h2 u (u5 ⟨huv,huT⟩)
      ·exact h1 w (u5 ⟨hwu,hw⟩)
    have n8:∀ i:Fin (L+1), 0 < i.val→i.val < L→IC G (T.erase u) (p i)→¬G.Adj (p i) u:=
     fun i hi0 hiL hc ha=>o9 i hi0 hiL fun w hw=>by
      by_cases hwu:w=u;exact hwu ▸ ha;exact hc w (u5 ⟨hwu,hw⟩)
    have n3:∀ i:Fin (L+1), 0 < i.val→i.val < L→IC G (T.erase v) (p i)→¬G.Adj (p i) v:=
     fun i hi0 hiL hc ha=>o9 i hi0 hiL fun w hw=>by
      by_cases hwv:w=v;exact hwv ▸ ha;exact hc w (u5 ⟨hwv,hw⟩)
    have hMo:Odd M:=by
     by_contra hne;have hMe:Even M:=x8.mp hne
     obtain ⟨ie,hie1,qf⟩:=v7 n9
     obtain ⟨je,hje1,qc⟩:=v7 n1
     have r7:ie.val≠je.val:=fun he=>by
      by_cases h0:ie.val=0
      ·exact m3 ⟨ie.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) ⟨qf,by simpa [he] using qc⟩
      ·exact m3 ⟨ie.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) ⟨hie1,by simpa [he] using hje1⟩
     have g7:∀ (q:Fin (M+1)→V),IP Gᶜ M q→(∀ i,q i∈T)→
      ∀ (ia ja:Fin L),ia.val < ja.val→
      IC G (T.erase (q (mk 0))) (p (mk ia.val))→
      IC G (T.erase (q (mk 0))) (p (mk (ia.val+1)))→
      IC G (T.erase (q (mk M))) (p (mk ja.val))→
      IC G (T.erase (q (mk M))) (p (mk (ja.val+1)))→False:=by
      intro q hq hqT ia ja hlt hia1 hia2 hja1 hja2
      have qd:ia.val+1 < ja.val:=by
       by_contra hge
       have heq:ia.val+1=ja.val:=by omega
       exact o9 ⟨ia.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) fun w hw=>by
        by_cases hwu:w=q (mk 0)
        ·exact hwu ▸ (show IC G (T.erase (q ⟨M,by omega⟩)) (p ⟨ia.val+1,by omega⟩) by
          convert hja1 using 2;exact fe heq) (q ⟨0,by omega⟩) (u5 ⟨fun he=>by have:=z9 (hq.1 he);dsimp only at this;omega,hqT _⟩)
        ·exact hia2 w (u5 ⟨hwu,hw⟩)
      have n4:∀ x,x∉T→∀ i,x≠q i:=fun x hx i he=>hx (he ▸ hqT i)
      have t7:∀ (i0 j0:ℕ) (hi0:i0 < L+1) (hj0:j0 < L+1),
       0 < i0→i0 < L→0 < j0→j0 < L→i0+2≤ j0→
       IC G (T.erase (q (mk 0))) (p ⟨i0,hi0⟩)→
       IC G (T.erase (q (mk M))) (p ⟨j0,hj0⟩)→False:=by
       intro i0 j0 hi0 hj0 h1 h2 h3 h4 h5 hc1 hc2
       exact j6 hb hM2 hMe q hq (p ⟨i0,hi0⟩) (p ⟨j0,hj0⟩)
        (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
        (fun h=>by have:=(hp.2 _ _).mp h;dsimp only at this;omega)
        (n4 _ (hdj _)) (n4 _ (hdj _))
        (fun ha=>o9 ⟨i0,hi0⟩ h1 h2 fun w hw=>by
         by_cases hwu:w=q ⟨0,by omega⟩;exact hwu ▸ ha;exact hc1 w (u5 ⟨hwu,hw⟩))
        (fun ha=>o9 ⟨j0,hj0⟩ h3 h4 fun w hw=>by
         by_cases hwv:w=q ⟨M,by omega⟩;exact hwv ▸ ha;exact hc2 w (u5 ⟨hwv,hw⟩))
        (fun i hi=>hc1 _ (u5 ⟨fun he=>by have:=z9 (hq.1 he);dsimp only at this;omega,hqT i⟩))
        (fun i hi=>hc2 _ (u5 ⟨fun he=>by have:=z9 (hq.1 he);dsimp only at this;omega,hqT i⟩))
      have p9:ja.val=ia.val+2:=by
       by_contra hne
       exact t7 (ia.val+1) ja.val (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hia2 hja1
      have i8:ia.val=0:=by
       by_contra hne
       exact t7 ia.val ja.val (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hia1 hja1
      have i9:ja.val+1=L:=by
       by_contra hne
       exact t7 (ia.val+1) (ja.val+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hia2 hja2
      have t9:L=3:=by omega
      refine j8 hb hM2 hMe q hq (p (mk 0)) (p (mk 1)) (p (mk 2)) (p (mk 3))
       (c4 _ _ _ _
        (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
        (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
        (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
        ((hp.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Ol rfl))
        ((hp.2 ⟨1,by omega⟩ ⟨2,by omega⟩).mpr (Ol rfl))
        ((hp.2 ⟨2,by omega⟩ ⟨3,by omega⟩).mpr (Ol rfl))
        (by rw [hp.2 ⟨0,by omega⟩ ⟨2,by omega⟩];dsimp only;omega)
        (by rw [hp.2 ⟨0,by omega⟩ ⟨3,by omega⟩];dsimp only;omega)
        (by rw [hp.2 ⟨1,by omega⟩ ⟨3,by omega⟩];dsimp only;omega))
       (fun i j=>by fin_cases j<;>exact (n4 _ (hdj _) i).symm)
       (fun i=>h0c _ (hqT i))
       (fun i=>(show p ⟨3,by omega⟩=p ⟨L,by omega⟩ by congr 1;exact fe t9.symm) ▸ hLc _ (hqT i))
       (fun ha=>o9 ⟨1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) fun w hw=>by
        by_cases hwu:w=q ⟨0,by omega⟩;exact hwu ▸ ha
        exact (show IC G (T.erase (q ⟨0,by omega⟩)) (p ⟨1,by omega⟩) by
         convert hia2 using 2;exact fe (by dsimp only;omega)) w (u5 ⟨hwu,hw⟩))
       (fun i hi=>(show IC G (T.erase (q ⟨0,by omega⟩)) (p ⟨1,by omega⟩) by
        convert hia2 using 2;exact fe (by dsimp only;omega)) _
        (u5 ⟨fun he=>by have:=z9 (hq.1 he);dsimp only at this;omega,hqT i⟩))
       (fun ha=>o9 ⟨2,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) fun w hw=>by
        by_cases hwv:w=q ⟨M,by omega⟩;exact hwv ▸ ha
        exact (show IC G (T.erase (q ⟨M,by omega⟩)) (p ⟨2,by omega⟩) by
         convert hja1 using 2;exact fe (by dsimp only;omega)) w (u5 ⟨hwv,hw⟩))
       (fun i hi=>(show IC G (T.erase (q ⟨M,by omega⟩)) (p ⟨2,by omega⟩) by
        convert hja1 using 2;exact fe (by dsimp only;omega)) _
        (u5 ⟨fun he=>by have:=z9 (hq.1 he);dsimp only at this;omega,hqT i⟩))
     rcases lt_or_gt_of_ne r7 with hlt|hgt
     ·exact g7 Q hQ hQT ie je hlt hie1 qf hje1 qc
     ·exact g7 (fun i=>Q (mk (M-i.val))) (b6 hQ) (fun i=>hQT _) je ie hgt
       (by simpa [v] using hje1) (by simpa [v] using qc)
       (by simpa [u] using hie1) (by simpa [u] using qf)
    have hM3:3≤ M:=by rw [odd_iff] at hMo;omega
    let W:=(T.erase u).erase v
    have qk:y7 G W:=by
     have qv:Q (mk 1)∈W:=
      u5 ⟨fun he=>by have:=z9 (hQ.1 he);dsimp only at this;omega,
       u5 ⟨fun he=>by have:=z9 (hQ.1 he);dsimp only at this;omega,hQT _⟩⟩
     have r8:∀ w (hw:w∈W),(Gᶜ.induce (W:Set V)).Reachable ⟨w,hw⟩ ⟨Q (mk 1),qv⟩:=by
      intro w hw;by_contra hnr
      have o7:w∈T.erase v:=u5 ⟨(u6 hw).1,u8 (u8 hw)⟩
      have e4:Q (mk 1)∈T.erase v:=u5 ⟨(u6 qv).1,u8 (u8 qv)⟩
      obtain ⟨K,r,hrTv,hr,hr0,hrK,hnoA,qy⟩:=q3
       (G:=Gᶜ) (D:=((T.erase v:Finset V):Set V))
       (A:={z|∃ hz:z∈W,(Gᶜ.induce (W:Set V)).Reachable ⟨w,hw⟩ ⟨z,hz⟩})
       (B:={z|∃ i:Fin (M+1),i.val < M∧Q i=z})
       (fun z ⟨hz,_⟩=>u5 ⟨(u6 hz).1,u8 (u8 hz)⟩)
       (fun z ⟨i,hi,he⟩=>he ▸ u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT i⟩)
       ⟨w,⟨hw,rr _⟩,Q ⟨1,by omega⟩,⟨⟨1,by omega⟩,by dsimp only;omega,rfl⟩,hncM w o7 _ e4⟩
      have qi:1≤ K:=by
       by_contra h0;push Not at h0
       obtain ⟨i,hi,hei⟩:=hrK
       have heq:r ⟨0,by omega⟩=Q i:=(ca r (fe (by dsimp only;omega))).trans hei.symm
       have o6:=hr0.choose
       have s9:0 < i.val:=by
        by_contra hz;exact Finset.ne_of_mem_erase (u8 o6)
         (by rw [heq];exact ca Q (fe (by dsimp only;omega)))
       have n5:(Gᶜ.induce (W:Set V)).Reachable
        ⟨Q i,by rw [←heq];exact o6⟩ ⟨Q ⟨1,by omega⟩,qv⟩:=by
        have:=c6 (G:=Gᶜ) (D:=(W:Set V))
         (q:=fun t:Fin (i.val-1+1)=>Q ⟨i.val-t.val,by omega⟩)
         (fun t=>u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,
          u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩)
         ⟨fun a b h=>fe (by have:=z9 (hQ.1 h);dsimp only at this;omega),fun a b=>by rw [hQ.2];dsimp only;omega⟩
        have m4:∀ t:Fin (i.val-1+1),Q ⟨i.val-t.val,by omega⟩∈(W:Set V):=fun t=>
         u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,
          u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩
        have h0':(⟨Q ⟨i.val-0,by omega⟩,m4 ⟨0,by omega⟩⟩:↥(W:Set V))=⟨Q i,by rw [←heq];exact o6⟩:=Subtype.ext (ca Q (fe (by dsimp only;omega)))
        have h1':(⟨Q ⟨i.val-(i.val-1),by omega⟩,m4 ⟨i.val-1,by omega⟩⟩:↥(W:Set V))=⟨Q ⟨1,by omega⟩,qv⟩:=Subtype.ext (ca Q (fe (by dsimp only;omega)))
        rw [←h0',←h1'];exact this
       have qm:(⟨r ⟨0,by omega⟩,o6⟩:↥(W:Set V))=⟨Q i,by rw [←heq];exact o6⟩:=Subtype.ext heq
       exact hnr (hr0.choose_spec.trans (qm ▸ n5))
      have i3:r ⟨K-1,by omega⟩∈W:=
       u5 ⟨(u6 (hrTv _)).1,
        u5 ⟨fun he=>qy ⟨K-1,by omega⟩ (by dsimp only;omega) ⟨⟨0,by omega⟩,by dsimp only;omega,he.symm⟩,
         u8 (hrTv _)⟩⟩
      have h9:(Gᶜ.induce (W:Set V)).Reachable ⟨w,hw⟩ ⟨r ⟨K-1,by omega⟩,i3⟩:=by
       have o3:∀ t:ℕ,(ht:t≤ K-1)→ r ⟨t,by omega⟩∈W:=fun t ht=>
        u5 ⟨(u6 (hrTv _)).1,
         u5 ⟨fun he=>qy ⟨t,by omega⟩ (by dsimp only;omega) ⟨⟨0,by omega⟩,by dsimp only;omega,he.symm⟩,
          u8 (hrTv _)⟩⟩
       exact hr0.choose_spec.trans (c6 (G:=Gᶜ) (D:=(W:Set V))
        (q:=fun t:Fin (K-1+1)=>r ⟨t.val,by omega⟩) (fun t=>o3 t.val (by omega))
        (by simpa only [sub_zero,Nat.zero_add] using b7 hr (zero_le _) (by omega)))
      have g8:Gᶜ.Adj (r ⟨K-1,by omega⟩) u:=by
       obtain ⟨i,hi,hei⟩:=hrK
       have hadj:Gᶜ.Adj (r ⟨K-1,by omega⟩) (Q i):=
        hei ▸ (hr.2 ⟨K-1,by omega⟩ ⟨K,by omega⟩).mpr (Or.inl (by dsimp only;omega))
       by_cases hi0:i.val=0
       ·rwa [show Q i=u by dsimp only [u];congr 1;exact fe hi0] at hadj
       ·exfalso
        have n5:(Gᶜ.induce (W:Set V)).Reachable
         ⟨Q i,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,
          u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩
         ⟨Q (mk 1),qv⟩:=by
         have:=c6 (G:=Gᶜ) (D:=(W:Set V))
          (q:=fun t:Fin (i.val-1+1)=>Q ⟨i.val-t.val,by omega⟩)
          (fun t=>u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,
           u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩)
          ⟨fun a b h=>fe (by have:=z9 (hQ.1 h);dsimp only at this;omega),fun a b=>by rw [hQ.2];dsimp only;omega⟩
         have h0':(⟨Q ⟨i.val-0,by omega⟩,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩:↥(W:Set V))=⟨Q i,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩:=Subtype.ext (ca Q (fe (by dsimp only;omega)))
         have h1':(⟨Q ⟨i.val-(i.val-1),by omega⟩,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩:↥(W:Set V))=⟨Q ⟨1,by omega⟩,qv⟩:=Subtype.ext (ca Q (fe (by dsimp only;omega)))
         exact h0' ▸ h1' ▸ this
        exact hnr (h9.trans ((SimpleGraph.Adj.reachable (G:=Gᶜ.induce (W:Set V)) (u:=⟨r ⟨K-1,by omega⟩,i3⟩) (v:=⟨Q i,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩) hadj).trans n5))
      have g5:∀ i:Fin (M+1), 0 < i.val→i.val < M→¬Gᶜ.Adj (r ⟨K-1,by omega⟩) (Q i):=by
       intro i hi0 hiM ha
       have n5:(Gᶜ.induce (W:Set V)).Reachable
        ⟨Q i,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,
         u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩
        ⟨Q (mk 1),qv⟩:=by
        have:=c6 (G:=Gᶜ) (D:=(W:Set V))
         (q:=fun t:Fin (i.val-1+1)=>Q ⟨i.val-t.val,by omega⟩)
         (fun t=>u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,
          u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩)
         ⟨fun a b h=>fe (by have:=z9 (hQ.1 h);dsimp only at this;omega),fun a b=>by rw [hQ.2];dsimp only;omega⟩
        have h0':(⟨Q ⟨i.val-0,by omega⟩,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩:↥(W:Set V))=⟨Q i,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩:=Subtype.ext (ca Q (fe (by dsimp only;omega)))
        have h1':(⟨Q ⟨i.val-(i.val-1),by omega⟩,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩:↥(W:Set V))=⟨Q ⟨1,by omega⟩,qv⟩:=Subtype.ext (ca Q (fe (by dsimp only;omega)))
        exact h0' ▸ h1' ▸ this
       exact hnr (h9.trans ((SimpleGraph.Adj.reachable (G:=Gᶜ.induce (W:Set V)) (u:=⟨r ⟨K-1,by omega⟩,i3⟩) (v:=⟨Q i,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,u5 ⟨fun h=>by have:=z9 (hQ.1 h);dsimp only at this;omega,hQT _⟩⟩⟩) ha).trans n5))
      have l0:∀ i:Fin (M+1),r ⟨K-1,by omega⟩≠Q i:=fun i he=>by
       by_cases hi0:i.val=0
       ·exact Finset.ne_of_mem_erase (u8 i3) (he.trans (by dsimp only [u];congr 1;exact fe hi0))
       ·by_cases hiM:i.val=M
        ·exact Finset.ne_of_mem_erase i3 (he.trans (by dsimp only [v];congr 1;exact fe hiM))
        ·exact qy ⟨K-1,by omega⟩ (by dsimp only;omega) ⟨i,by omega,he.symm⟩
      by_cases s8:Gᶜ.Adj (r ⟨K-1,by omega⟩) v
      ·exact v1 hb hM3 hMo Q hQ (r ⟨K-1,by omega⟩) l0 g8.2 s8.2
        (fun i hi0 hiM=>by by_contra hna;exact g5 i hi0 hiM ⟨l0 i,hna⟩)
      ·have qg:=b8 hQ (r ⟨K-1,by omega⟩) l0 g8
        (fun i hi=>by
         by_cases hiM:i.val=M
         ·rw [show i=⟨M,by omega⟩ from fe hiM];exact s8
         ·exact g5 i hi (by omega))
       have:=t5 (M+1) _ (fun i=>by split_ifs;exact u8 (hrTv _);exact hQT _) qg
       omega
     intro a ha b hb;exact (r8 a ha).trans (r8 b hb).symm
    have qs:W.Nonempty:=⟨Q (mk 1),
     u5 ⟨fun he=>by have:=z9 (hQ.1 he);dsimp only at this;omega,
      u5 ⟨fun he=>by have:=z9 (hQ.1 he);dsimp only at this;omega,hQT _⟩⟩⟩
    have r5:Odd (tc G W p):=
     m5 W (Finset.ssubset_iff_subset_ne.mpr ⟨fun w hw=>u8 (u8 hw),(by intro he;have:v∈W:=he ▸ hvT;exact notMem_erase v _ this)⟩) qs qk
    classical
    let sU:=Finset.univ.filter fun i:Fin L=>
     IC G (T.erase u) (p (mk i.val))∧IC G (T.erase u) (p (mk (i.val+1)))
    let sV:=Finset.univ.filter fun i:Fin L=>
     IC G (T.erase v) (p (mk i.val))∧IC G (T.erase v) (p (mk (i.val+1)))
    let sW:=Finset.univ.filter fun i:Fin L=>
     IC G W (p (mk i.val))∧IC G W (p (mk (i.val+1)))
    have r4:sU∪sV⊆sW:=fun i hi=>by
     simp only [Finset.mem_union,sU,sV,sW,mem_filter,mem_univ,true_and] at hi ⊢
     rcases hi with ⟨h1,h2⟩|⟨h1,h2⟩
     ·exact ⟨fun w hw=>h1 w (u8 hw),fun w hw=>h2 w (u8 hw)⟩
     ·exact ⟨fun w hw=>h1 w (u5 ⟨(u6 hw).1,u8 (u8 hw)⟩),
       fun w hw=>h2 w (u5 ⟨(u6 hw).1,u8 (u8 hw)⟩)⟩
    have p4:Disjoint sU sV:=by
     rw [disjoint_left];intro i hiU hiV
     simp only [sU,sV,mem_filter,mem_univ,true_and] at hiU hiV
     by_cases hi0:i.val=0
     ·exact m3 ⟨i.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) ⟨hiU.2,hiV.2⟩
     ·exact m3 ⟨i.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) ⟨hiU.1,hiV.1⟩
    have m2:(sW \ (sU∪sV)).Nonempty:=card_pos.mp (by
     have s5:=Finset.card_sdiff_add_card_eq_card r4
     rw [card_union_of_disjoint p4] at s5
     have h1:Odd sU.card:=n9
     have h2:Odd sV.card:=n1
     have h3:Odd sW.card:=r5
     rw [odd_iff] at h1 h2 h3;omega)
    obtain ⟨idx,qq⟩:=m2
    rw [mem_sdiff,Finset.mem_union] at qq
    have s6:=(u3 qq.1).2
    have hw1:IC G W (p (mk idx.val)):=s6.1
    have qo:IC G W (p (mk (idx.val+1))):=s6.2
    have r2:=qq.2
    have a6:¬(IC G (T.erase u) (p ⟨idx.val,by omega⟩)∧IC G (T.erase u) (p ⟨idx.val+1,by omega⟩)):=fun h=>r2 (Ol (u4 ⟨mem_univ _,h⟩))
    have o0:¬(IC G (T.erase v) (p ⟨idx.val,by omega⟩)∧IC G (T.erase v) (p ⟨idx.val+1,by omega⟩)):=fun h=>r2 (u9 (u4 ⟨mem_univ _,h⟩))
    have l1:∀ x,x∈({p (mk idx.val),p (mk (idx.val+1))}:Finset V)→
     IC G W x→G.Adj x u∨G.Adj x v:=by
     intro x hx hxc;by_contra hno';push Not at hno'
     have jn:∀ i,x≠Q i:=fun i he=>by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl<;>exact hdj _ (he ▸ hQT i)
     exact v1 hb hM3 hMo Q hQ x jn hno'.1 hno'.2
      (fun i hi0 hiM=>hxc _ (u5 ⟨fun he=>by have:=z9 (hQ.1 he);dsimp only at this;omega,
       u5 ⟨fun he=>by have:=z9 (hQ.1 he);dsimp only at this;omega,hQT i⟩⟩))
    have l4:0 < idx.val:=by
     by_contra h0;push Not at h0
     have jp:G.Adj (p ⟨idx.val,by omega⟩) u:=(fe (by dsimp only;omega):(⟨idx.val,by omega⟩:Fin (L+1))=⟨0,x5 L⟩).symm ▸ h0c u huT
     have jd:G.Adj (p ⟨idx.val,by omega⟩) v:=(fe (by dsimp only;omega):(⟨idx.val,by omega⟩:Fin (L+1))=⟨0,x5 L⟩).symm ▸ h0c v hvT
     have jb:¬G.Adj (p ⟨idx.val+1,by omega⟩) u:=fun ha=>
      o9 ⟨idx.val+1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) fun w hw=>by
       by_cases hwu:w=u;exact hwu ▸ ha
       by_cases hwv:w=v
       ·exfalso;exact o0 ⟨fun z hz=>by by_cases hz':z=u;exact hz' ▸ jp;exact hw1 z (u5 ⟨(u6 hz).1,u5 ⟨hz',(u6 hz).2⟩⟩),
         fun z hz=>by by_cases hz':z=u;exact hz' ▸ ha;exact qo z (u5 ⟨(u6 hz).1,u5 ⟨hz',(u6 hz).2⟩⟩)⟩
       ·exact qo w (u5 ⟨hwv,u5 ⟨hwu,hw⟩⟩)
     have jc:¬G.Adj (p ⟨idx.val+1,by omega⟩) v:=fun ha=>
      a6 ⟨fun w hw=>by by_cases h:w=v;exact h ▸ jd;exact hw1 w (u5 ⟨h,hw⟩),
       fun w hw=>by by_cases h:w=v;exact h ▸ ha;exact qo w (u5 ⟨h,hw⟩)⟩
     exact (l1 _ (by simp) qo).elim jb jc
    have n2:idx.val+1 < L:=by
     by_contra hge;push Not at hge
     have qt:G.Adj (p ⟨idx.val+1,by omega⟩) u:=(fe (by dsimp only;omega):(⟨idx.val+1,by omega⟩:Fin (L+1))=⟨L,x6 L⟩).symm ▸ hLc u huT
     have jj:G.Adj (p ⟨idx.val+1,by omega⟩) v:=(fe (by dsimp only;omega):(⟨idx.val+1,by omega⟩:Fin (L+1))=⟨L,x6 L⟩).symm ▸ hLc v hvT
     have hnv:¬G.Adj (p ⟨idx.val,by omega⟩) v:=fun ha=>
      a6 ⟨fun w hw=>by by_cases h:w=v;exact h ▸ ha;exact hw1 w (u5 ⟨h,hw⟩),
       fun w hw=>by by_cases h:w=v;exact h ▸ jj;exact qo w (u5 ⟨h,hw⟩)⟩
     have hnu:¬G.Adj (p ⟨idx.val,by omega⟩) u:=fun ha=>
      o0 ⟨fun w hw=>by by_cases h:w=u;exact h ▸ ha;exact hw1 w (u5 ⟨(u6 hw).1,u5 ⟨h,(u6 hw).2⟩⟩),
       fun w hw=>by by_cases h:w=u;exact h ▸ qt;exact qo w (u5 ⟨(u6 hw).1,u5 ⟨h,(u6 hw).2⟩⟩)⟩
     exact (l1 _ (by simp) hw1).elim hnu hnv
    have g1:∀ {x:V},IC G W x→G.Adj x u→IC G (T.erase v) x:=fun hc hu w hw=>by
     by_cases hwu:w=u;exact hwu ▸ hu;exact hc w (u5 ⟨(u6 hw).1,u5 ⟨hwu,(u6 hw).2⟩⟩)
    have g0:∀ {x:V},IC G W x→G.Adj x v→IC G (T.erase u) x:=fun hc hv w hw=>by
     by_cases hwv:w=v;exact hwv ▸ hv;exact hc w (u5 ⟨hwv,hw⟩)
    have f8:¬(G.Adj (p ⟨idx.val,by omega⟩) u∧G.Adj (p ⟨idx.val,by omega⟩) v):=fun ⟨h1,h2⟩=>
     o9 ⟨idx.val,by omega⟩ l4 (by dsimp only;omega) fun w hw=>by
      by_cases hwu:w=u;exact hwu ▸ h1
      by_cases hwv:w=v;exact hwv ▸ h2
      exact hw1 w (u5 ⟨hwv,u5 ⟨hwu,hw⟩⟩)
    have f9:¬(G.Adj (p ⟨idx.val+1,by omega⟩) u∧G.Adj (p ⟨idx.val+1,by omega⟩) v):=fun ⟨h1,h2⟩=>
     o9 ⟨idx.val+1,by omega⟩ (by dsimp only;omega) n2 fun w hw=>by
      by_cases hwu:w=u;exact hwu ▸ h1
      by_cases hwv:w=v;exact hwv ▸ h2
      exact qo w (u5 ⟨hwv,u5 ⟨hwu,hw⟩⟩)
    have g4:∀ (q:Fin (M+1)→V),IP Gᶜ M q→(∀ i,q i∈T)→
     q (mk 0)∈({u,v}:Set V)→q (mk M)∈({u,v}:Set V)→
     G.Adj (p (mk idx.val)) (q (mk 0))→¬G.Adj (p (mk idx.val)) (q (mk M))→
     G.Adj (p (mk (idx.val+1))) (q (mk M))→¬G.Adj (p (mk (idx.val+1))) (q (mk 0))→False:=by
     intro q hq hqT hq0m hqMm h10 h1M h2M h20
     have qb:q ⟨0,by omega⟩≠q ⟨M,by omega⟩:=fun h=>by have:=z9 (hq.1 h);dsimp only at this;omega
     have l7:∀ i:Fin (M+1), 0 < i.val→i.val < M→q i≠u∧q i≠v:=by
      intro i h1 h2
      rcases hq0m with h0|h0<;>rcases hqMm with hM|hM
      ·exact absurd (h0.trans hM.symm) qb
      ·exact ⟨fun he=>by have:=z9 (hq.1 (he.trans h0.symm));dsimp only at this;omega,
        fun he=>by have:=z9 (hq.1 (he.trans hM.symm));dsimp only at this;omega⟩
      ·exact ⟨fun he=>by have:=z9 (hq.1 (he.trans hM.symm));dsimp only at this;omega,
        fun he=>by have:=z9 (hq.1 (he.trans h0.symm));dsimp only at this;omega⟩
      ·exact absurd (h0.trans hM.symm) qb
     have hi1:idx.val=1:=by
      by_contra hne
      exact j9 hb hM3 hMo q hq (p (mk idx.val)) (p (mk 0)) (p (mk (idx.val+1)))
       (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
       (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
       (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
       (fun i he=>hdj _ (he ▸ hqT i)) (fun i he=>hdj _ (he ▸ hqT i)) (fun i he=>hdj _ (he ▸ hqT i))
       (fun h=>by have:=(hp.2 _ _).mp h;dsimp only at this;omega) (fun h=>by have:=(hp.2 _ _).mp h;dsimp only at this;omega)
       ((hp.2 ⟨idx.val,by omega⟩ ⟨idx.val+1,by omega⟩).mpr (Ol rfl))
       (fun i=>h0c _ (hqT i)) h1M
       (fun i hi=>by
        by_cases h0:i.val=0
        ·rw [show i=⟨0,by omega⟩ from fe h0];exact h10
        ·exact hw1 _ (u5 ⟨(l7 i (by omega) (by omega)).2,u5 ⟨(l7 i (by omega) (by omega)).1,hqT i⟩⟩))
       h20
       (fun i hi=>by
        by_cases hM':i.val=M
        ·rw [show i=⟨M,by omega⟩ from fe hM'];exact h2M
        ·exact qo _ (u5 ⟨(l7 i (by omega) (by omega)).2,u5 ⟨(l7 i (by omega) (by omega)).1,hqT i⟩⟩))
     have hiL:idx.val+1=L-1:=by
      by_contra hne
      exact j9 hb hM3 hMo q hq (p (mk idx.val)) (p (mk L)) (p (mk (idx.val+1)))
       (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
       (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
       (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
       (fun i he=>hdj _ (he ▸ hqT i)) (fun i he=>hdj _ (he ▸ hqT i)) (fun i he=>hdj _ (he ▸ hqT i))
       (fun h=>by have:=(hp.2 _ _).mp h;dsimp only at this;omega) (fun h=>by have:=(hp.2 _ _).mp h;dsimp only at this;omega)
       ((hp.2 ⟨idx.val,by omega⟩ ⟨idx.val+1,by omega⟩).mpr (Ol rfl))
       (fun i=>hLc _ (hqT i)) h1M
       (fun i hi=>by
        by_cases h0:i.val=0
        ·rw [show i=⟨0,by omega⟩ from fe h0];exact h10
        ·exact hw1 _ (u5 ⟨(l7 i (by omega) (by omega)).2,u5 ⟨(l7 i (by omega) (by omega)).1,hqT i⟩⟩))
       h20
       (fun i hi=>by
        by_cases hM':i.val=M
        ·rw [show i=⟨M,by omega⟩ from fe hM'];exact h2M
        ·exact qo _ (u5 ⟨(l7 i (by omega) (by omega)).2,u5 ⟨(l7 i (by omega) (by omega)).1,hqT i⟩⟩))
     have qx:L=3:=by omega
     let qr:=fun i:Fin (M+1)=>q ⟨M-i.val,by omega⟩
     have jw:IP Gᶜ M qr:=b6 hq
     have a7:=b8 jw (p (mk 1))
      (fun i he=>hdj _ (by rw [he];exact hqT _))
      ⟨fun he=>hdj _ (by rw [he];exact hqT _),by dsimp only [qr];exact (show p ⟨1,by omega⟩=p ⟨idx.val,by omega⟩ from ca p (fe hi1.symm)) ▸ (show q ⟨M-0,by omega⟩=q ⟨M,by omega⟩ from ca q (fe (by dsimp only;omega))) ▸ h1M⟩
      (fun i hi=>by
       intro ha
       by_cases hM':i.val=M
       ·exact ha.2 (by simpa [qr,hM',hi1] using h10)
       ·exact ha.2 (by
         rw [←(show p ⟨idx.val,by omega⟩=p ⟨1,by omega⟩ by congr 1;exact fe hi1)]
         exact hw1 _ (u5 ⟨(l7 ⟨M-i.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)).2,
          u5 ⟨(l7 ⟨M-i.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)).1,hqT _⟩⟩)))
     have e0:=b9 a7 (p (mk 2))
      (fun i=>by
       split_ifs
       ·exact fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega
       ·exact fun he=>hdj _ (by dsimp only [qr] at he;rw [he];exact hqT ⟨M-(i.val-1),by omega⟩))
      (by
       simp only [show M+1≠0 by omega,↓reduceDIte]
       have o5:qr ⟨M+1-1,by omega⟩=q ⟨0,by omega⟩:=by dsimp only [qr];exact ca q (fe (by dsimp only;omega))
       rw [o5]
       exact ⟨fun he=>hdj _ (by rw [←he];exact hqT _),fun ha=>by
        rw [←(show p ⟨idx.val+1,by omega⟩=p ⟨2,by omega⟩ from ca p (fe (by dsimp only;omega)))] at ha
        exact h20 ha.symm⟩)
      (fun i hi=>by
       split_ifs with h0
       ·intro ha;exact ha.2 ((hp.2 ⟨1,by omega⟩ ⟨2,by omega⟩).mpr (Ol rfl))
       ·intro ha
        by_cases h1':i.val=1
        ·exact ha.2 (by simpa [qr,h1',show idx.val+1=2 by omega] using h2M.symm)
        ·exact ha.2 (by
          rw [←(show p ⟨idx.val+1,by omega⟩=p ⟨2,by omega⟩ by congr 1;exact fe (by dsimp only;omega))]
          exact (qo _ (u5 ⟨(l7 ⟨M-(i.val-1),by omega⟩ (by dsimp only;omega) (by dsimp only;omega)).2,
           u5 ⟨(l7 ⟨M-(i.val-1),by omega⟩ (by dsimp only;omega) (by dsimp only;omega)).1,hqT _⟩⟩)).symm))
     exact p0 ⟨qx,M+2,_,by omega,by rw [odd_iff] at hMo ⊢;omega,e0,by simp,by simp,
      fun i hi0 hiL=>by
       dsimp only;split_ifs with h1' h2'
       ·omega
       ·omega
       ·exact hqT _⟩
    have i7:=l1 _ (by simp) hw1
    have t4:=l1 _ (by simp) qo
    by_cases jb:G.Adj (p (mk idx.val)) u
    ·have jc:¬G.Adj (p ⟨idx.val,by omega⟩) v:=fun hv=>f8 ⟨jb,hv⟩
     have qe:¬G.Adj (p ⟨idx.val+1,by omega⟩) u:=fun hu=>o0 ⟨g1 hw1 jb,g1 qo hu⟩
     have h2v:G.Adj (p (mk (idx.val+1))) v:=t4.resolve_left qe
     exact g4 Q hQ hQT (Ol rfl) (u9 rfl) jb jc h2v qe
    ·have jc:G.Adj (p (mk idx.val)) v:=i7.resolve_left jb
     have h2v:¬G.Adj (p ⟨idx.val+1,by omega⟩) v:=fun hv=>a6 ⟨g0 hw1 jc,g0 qo hv⟩
     have qe:G.Adj (p (mk (idx.val+1))) u:=t4.resolve_right h2v
     exact g4 (fun i=>Q ⟨M-i.val,by omega⟩) (b6 hQ) (fun i=>hQT _) (Or.inr (by dsimp only [v];exact ca Q (fe (by dsimp only;omega)))) (Or.inl (by dsimp only [u];exact ca Q (fe (by dsimp only;omega))))
      (by simpa [v] using jc) (by simpa [u] using jb) (by simpa [u] using qe) (by simpa [v] using h2v)
private theorem z4 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) {L:ℕ} (p:Fin (L+1)→V) (T:Finset V)
 (hp:IP G L p) (hTne:T.Nonempty) (hTcc:y7 G T)
 (hdj:∀ i:Fin (L+1),p i∉T)
 (h0c:IC G T (p ⟨0,x5 L⟩))
 (hLc:IC G T (p ⟨L,x6 L⟩)) :
 (Even L∧Even (tc G T p))∨(Odd L∧Odd (tc G T p)):=by
 rcases wl (y4 hA) (L+1+T.card) L p T rfl hp hTne hTcc hdj h0c hLc with h|h|hl|hh
 ·exact Ol h
 ·exact u9 h
 ·
  obtain ⟨hL3,_,u,huT,v,hvT,huv,hna,hua,hva⟩:=hl
  let f8:Fin (L-2+1)→V:=fun i=>p ⟨i.val+1,by omega⟩
  exact False.elim (hA.2.2 ⟨{
   L1:=1,L2:=1,L3:=L-2,hL1:=le_rfl,hL2:=le_rfl,hL3:=by omega,
   p1:=![u,p (mk L)],
   p2:=![p (mk 0),v],
   p3:=f8,
   hp1:=⟨fun i j h=>by fin_cases i<;>fin_cases j<;>first|rfl|(simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at h;first|exact absurd h (fun he=>hdj _ (he ▸ huT))),
    fun i j=>by
     fin_cases i<;>fin_cases j
     ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩
     ·exact ⟨fun _=>by simp,fun _=>(hua ⟨L,by omega⟩).mpr (Or.inr (Or.inr rfl))⟩
     ·exact ⟨fun _=>by simp,fun _=>((hua ⟨L,by omega⟩).mpr (Or.inr (Or.inr rfl))).symm⟩
     ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩⟩,
   hp2:=⟨fun i j h=>by fin_cases i<;>fin_cases j<;>first|rfl|(simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at h;first|exact absurd h.symm (fun he=>hdj _ (he ▸ hvT))),
    fun i j=>by
     fin_cases i<;>fin_cases j
     ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩
     ·exact ⟨fun _=>by simp,fun _=>((hva ⟨0,by omega⟩).mpr (Or.inl rfl)).symm⟩
     ·exact ⟨fun _=>by simp,fun _=>(hva ⟨0,by omega⟩).mpr (Or.inl rfl)⟩
     ·exact ⟨fun h=>absurd h (G.loopless.irrefl _),by simp⟩⟩,
   hp3:=⟨fun i j h=>fe (by have:=z9 (hp.1 h);dsimp only [f8] at this;omega),
    fun i j=>by rw [hp.2];dsimp only [f8];omega⟩,
   hd12:=fun i j=>by
    fin_cases i<;>fin_cases j<;>intro he<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at he
    ·exact hdj _ (he ▸ huT)
    ·exact huv he
    ·have:=z9 (hp.1 he);dsimp only at this;rw [Fin.val_zero] at this;omega
    ·exact hdj _ (he.symm ▸ hvT),
   hd13:=fun i j=>by
    fin_cases i<;>intro he<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at he
    ·exact hdj _ (he ▸ huT)
    ·have:=z9 (hp.1 he);dsimp only [f8] at this;have:=j.isLt;omega,
   hd23:=fun i j=>by
    fin_cases i<;>intro he<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at he
    ·have:=z9 (hp.1 he);dsimp only [f8] at this;rw [Fin.val_zero] at this;omega
    ·exact hdj _ (he ▸ hvT),
   ha12:=fun i j=>by
    fin_cases i<;>fin_cases j
    ·exact ⟨fun _=>Ol ⟨rfl,rfl⟩,fun _=>(hua ⟨0,by omega⟩).mpr (Ol rfl)⟩
    ·exact ⟨fun h=>absurd h hna,by simp⟩
    ·exact ⟨fun h=>by have:=(hp.2 ⟨L,by omega⟩ ⟨0,by omega⟩).mp h;dsimp only at this;omega,by simp⟩
    ·exact ⟨fun _=>u9 ⟨rfl,rfl⟩,fun _=>((hva ⟨L,by omega⟩).mpr (u9 (u9 rfl))).symm⟩,
   ha13:=fun i j=>by
    fin_cases i<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one,true_and,false_and,one_ne_zero,zero_ne_one,or_false,false_or,f8]
    ·rw [hua];dsimp only;have:=j.isLt;omega
    ·rw [hp.2];dsimp only;have:=j.isLt;omega,
   ha23:=fun i j=>by
    fin_cases i<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one,true_and,false_and,one_ne_zero,zero_ne_one,or_false,false_or,f8]
    ·rw [hp.2];dsimp only;simp only [Fin.val_zero];have:=j.isLt;omega
    ·rw [hva];dsimp only;have:=j.isLt;omega}⟩)
 ·
  obtain ⟨hL3,M,q,hM3,_,hq,hq0,hqM,hqT⟩:=hh
  exact False.elim (j2 hA (by omega) q hq (p (mk 3)) (p (mk 0))
   (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
   (fun h=>by have:=(hp.2 ⟨3,by omega⟩ ⟨0,by omega⟩).mp h;dsimp only at this;omega)
   (fun i=>by
    by_cases h0:i.val=0
    ·rw [show i=⟨0,by omega⟩ from fe h0,hq0];exact fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega
    ·by_cases hM':i.val=M
     ·rw [show i=⟨M,by omega⟩ from fe hM',hqM];exact fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega
     ·exact fun he=>hdj _ (by rw [he];exact hqT i (by omega) (by omega)))
   (fun i=>by
    by_cases h0:i.val=0
    ·rw [show i=⟨0,by omega⟩ from fe h0,hq0];exact fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega
    ·by_cases hM':i.val=M
     ·rw [show i=⟨M,by omega⟩ from fe hM',hqM];exact fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega
     ·exact fun he=>hdj _ (by rw [he];exact hqT i (by omega) (by omega)))
   (by rw [hq0,hp.2];dsimp only;omega)
   (by rw [hqM,hp.2];dsimp only;omega)
   (fun i hi=>by
    by_cases hM':i.val=M
    ·rw [show i=⟨M,by omega⟩ from fe hM',hqM];exact (hp.2 ⟨3,by omega⟩ ⟨2,by omega⟩).mpr (Or.inr rfl)
    ·exact (show p ⟨3,by omega⟩=p ⟨L,by omega⟩ by congr 1;exact fe hL3.symm) ▸ hLc _ (hqT i hi (by omega)))
   (fun i hi=>by
    by_cases h0:i.val=0
    ·rw [show i=⟨0,by omega⟩ from fe h0,hq0];exact (hp.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl)
    ·exact h0c _ (hqT i (by omega) hi)))
private theorem z5 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) (H:IH G) (T:Finset V) (hTne:T.Nonempty) (hTcc:y7 G T)
 (hdj:∀ i:Fin H.len,H.f i∉T)
 {a b:Fin H.len} (hna:¬G.Adj (H.f a) (H.f b)) (hab:a≠b)
 (ha:IC G T (H.f a)) (hb:IC G T (H.f b)) :
 Even (w8 G T H):=by
 let H':=w7 H a
 have hlen:=H.hlen
 have f8:=f0 (G:=G) (T:=T) H a
 let k:ℕ:=(b.val+H.len-a.val) % H.len
 have g0:k < H.len:=mod_lt _ (by omega)
 have g3:H'.f ⟨k,g0⟩=H.f b:=by
  dsimp only [H',w7,k];congr 1;exact fe (by
   dsimp only;rw [add_mod,mod_mod,←add_mod,show a.val+(b.val+H.len-a.val)=b.val+H.len by have:=a.isLt;omega,
    add_mod_right,x4 b.isLt])
 have ha0:H'.f ⟨0,by dsimp only [H',w7];omega⟩=H.f a:=by
  dsimp only [H',w7];congr 1;exact fe (by simpa using x4 a.isLt)
 have hk2:2≤ k:=by
  by_contra hlt
  have g1:k=0∨k=1:=by omega
  rcases g1 with h0|h1
  ·exact hab (H.hinj (by rw [←ha0,←g3];congr 1;exact fe h0.symm))
  ·have hadj:G.Adj (H'.f ⟨0,by dsimp only [H',w7];omega⟩) (H'.f ⟨k,g0⟩):=
    (H'.hadj _ _ (fun h=>by have:=z9 h;dsimp only at this;omega)).mpr (Or.inl (by dsimp only;omega))
   rw [ha0,g3] at hadj;exact hna hadj
 have f9:k≤ H.len-2:=by
  by_contra hgt
  have hkL:k=H.len-1:=by omega
  have hadj:G.Adj (H'.f ⟨0,by dsimp only [H',w7];omega⟩) (H'.f ⟨k,g0⟩):=
   (H'.hadj _ _ (fun h=>by have:=z9 h;dsimp only at this;omega)).mpr (Or.inr (Or.inr (Or.inl (by dsimp only [H',w7];omega))))
  rw [ha0,g3] at hadj;exact hna hadj
 let p1:Fin (k+1)→V:=fun i=>H'.f ⟨i.val,by dsimp only [H',w7];omega⟩
 let p2:Fin (H.len-k+1)→V:=fun i=>H'.f ⟨(k+i.val) % H.len,mod_lt _ (by omega)⟩
 have hp1:IP G k p1:=⟨fun i j h=>fe (by have:=z9 (H'.hinj h);dsimp only at this;omega),fun i j=>by by_cases hij:i=j;subst hij;simp;rw [show p1 i=H'.f ⟨i.val,by dsimp only [H',w7];omega⟩ from rfl,show p1 j=H'.f ⟨j.val,by dsimp only [H',w7];omega⟩ from rfl,H'.hadj _ _ (fun h=>hij (fe (by have:=z9 h;dsimp only at this;omega)))];unfold CA;dsimp only [H',w7];omega⟩
 have hp2:IP G (H.len-k) p2:=
  ⟨fun i j h=>by
   have hv:=z9 (H'.hinj h);dsimp only at hv
   have hi:=i.isLt;have hj:=j.isLt
   by_cases hi':k+i.val < H.len<;>by_cases hj':k+j.val < H.len
   ·rw [x4 hi',x4 hj'] at hv;exact fe (by omega)
   ·rw [x4 hi',show k+j.val=H.len by omega,mod_self] at hv;omega
   ·rw [x4 hj',show k+i.val=H.len by omega,mod_self] at hv;omega
   ·exact fe (by omega),
   fun i j=>by
    by_cases hij:i=j
    ·subst hij;simp
    ·have hne:(⟨(k+i.val) % H.len,mod_lt _ (by omega)⟩:Fin H'.len) ≠
      ⟨(k+j.val) % H.len,mod_lt _ (by omega)⟩:=fun h=>by
      have hv:=z9 h;dsimp only at hv
      have hi:=i.isLt;have hj:=j.isLt
      by_cases hi':k+i.val < H.len<;>by_cases hj':k+j.val < H.len
      ·rw [x4 hi',x4 hj'] at hv;exact hij (fe (by omega))
      ·rw [x4 hi',show k+j.val=H.len by omega,mod_self] at hv;omega
      ·rw [x4 hj',show k+i.val=H.len by omega,mod_self] at hv;omega
      ·exact hij (fe (by omega))
     dsimp only [p2];rw [H'.hadj _ _ hne];unfold CA;dsimp only
     dsimp only [H',w7]
     have hi:=i.isLt;have hj:=j.isLt;have:=H.hlen
     by_cases hi':k+i.val < H.len<;>by_cases hj':k+j.val < H.len
     ·rw [x4 hi',x4 hj'];omega
     ·rw [x4 hi',show k+j.val=H.len by omega,mod_self];omega
     ·rw [show k+i.val=H.len by omega,mod_self,x4 hj'];omega
     ·omega⟩
 have h1:=z4 hA p1 T hp1 hTne hTcc (fun i=>hdj _) (by simpa [p1,ha0] using ha) (by simpa [p1,g3] using hb)
 have h2:=z4 hA p2 T hp2 hTne hTcc (fun i=>hdj _)
  (by dsimp only [p2];rw [show (⟨(k+0) % H.len,mod_lt _ (by omega)⟩:Fin H'.len)=⟨k,g0⟩ from fe (by dsimp only;rw [Nat.add_zero,x4 g0]),g3];exact hb)
  (by dsimp only [p2];rw [show (⟨(k+(H.len-k)) % H.len,mod_lt _ (by omega)⟩:Fin H'.len)=⟨0,by dsimp only [H',w7];omega⟩ from fe (by dsimp only;rw [show k+(H.len-k)=H.len by omega,mod_self]),ha0];exact ha)
 have g2:Even H.len:=d8 (y4 hA) H
 rw [←f8,f1 H' (by omega) g0];change Even (tc G T p1+tc G T p2)
 rcases h1 with ⟨ek,ec1⟩|⟨ok,oc1⟩<;>rcases h2 with ⟨er,ec2⟩|⟨or',oc2⟩
 ·rw [even_iff] at ec1 ec2 ⊢;omega
 ·rw [even_iff] at ek g2;rw [odd_iff] at or';omega
 ·rw [odd_iff] at ok;rw [even_iff] at er g2;omega
 ·rw [odd_iff] at oc1 oc2;rw [even_iff];omega
private theorem y8 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) {a b:V} (S:IsSnakeData G a b) (T:Finset V)
 (_hTne:T.Nonempty) (hTcc:y7 G T)
 (hd1:∀ i,S.s1 i∉T) (hd2:∀ i,S.s2 i∉T)
 (hd3:∀ i,S.s3 i∉T) (hd4:∀ i,S.s4 i∉T)
 (haC:IC G T a) (hbC:IC G T b) :
 let a':=S.s1 ⟨S.L1,x6 S.L1⟩
 let c:=S.s3 ⟨0,x5 S.L3⟩
 let d:=S.s4 ⟨0,x5 S.L4⟩
 (IC G T a'∧IC G T c)∨
 (IC G T a'∧IC G T d)∨
 (IC G T c∧IC G T d):=by
 intro a' c d
 let b':=S.s2 ⟨S.L2,x6 S.L2⟩
 let c':=S.s3 ⟨S.L3,x6 S.L3⟩
 let d':=S.s4 ⟨S.L4,x6 S.L4⟩
 have n9:IsBerge G:=y4 hA
 let m:ℕ:=S.L3+S.L4+1
 let w:Fin (m+1)→V:=fun i=>
  if h:i.val≤ S.L3 then S.s3 ⟨i.val,by omega⟩
  else S.s4 ⟨m-i.val,by omega⟩
 have l4:Injective w:=fun i j hij=>by
  dsimp only [w] at hij;split_ifs at hij with hi hj
  ·exact fe (by have:=z9 (S.hs3.1 hij);dsimp only at this;omega)
  ·exact absurd hij (S.hd34 _ _)
  ·exact absurd hij.symm (S.hd34 _ _)
  ·exact fe (by have:=z9 (S.hs4.1 hij);dsimp only at this;omega)
 have l1:∀ i j:Fin (m+1),G.Adj (w i) (w j) ↔
  i.val+1=j.val∨j.val+1=i.val∨(i.val=0∧j.val=m)∨(j.val=0∧i.val=m):=fun i j=>by
  dsimp only [w];split_ifs with hi hj
  ·rw [S.hs3.2];dsimp only;have:=S.hL4;omega
  ·rw [S.ha34];dsimp only;have:=S.hL3;have:=S.hL4;omega
  ·rw [G.adj_comm,S.ha34];dsimp only;have:=S.hL3;have:=S.hL4;omega
  ·rw [S.hs4.2];dsimp only;have:=S.hL3;have:=S.hL4;omega
 have g0:∀ {a b:ℕ} (hab:a≤ b) (hb:b≤ m) (hnot:b-a < m),
  IP G (b-a) (fun i=>w ⟨a+i.val,by omega⟩):=fun hab hb hnot=>
  ⟨fun i j h=>fe (by have:=z9 (l4 h);dsimp only at this;omega),
   fun i j=>by rw [l1];dsimp only;omega⟩
 have l3:Injective w ×' (∀ i j:Fin (m+1),G.Adj (w i) (w j) ↔
  i.val+1=j.val∨j.val+1=i.val∨(i.val=0∧j.val=m)∨(j.val=0∧i.val=m)):=⟨l4,l1⟩
 have s5:w ⟨0,by omega⟩=c:=by simp [w,c]
 have hwm:w ⟨m,by omega⟩=d:=by
  simp only [w,show ¬(m≤ S.L3) by have:=S.hL4;omega,↓reduceDIte,sub_self,d]
 have n3:w ⟨S.L3,by omega⟩=c':=by simp [w,c']
 have p7:w ⟨S.L3+1,by omega⟩=d':=by
  simp only [w,show ¬(S.L3+1≤ S.L3) by omega,↓reduceDIte]
  congr 1;exact fe (by dsimp only;omega)
 have g2:∀ i:Fin (m+1),G.Adj a' (w i)↔i.val=0∨i.val=m:=fun i=>by
  dsimp only [w,a'];split_ifs with h
  ·rw [S.ha13];dsimp only;have:=S.hL4;omega
  ·rw [S.ha14];dsimp only;have:=S.hL4;omega
 have g3:∀ i:Fin (m+1),G.Adj b' (w i)↔i.val=S.L3∨i.val=S.L3+1:=fun i=>by
  dsimp only [w,b'];split_ifs with h
  ·rw [S.ha23];dsimp only;omega
  ·rw [S.ha24];dsimp only;omega
 have g7:∀ i j,S.s1 i≠w j:=fun i j=>by
  dsimp only [w];split_ifs;exact S.hd13 _ _;exact S.hd14 _ _
 have g8:∀ i j,S.s2 i≠w j:=fun i j=>by
  dsimp only [w];split_ifs;exact S.hd23 _ _;exact S.hd24 _ _
 have g6:∀ j,w j∉T:=fun j=>by
  dsimp only [w];split_ifs;exact hd3 _;exact hd4 _
 have l8:∀ i j,G.Adj (S.s1 i) (w j)↔i.val=S.L1∧(j.val=0∨j.val=m):=fun i j=>by
  dsimp only [w];split_ifs with h
  ·rw [S.ha13];dsimp only;have:=S.hL4;omega
  ·rw [S.ha14];dsimp only;have:=S.hL4;omega
 have l9:∀ i j,G.Adj (S.s2 i) (w j)↔i.val=S.L2∧(j.val=S.L3∨j.val=S.L3+1):=fun i j=>by
  dsimp only [w];split_ifs with h
  ·rw [S.ha23];dsimp only;omega
  ·rw [S.ha24];dsimp only;omega
 have hcd:G.Adj c d:=(S.ha34 ⟨0,by omega⟩ ⟨0,by omega⟩).mpr (Ol ⟨rfl,rfl⟩)
 have n8:G.Adj a' c:=(S.ha13 ⟨S.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩
 have p0:G.Adj a' d:=(S.ha14 ⟨S.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩
 have m6:G.Adj b' c':=(S.ha23 ⟨S.L2,by omega⟩ ⟨S.L3,by omega⟩).mpr ⟨rfl,rfl⟩
 have m1:G.Adj b' d':=(S.ha24 ⟨S.L2,by omega⟩ ⟨S.L4,by omega⟩).mpr ⟨rfl,rfl⟩
 have m0:G.Adj c' d':=(S.ha34 ⟨S.L3,by omega⟩ ⟨S.L4,by omega⟩).mpr (u9 ⟨rfl,rfl⟩)
 have g5:∀ t∈T,(G.Adj t a'∧G.Adj t c)∨(G.Adj t a'∧G.Adj t d)∨(G.Adj t c∧G.Adj t d):=by
  intro t htT
  obtain ⟨i1,hi1,l2⟩:=w6 (fun x=>G.Adj t x) S.s1
   ⟨⟨0,by omega⟩,(haC t htT).symm |> (S.ha0.symm ▸ ·)⟩
  obtain ⟨i2,hi2,l0⟩:=w6 (fun x=>G.Adj t x) S.s2
   ⟨⟨0,by omega⟩,(hbC t htT).symm |> (S.hb0.symm ▸ ·)⟩
  let L1t:=S.L1-i1.val+1
  let r9:Fin (L1t+1)→V:=fun i=>
   if h:i.val=L1t then t else S.s1 ⟨S.L1-i.val,by omega⟩
  have n1:IP G L1t r9:=by
   have r2:=b9 (b6 (b7 S.hs1 (by omega:i1.val≤ S.L1) le_rfl)) t
    (fun i he=>hd1 _ (he ▸ htT))
    (by dsimp only;convert hi1.symm using 2;exact fe (by dsimp only;omega))
    (fun i hi ha=>l2 ⟨S.L1-i.val,by omega⟩ (by dsimp only;omega) (by convert ha.symm using 2;exact fe (by dsimp only;omega)))
   have heq:(fun i:Fin (S.L1-i1.val+1+1)=>
    if h:i.val=S.L1-i1.val+1 then t else S.s1 ⟨i1.val+(S.L1-i1.val-i.val),by omega⟩)=r9:=
    funext fun i=>by dsimp only [r9];split_ifs;rfl;congr 1;exact fe (by dsimp only;omega)
   rwa [heq] at r2
  let L2t:=S.L2-i2.val+1
  let r4:Fin (L2t+1)→V:=fun i=>
   if h:i.val=L2t then t else S.s2 ⟨S.L2-i.val,by omega⟩
  have p4:IP G L2t r4:=by
   have r2:=b9 (b6 (b7 S.hs2 (by omega:i2.val≤ S.L2) le_rfl)) t
    (fun i he=>hd2 _ (he ▸ htT))
    (by dsimp only;convert hi2.symm using 2;exact fe (by dsimp only;omega))
    (fun i hi ha=>l0 ⟨S.L2-i.val,by omega⟩ (by dsimp only;omega) (by convert ha.symm using 2;exact fe (by dsimp only;omega)))
   have heq:(fun i:Fin (S.L2-i2.val+1+1)=>
    if h:i.val=S.L2-i2.val+1 then t else S.s2 ⟨i2.val+(S.L2-i2.val-i.val),by omega⟩)=r4:=
    funext fun i=>by dsimp only [r4];split_ifs;rfl;congr 1;exact fe (by dsimp only;omega)
   rwa [heq] at r2
  by_cases n4:∃ j:Fin (m+1),G.Adj t (w j)
  ·obtain ⟨jmin,hjmin,n2⟩:=w5 (fun x=>G.Adj t x) w n4
   obtain ⟨jmax,hjmax,p5⟩:=w6 (fun x=>G.Adj t x) w n4
   by_cases m3:jmin.val=0∧jmax.val=m
   ·exact Or.inr (Or.inr ⟨by rw [←s5];exact (show jmin=⟨0,by omega⟩ from fe m3.1) ▸ hjmin,by rw [←hwm];exact (show jmax=⟨m,by omega⟩ from fe m3.2) ▸ hjmax⟩)
   by_cases g9:jmin.val+2≤ jmax.val
   ·
    by_cases p8:G.Adj t a'
    ·by_cases r8:jmin.val=0
     ·exact Or.inl ⟨p8,by rw [←s5];exact (show jmin=⟨0,by omega⟩ from fe r8) ▸ hjmin⟩
     ·by_cases r6:jmax.val=m
      ·exact Or.inr (Or.inl ⟨p8,by rw [←hwm];exact (show jmax=⟨m,by omega⟩ from fe r6) ▸ hjmax⟩)
      ·have hp1:=b9 (g0 (zero_le jmin.val) (by omega) (by omega)) t
        (fun i he=>g6 _ (he ▸ htT)) (by convert hjmin.symm using 2;exact fe (by dsimp only;omega))
        (fun i hi ha=>n2 ⟨i.val,by omega⟩ (by dsimp only;omega) (by convert ha.symm using 2;exact fe (by dsimp only;omega)))
       have hp2:=b9 (b6 (g0 (by omega:jmax.val≤ m) le_rfl (by omega))) t
        (fun i he=>g6 _ (he ▸ htT)) (by convert hjmax.symm using 2;exact fe (by dsimp only;omega))
        (fun i hi ha=>p5 ⟨m-i.val,by omega⟩ (by dsimp only;omega) (by convert ha.symm using 2;exact fe (by dsimp only;omega)))
       exact False.elim (y3 n9 (u9 (u9 ⟨by omega,by omega⟩)) (by omega) (by omega) (by omega)
        ![a',t] _ _
        ⟨fun i j h=>by fin_cases i<;>fin_cases j<;>first|rfl|(simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at h;first|exact absurd (h ▸ htT) (hd1 _)),
         fun i j=>by fin_cases i<;>fin_cases j<;>simp [p8,p8.symm]⟩
        hp1 hp2 (by simp) (by simp)
        (fun i j hi hj=>by dsimp only;split_ifs;omega;exact (show i=⟨0,by decide⟩ from fe (by dsimp only;omega)) ▸ g7 _ _)
        (fun i j hi hj=>by dsimp only;split_ifs;omega;exact (show i=⟨0,by decide⟩ from fe (by dsimp only;omega)) ▸ g7 _ _)
        (fun i j hi hj=>by
         dsimp only;split_ifs;omega;omega;omega
         exact fun he=>by have:=z9 (l3.1 he);dsimp only at this;omega)
        (fun i j hi hj=>by
         dsimp only;split_ifs;omega
         have hi0:i.val=0:=by omega
         rw [show i=⟨0,by decide⟩ from fe hi0];simp only [Fin.zero_eta,cons_val_zero,g2,true_and];have:=j.isLt;dsimp only [m];omega)
        (fun i j hi hj=>by
         dsimp only;split_ifs;omega
         have hi0:i.val=0:=by omega
         rw [show i=⟨0,by decide⟩ from fe hi0];simp only [Fin.zero_eta,cons_val_zero,g2,true_and];have:=j.isLt;dsimp only [m];omega)
        (fun i j hi hj=>by
         dsimp only;split_ifs;omega;omega;omega
         rw [l3.2];dsimp only;omega))
    ·have l6:i1.val < S.L1:=by
      by_contra hge;exact p8 (by simpa [a',show i1=⟨S.L1,by omega⟩ from fe (by dsimp only;omega)] using hi1)
     have hp1:=b9 (g0 (zero_le jmin.val) (by omega) (by omega)) t
      (fun i he=>g6 _ (he ▸ htT)) (by convert hjmin.symm using 2;exact fe (by dsimp only;omega))
      (fun i hi ha=>n2 ⟨i.val,by omega⟩ (by dsimp only;omega) (by convert ha.symm using 2;exact fe (by dsimp only;omega)))
     have hp2:=b9 (b6 (g0 (by omega:jmax.val≤ m) le_rfl (by omega))) t
      (fun i he=>g6 _ (he ▸ htT)) (by convert hjmax.symm using 2;exact fe (by dsimp only;omega))
      (fun i hi ha=>p5 ⟨m-i.val,by omega⟩ (by dsimp only;omega) (by convert ha.symm using 2;exact fe (by dsimp only;omega)))
     have n7:∀ (hnot:jmin.val≠0∨jmax.val≠m),False:=fun hnot=>
      y3 n9
       (hnot.elim (fun h=>Ol ⟨by omega,by omega⟩) (fun h=>u9 (Ol ⟨by omega,by omega⟩)))
       (by omega) (by omega) (by omega) r9 _ _ n1 hp1 hp2 (by simp [r9]) (by simp [r9])
       (fun i j hi hj=>by dsimp only [r9];split_ifs;omega;omega;omega;exact g7 _ _)
       (fun i j hi hj=>by dsimp only [r9];split_ifs;omega;omega;omega;exact g7 _ _)
       (fun i j hi hj=>by dsimp only;split_ifs;omega;omega;omega;exact fun he=>by have:=z9 (l3.1 he);dsimp only at this;omega)
       (fun i j hi hj=>by dsimp only [r9];split_ifs;omega;omega;omega;rw [l8];dsimp only;omega)
       (fun i j hi hj=>by dsimp only [r9];split_ifs;omega;omega;omega;rw [l8];dsimp only;omega)
       (fun i j hi hj=>by dsimp only;split_ifs;omega;omega;omega;rw [l3.2];dsimp only;omega)
     by_cases h1:jmin.val=0
     ·by_cases h2:jmax.val=m
      ·exact absurd ⟨h1,h2⟩ m3
      ·exact False.elim (n7 (u9 h2))
     ·exact False.elim (n7 (Ol h1))
   ·by_cases m2:jmin.val=jmax.val
    ·
     have m5:∀ j:Fin (m+1),G.Adj t (w j)↔j=jmin:=fun j=>
      ⟨fun ha=>by
       have h1:=n2 j;have h2:=p5 j
       have:¬(j.val < jmin.val):=fun h=>h1 h ha
       have:¬(jmax.val < j.val):=fun h=>h2 h ha
       exact fe (by omega),
       fun he=>he ▸ hjmin⟩
     by_cases hj0:jmin.val=0
     ·
      have r8:G.Adj t c:=by rw [←s5];exact (show jmin=⟨0,by omega⟩ from fe hj0) ▸ hjmin
      let p1:Fin (L2t+1+1)→V:=fun i=>if h:i.val=L2t+1 then c else r4 ⟨i.val,by omega⟩
      have hp1:=b9 p4 c (fun i=>by
       dsimp only [r4];split_ifs;exact fun he=>hd3 _ (he.symm ▸ htT);exact fun he=>S.hd23 _ _ he.symm)
       (by simpa [r4] using r8)
       (fun i hi=>by
        dsimp only [r4];split_ifs with hL
        ·omega
        ·rw [S.ha23];dsimp only;have:=S.hL3;omega)
      let p2:Fin (S.L3+1)→V:=fun i=>S.s3 ⟨S.L3-i.val,by omega⟩
      let p3:Fin (S.L4+1+1)→V:=fun i=>if h:i.val=S.L4+1 then c else S.s4 ⟨S.L4-i.val,by omega⟩
      have hp3:=b9 (b6 S.hs4) c (fun i=>S.hd34 _ _)
       (by dsimp only [c];convert hcd.symm using 2;exact fe (by dsimp only;omega))
       (fun i hi=>by rw [G.adj_comm,S.ha34];dsimp only;have:=i.isLt;have:=S.hL4;have:=S.hL3;omega)
      exact False.elim (y3 n9 (u9 (Ol ⟨by omega,by have:=S.hL4;omega⟩))
       (by omega) S.hL3 (by have:=S.hL4;omega) p1 p2 p3 hp1 (b6 S.hs3) hp3
       (by simp [p1,p2,c]) (by simp [p1,p3,c])
       (fun i j hi hj=>by dsimp only [p1,r4,p2];simp only [show ¬(i.val=L2t+1) by omega,↓reduceDIte];split_ifs;exact fun he=>hd3 _ (he.symm ▸ htT);exact S.hd23 _ _)
       (fun i j hi hj=>by dsimp only [p1,r4,p3];simp only [show ¬(i.val=L2t+1) by omega,show ¬(j.val=S.L4+1) by omega,↓reduceDIte];split_ifs;exact fun he=>hd4 _ (he.symm ▸ htT);exact S.hd24 _ _)
       (fun i j hi hj=>by dsimp only [p2,p3];split_ifs;omega;exact S.hd34 _ _)
       (fun i j hi hj=>by
        dsimp only [p1,r4,p2];simp only [show ¬(i.val=L2t+1) by omega,↓reduceDIte];split_ifs with h1'
        ·have hne:(⟨S.L3-j.val,by omega⟩:Fin (m+1))≠jmin:=fun he=>by have:=z9 he;dsimp only at this;omega
         exact ⟨fun ha=>absurd ((m5 ⟨S.L3-j.val,by omega⟩).mp (by simpa [w,show S.L3-j.val≤ S.L3 by omega] using ha)) hne,fun h=>by omega⟩
        ·rw [S.ha23];dsimp only;omega)
       (fun i j hi hj=>by
        dsimp only [p1,r4,p3];simp only [show ¬(i.val=L2t+1) by omega,show ¬(j.val=S.L4+1) by omega,↓reduceDIte]
        split_ifs with h1'
        ·have:¬G.Adj t (w ⟨m-(S.L4-j.val),by omega⟩):=fun ha=>by have:=z9 ((m5 _).mp ha);dsimp only at this;omega
         simp only [w,show ¬(m-(S.L4-j.val)≤ S.L3) by omega,↓reduceDIte] at this
         exact ⟨fun ha=>absurd (by simpa [show m-(m-(S.L4-j.val))=S.L4-j.val by omega] using ha) this,fun h=>by omega⟩
        ·rw [S.ha24];dsimp only;omega)
       (fun i j hi hj=>by dsimp only [p2,p3];split_ifs;omega;rw [S.ha34];dsimp only;omega))
     ·by_cases hjm:jmin.val=m
      ·
       have r6:G.Adj t d:=by rw [←hwm];exact (show jmin=⟨m,by omega⟩ from fe hjm) ▸ hjmin
       let p1:Fin (L2t+1+1)→V:=fun i=>if h:i.val=L2t+1 then d else r4 ⟨i.val,by omega⟩
       have hp1:=b9 p4 d (fun i=>by
        dsimp only [r4];split_ifs;exact fun he=>hd4 _ (he.symm ▸ htT);exact fun he=>S.hd24 _ _ he.symm)
        (by simpa [r4] using r6)
        (fun i hi=>by
         dsimp only [r4];split_ifs with hL
         ·omega
         ·rw [S.ha24];dsimp only;have:=S.hL4;omega)
       let p2:Fin (S.L3+1+1)→V:=fun i=>if h:i.val=S.L3+1 then d else S.s3 ⟨S.L3-i.val,by omega⟩
       have hp2:=b9 (b6 S.hs3) d (fun i=>fun he=>S.hd34 _ _ he.symm)
        (by dsimp only [d];convert hcd using 2;exact fe (by dsimp only;omega))
        (fun i hi=>by rw [S.ha34];dsimp only;have:=i.isLt;have:=S.hL3;have:=S.hL4;omega)
       let p3:Fin (S.L4+1)→V:=fun i=>S.s4 ⟨S.L4-i.val,by omega⟩
       exact False.elim (y3 n9 (Ol ⟨by omega,by have:=S.hL3;omega⟩)
        (by omega) (by have:=S.hL3;omega) S.hL4 p1 p2 p3 hp1 hp2 (b6 S.hs4)
        (by simp [p1,p2,d]) (by simp [p1,p3,d])
        (fun i j hi hj=>by dsimp only [p1,r4,p2];simp only [show ¬(i.val=L2t+1) by omega,show ¬(j.val=S.L3+1) by omega,↓reduceDIte];split_ifs;exact fun he=>hd3 _ (he.symm ▸ htT);exact S.hd23 _ _)
        (fun i j hi hj=>by dsimp only [p1,r4,p3];simp only [show ¬(i.val=L2t+1) by omega,↓reduceDIte];split_ifs;exact fun he=>hd4 _ (he.symm ▸ htT);exact S.hd24 _ _)
        (fun i j hi hj=>by dsimp only [p2,p3];split_ifs;omega;exact S.hd34 _ _)
        (fun i j hi hj=>by
         dsimp only [p1,r4,p2];simp only [show ¬(i.val=L2t+1) by omega,show ¬(j.val=S.L3+1) by omega,↓reduceDIte]
         split_ifs with h1'
         ·have hne:(⟨S.L3-j.val,by omega⟩:Fin (m+1))≠jmin:=fun he=>by have:=z9 he;dsimp only at this;omega
          exact ⟨fun ha=>absurd ((m5 ⟨S.L3-j.val,by omega⟩).mp (by simpa [w,show S.L3-j.val≤ S.L3 by omega] using ha)) hne,fun h=>by omega⟩
         ·rw [S.ha23];dsimp only;omega)
        (fun i j hi hj=>by
         dsimp only [p1,r4,p3];simp only [show ¬(i.val=L2t+1) by omega,↓reduceDIte];split_ifs with h1'
         ·have:¬G.Adj t (w ⟨m-(S.L4-j.val),by omega⟩):=fun ha=>by have:=z9 ((m5 _).mp ha);dsimp only at this;omega
          simp only [w,show ¬(m-(S.L4-j.val)≤ S.L3) by omega,↓reduceDIte] at this
          exact ⟨fun ha=>absurd (by simpa [show m-(m-(S.L4-j.val))=S.L4-j.val by omega] using ha) this,fun h=>by omega⟩
         ·rw [S.ha24];dsimp only;omega)
        (fun i j hi hj=>by dsimp only [p2,p3];split_ifs;omega;rw [S.ha34];dsimp only;omega))
      ·
       let r5:=w jmin
       let p1:Fin (L1t+1+1)→V:=fun i=>if h:i.val=L1t+1 then r5 else r9 ⟨i.val,by omega⟩
       have hp1:=b9 n1 r5 (fun i=>by
        dsimp only [r9];split_ifs;exact fun he=>g6 _ (he.symm ▸ htT);exact (g7 _ _).symm)
        (by simpa [r9] using hjmin)
        (fun i hi=>by
         dsimp only [r9];split_ifs with hL
         ·omega
         ·rw [l8];dsimp only;omega)
       let p2:Fin (jmin.val+1)→V:=fun i=>w ⟨i.val,by omega⟩
       let p3:Fin (m-jmin.val+1)→V:=fun i=>w ⟨m-i.val,by omega⟩
       exact False.elim (y3 n9
        (by
         by_cases hj1:jmin.val=1
         ·exact u9 (Ol ⟨by omega,by have:=S.hL3;have:=S.hL4;omega⟩)
         ·exact Ol ⟨by omega,by omega⟩)
        (by omega) (by omega) (by omega) p1 p2 p3 hp1
        (by simpa only [sub_zero,Nat.zero_add] using g0 (zero_le jmin.val) (by omega) (by omega))
        (by
         have h:=b6 (g0 (by omega:jmin.val≤ m) le_rfl (by omega))
         have heq:(fun i:Fin (m-jmin.val+1)=>w ⟨jmin.val+(m-jmin.val-i.val),by omega⟩)=p3:=funext fun i=>by dsimp only [p3];congr 1;exact fe (by dsimp only;omega)
         rwa [heq] at h)
        (by simp only [p1,↓reduceDIte,p2];congr 1)
        (by simp only [p1,↓reduceDIte,p3];exact ca w (fe (by dsimp only;omega)))
        (fun i j hi hj=>by dsimp only [p1,r9,p2];split_ifs;omega;exact fun he=>g6 _ (he.symm ▸ htT);exact g7 _ _)
        (fun i j hi hj=>by dsimp only [p1,r9,p3];split_ifs;omega;exact fun he=>g6 _ (he.symm ▸ htT);exact g7 _ _)
        (fun i j hi hj=>by dsimp only [p2,p3];exact fun he=>by have:=z9 (l3.1 he);dsimp only at this;omega)
        (fun i j hi hj=>by
         dsimp only [p1,r9,p2];simp only [show ¬(i.val=L1t+1) by omega,↓reduceDIte]
         split_ifs with h1'
         ·exact ⟨fun ha=>absurd (z9 ((m5 ⟨j.val,by omega⟩).mp ha)) (by dsimp only;omega),fun h=>by omega⟩
         ·rw [l8];dsimp only;omega)
        (fun i j hi hj=>by
         dsimp only [p1,r9,p3];simp only [show ¬(i.val=L1t+1) by omega,↓reduceDIte]
         split_ifs with h1'
         ·exact ⟨fun ha=>absurd (z9 ((m5 ⟨m-j.val,by omega⟩).mp ha)) (by dsimp only;omega),fun h=>by omega⟩
         ·rw [l8];dsimp only;omega)
        (fun i j hi hj=>by dsimp only [p2,p3];rw [l3.2];dsimp only;omega))
    ·
     have l7:jmin.val≤ jmax.val:=by by_contra hgt;exact p5 jmin (by omega) hjmin
     have m7:jmax.val=jmin.val+1:=by omega
     have l5:∀ j:Fin (m+1),G.Adj t (w j)↔j.val=jmin.val∨j.val=jmin.val+1:=fun j=>
      ⟨fun ha=>by have:=n2 j;have:=p5 j;by_contra hno;push Not at hno;exact (by omega:j.val < jmin.val∨jmax.val < j.val).elim (fun h=>n2 j h ha) (fun h=>p5 j h ha),
       fun h=>by rcases h with h|h<;>[rw [show j=jmin from fe h];rw [show j=jmax from fe (by omega)]]<;>assumption⟩
     by_cases hj0:jmin.val=0
     ·
      by_cases p8:G.Adj t a'
      ·exact Or.inl ⟨p8,by rw [←s5];exact (show jmin=⟨0,by omega⟩ from fe hj0) ▸ hjmin⟩
      ·have l6:i1.val < S.L1:=by
        by_contra hge;exact p8 (by simpa [a',show i1=⟨S.L1,by omega⟩ from fe (by dsimp only;omega)] using hi1)
       have r8:G.Adj t c:=by rw [←s5];exact (show jmin=⟨0,by omega⟩ from fe hj0) ▸ hjmin
       have n6:IP G (S.L4+L2t+1) (fun i=>
        if h:i.val≤ S.L4 then S.s4 ⟨i.val,by omega⟩ else r4 ⟨i.val-S.L4-1,by omega⟩):=
        c2 S.hs4 p4
         (fun i j=>by dsimp only [r4];split_ifs;exact fun he=>hd4 _ (he ▸ htT);exact fun he=>S.hd24 _ _ he.symm)
         (fun i j=>by
          dsimp only [r4];split_ifs with hL
          ·exact ⟨fun ha=>absurd ((l5 ⟨m-i.val,by omega⟩).mp (by
            have:w ⟨m-i.val,by omega⟩=S.s4 i:=by simp only [w,show ¬(m-i.val≤ S.L3) by dsimp only [m];omega,↓reduceDIte];congr 1;exact fe (by dsimp only [m];omega)
            rw [this];exact ha.symm)) (by have:=i.isLt;dsimp only [m];have:=S.hL3;have:=S.hL4;omega),fun h=>by omega⟩
          ·rw [G.adj_comm,S.ha24];dsimp only;have:=i.isLt;have:=j.isLt;have:=S.hL4;omega)
       exact False.elim (y3 n9 (u9 (Ol ⟨by omega,by have:=S.hL4;omega⟩))
        (by omega) le_rfl (by have:=S.hL4;omega) r9 ![c,t] _ n1
        ⟨fun i j h=>by fin_cases i<;>fin_cases j<;>first|rfl|(simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at h;first|exact absurd (h ▸ htT) (hd3 _)),
         fun i j=>by fin_cases i<;>fin_cases j<;>simp [r8,r8.symm]⟩
        n6 (by simp [r9]) (by simp only [r9,show ¬(S.L4+L2t+1≤ S.L4) by omega,↓reduceDIte,r4];rw [dif_pos (by omega)])
        (fun i j hi hj=>by dsimp only [r9];rw [show j=⟨0,by decide⟩ from fe (by dsimp only;omega),dif_neg (by omega)];exact S.hd13 _ _)
        (fun i j hi hj=>by
         dsimp only [r9];rw [dif_neg (by omega)]
         split_ifs with h2'
         ·exact S.hd14 _ _
         ·dsimp only [r4];rw [dif_neg (by omega)];exact S.hd12 _ _)
        (fun i j hi hj=>by
         rw [show i=⟨0,by decide⟩ from fe (by dsimp only;omega)];simp only [Fin.zero_eta,cons_val_zero]
         split_ifs with h2'
         ·exact S.hd34 _ _
         ·dsimp only [r4];rw [dif_neg (by omega)];exact fun he=>S.hd23 _ _ he.symm)
        (fun i j hi hj=>by dsimp only [r9];have n5:j.val=0:=(by omega);rw [show j=⟨0,by decide⟩ from fe n5,dif_neg (by omega)];simp only [Fin.zero_eta,cons_val_zero,and_true];rw [S.ha13];dsimp only;have:=i.isLt;dsimp only [L1t] at hi;omega)
        (fun i j hi hj=>by
         dsimp only [r9];rw [dif_neg (by omega)]
         split_ifs with h2'
         ·rw [S.ha14];dsimp only;omega
         ·dsimp only [r4];rw [dif_neg (by omega)];exact ⟨fun h=>absurd h (S.ha12 _ _),fun h=>by omega⟩)
        (fun i j hi hj=>by
         rw [show i=⟨0,by decide⟩ from fe (by dsimp only;omega)];simp only [Fin.zero_eta,cons_val_zero]
         split_ifs with h2'
         ·have n0:i.val=0:=(by omega);rw [S.ha34];dsimp only;simp only [true_and];have:=S.hL3;have:=S.hL4;omega
         ·dsimp only [r4];rw [dif_neg (by omega),G.adj_comm,S.ha23];dsimp only;have:=S.hL3;omega))
     ·by_cases hjm:jmax.val=m
      ·
       by_cases p8:G.Adj t a'
       ·exact Or.inr (Or.inl ⟨p8,by rw [←hwm];exact (show jmax=⟨m,by omega⟩ from fe hjm) ▸ hjmax⟩)
       ·have l6:i1.val < S.L1:=by
         by_contra hge;exact p8 (by simpa [a',show i1=⟨S.L1,by omega⟩ from fe (by dsimp only;omega)] using hi1)
        have r6:G.Adj t d:=by rw [←hwm];exact (show jmax=⟨m,by omega⟩ from fe hjm) ▸ hjmax
        have p9:IP G (S.L3+L2t+1) (fun i=>
         if h:i.val≤ S.L3 then S.s3 ⟨i.val,by omega⟩ else r4 ⟨i.val-S.L3-1,by omega⟩):=
         c2 S.hs3 p4
          (fun i j=>by dsimp only [r4];split_ifs;exact fun he=>hd3 _ (he ▸ htT);exact fun he=>S.hd23 _ _ he.symm)
          (fun i j=>by
           dsimp only [r4];split_ifs with hL
           ·exact ⟨fun ha=>absurd ((l5 ⟨i.val,by omega⟩).mp (by
             have:w ⟨i.val,by omega⟩=S.s3 i:=by simp only [w,show i.val≤ S.L3 by omega,↓reduceDIte]
             rw [this];exact ha.symm)) (by have:=i.isLt;dsimp only [m] at hjm ⊢;have:=S.hL3;have:=S.hL4;omega),fun h=>by omega⟩
           ·rw [G.adj_comm,S.ha23];dsimp only;have:=i.isLt;have:=j.isLt;have:=S.hL3;omega)
        exact False.elim (y3 n9 (Ol ⟨by omega,by have:=S.hL3;omega⟩)
         (by omega) (by have:=S.hL3;omega) le_rfl r9 _ ![d,t] n1 p9
         ⟨fun i j h=>by fin_cases i<;>fin_cases j<;>first|rfl|(simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at h;first|exact absurd (h ▸ htT) (hd4 _)),
          fun i j=>by fin_cases i<;>fin_cases j<;>simp [r6,r6.symm]⟩
         (by simp only [r9,dif_pos rfl,show ¬(S.L3+L2t+1≤ S.L3) by omega,↓reduceDIte,r4];rw [dif_pos (by omega)])
         (by dsimp only [r9];rw [dif_pos rfl];rfl)
         (fun i j hi hj=>by
          dsimp only [r9];rw [dif_neg (by omega)]
          split_ifs with h2'
          ·exact S.hd13 _ _
          ·dsimp only [r4];rw [dif_neg (by omega)];exact S.hd12 _ _)
         (fun i j hi hj=>by dsimp only [r9];rw [show j=⟨0,by decide⟩ from fe (by dsimp only;omega),dif_neg (by omega)];simp only [Fin.zero_eta,cons_val_zero];exact S.hd14 _ _)
         (fun i j hi hj=>by
          rw [show j=⟨0,by decide⟩ from fe (by dsimp only;omega)];simp only [Fin.zero_eta,cons_val_zero]
          split_ifs with h2'
          ·exact S.hd34 _ _
          ·dsimp only [r4];rw [dif_neg (by omega)];exact S.hd24 _ _)
         (fun i j hi hj=>by
          dsimp only [r9];rw [dif_neg (by omega)]
          split_ifs with h2'
          ·rw [S.ha13];dsimp only;omega
          ·dsimp only [r4];rw [dif_neg (by omega)];exact ⟨fun h=>absurd h (S.ha12 _ _),fun h=>by omega⟩)
         (fun i j hi hj=>by dsimp only [r9];have n5:j.val=0:=(by omega);rw [show j=⟨0,by decide⟩ from fe n5,dif_neg (by omega)];simp only [Fin.zero_eta,cons_val_zero,and_true];rw [S.ha14];dsimp only;have:=i.isLt;dsimp only [L1t] at hi;omega)
         (fun i j hi hj=>by
          rw [show j=⟨0,by decide⟩ from fe (by dsimp only;omega)];simp only [Fin.zero_eta,cons_val_zero]
          split_ifs with h2'
          ·have n5:j.val=0:=(by omega);dsimp only [d];rw [S.ha34];dsimp only;simp only [and_true];have:=S.hL3;have:=S.hL4;omega
          ·have n5:j.val=0:=(by omega);dsimp only [d,r4];rw [dif_neg (by omega),S.ha24];dsimp only;simp only [and_true];have:=S.hL4;omega))
      ·
       exact False.elim (hA.2.2 ⟨{
        L1:=L1t,L2:=jmin.val,L3:=m-jmax.val,
        hL1:=by omega,hL2:=by omega,hL3:=by omega,
        p1:=r9,
        p2:=fun i=>w ⟨i.val,by omega⟩,
        p3:=fun i=>w ⟨m-i.val,by omega⟩,
        hp1:=n1,
        hp2:=by simpa only [sub_zero,Nat.zero_add] using g0 (zero_le jmin.val) (by omega) (by omega),
        hp3:=by
         have h:=b6 (g0 (by omega:jmax.val≤ m) le_rfl (by omega))
         have heq:(fun i:Fin (m-jmax.val+1)=>w ⟨jmax.val+(m-jmax.val-i.val),by omega⟩)=fun i=>w ⟨m-i.val,by omega⟩:=funext fun i=>by congr 1;exact fe (by dsimp only;omega)
         rwa [heq] at h,
        hd12:=fun i j=>by dsimp only [r9];split_ifs;exact fun he=>g6 _ (he ▸ htT);exact g7 _ _,
        hd13:=fun i j=>by dsimp only [r9];split_ifs;exact fun he=>g6 _ (he ▸ htT);exact g7 _ _,
        hd23:=fun i j he=>by have:=z9 (l3.1 he);dsimp only at this;omega,
        ha12:=fun i j=>by
         dsimp only [r9];split_ifs with h1'
         ·rw [l5 ⟨j.val,by omega⟩];dsimp only;omega
         ·rw [l8];dsimp only;omega,
        ha13:=fun i j=>by
         dsimp only [r9];split_ifs with h1'
         ·rw [l5 ⟨m-j.val,by omega⟩];dsimp only;omega
         ·rw [l8];dsimp only;omega,
        ha23:=fun i j=>by rw [l3.2];dsimp only;omega}⟩)
  ·
   push Not at n4
   have m8:IP G (L1t+L2t) (fun i=>
    if h:i.val≤ L1t then r9 ⟨i.val,by omega⟩ else r4 ⟨L2t-(i.val-L1t),by omega⟩):=
    c3 n1 (b6 p4) (by simp [r9,r4])
     (fun i j hi hj=>by dsimp only [r9,r4];split_ifs;omega;omega;omega;exact S.hd12 _ _)
     (fun i j hi hj=>by dsimp only [r9,r4];split_ifs;omega;omega;omega;exact S.ha12 _ _)
   exact False.elim (hA.2.2 ⟨{
    L1:=L1t+L2t,L2:=S.L3,L3:=S.L4,
    hL1:=by omega,hL2:=S.hL3,hL3:=S.hL4,
    p1:=fun i=>if h:i.val≤ L1t then r9 ⟨i.val,by omega⟩ else r4 ⟨L2t-(i.val-L1t),by omega⟩,
    p2:=S.s3,p3:=S.s4,
    hp1:=m8,hp2:=S.hs3,hp3:=S.hs4,
    hd12:=fun i j=>by dsimp only [r9,r4];split_ifs;exact fun he=>hd3 _ (he ▸ htT);exact S.hd13 _ _;exact fun he=>hd3 _ (he ▸ htT);exact S.hd23 _ _,
    hd13:=fun i j=>by dsimp only [r9,r4];split_ifs;exact fun he=>hd4 _ (he ▸ htT);exact S.hd14 _ _;exact fun he=>hd4 _ (he ▸ htT);exact S.hd24 _ _,
    hd23:=S.hd34,
    ha12:=fun i j=>by
     dsimp only [r9,r4];split_ifs with h1' h2'
     ·exact ⟨fun ha=>absurd (by simpa [w,show j.val≤ S.L3 by omega] using ha) (n4 ⟨j.val,by omega⟩),fun h=>by omega⟩
     ·rw [S.ha13];dsimp only;omega
     ·exact ⟨fun ha=>absurd (by simpa [w,show j.val≤ S.L3 by omega] using ha) (n4 ⟨j.val,by omega⟩),fun h=>by omega⟩
     ·rw [S.ha23];dsimp only;omega,
    ha13:=fun i j=>by
     dsimp only [r9,r4];split_ifs with h1' h2'
     ·exact ⟨fun ha=>absurd (by
       have:w ⟨m-j.val,by omega⟩=S.s4 j:=by simp only [w,show ¬(m-j.val≤ S.L3) by omega,↓reduceDIte];congr 1;exact fe (by dsimp only;omega)
       rw [this];exact ha) (n4 ⟨m-j.val,by omega⟩),fun h=>by omega⟩
     ·rw [S.ha14];dsimp only;omega
     ·exact ⟨fun ha=>absurd (by
       have:w ⟨m-j.val,by omega⟩=S.s4 j:=by simp only [w,show ¬(m-j.val≤ S.L3) by omega,↓reduceDIte];congr 1;exact fe (by dsimp only;omega)
       rw [this];exact ha) (n4 ⟨m-j.val,by omega⟩),fun h=>by omega⟩
     ·rw [S.ha24];dsimp only;omega,
    ha23:=S.ha34}⟩)
 by_contra m9;push Not at m9
 let r3:Finset V:={a',c,d}
 have g4:∃ α∈r3,∃ β∈r3,α≠β∧(∃ x∈T,¬G.Adj α x)∧(∃ y∈T,¬G.Adj β y):=by
  by_cases h1:IC G T a'
  ·have hnc:¬IC G T c:=m9.1 h1
   have r7:¬IC G T d:=m9.2.1 h1
   unfold IC at hnc r7;push Not at hnc r7
   exact ⟨c,by simp [r3],d,by simp [r3],G.ne_of_adj hcd,hnc,r7⟩
  ·by_cases h2:IC G T c
   ·have r7:¬IC G T d:=m9.2.2 h2
    unfold IC at h1 r7;push Not at h1 r7
    exact ⟨a',by simp [r3],d,by simp [r3],G.ne_of_adj p0,h1,r7⟩
   ·unfold IC at h1 h2;push Not at h1 h2
    exact ⟨a',by simp [r3],c,by simp [r3],G.ne_of_adj n8,h1,h2⟩
 obtain ⟨α,hαt,β,hβt,hαβ,⟨x0,hx0,hαx0⟩,⟨y0,hy0,hβy0⟩⟩:=g4
 have hαβ_adj:G.Adj α β:=by
  simp only [r3,Finset.mem_insert,Finset.mem_singleton] at hαt hβt
  rcases hαt with rfl|rfl|rfl<;>rcases hβt with rfl|rfl|rfl <;>
   first|exact absurd rfl hαβ|exact n8|exact n8.symm|exact p0|exact p0.symm|exact hcd|exact hcd.symm
 have h9:∀ z∈r3,¬G.Adj b z:=fun z hz=>by
  simp only [r3,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  ·rw [←S.hb0];exact fun h=>S.ha12 _ _ h.symm
  ·rw [←S.hb0,S.ha23];have:=S.hL3;dsimp only;omega
  ·rw [←S.hb0,S.ha24];have:=S.hL4;dsimp only;omega
 have m4:∀ z∈r3,z≠b:=fun z hz=>by
  simp only [r3,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  ·rw [←S.hb0];exact S.hd12 _ _
  ·rw [←S.hb0];exact (S.hd23 _ _).symm
  ·rw [←S.hb0];exact (S.hd24 _ _).symm
 have g1:∀ z∈r3,z∉T:=fun z hz=>by
  simp only [r3,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl;exact hd1 _;exact hd3 _;exact hd4 _
 have f9:∀ t∈T,¬G.Adj α t→G.Adj β t:=fun t ht hna=>by
  have:=g5 t ht
  simp only [r3,Finset.mem_insert,Finset.mem_singleton] at hαt hβt
  rcases hαt with rfl|rfl|rfl<;>rcases hβt with rfl|rfl|rfl <;>
   first|exact absurd rfl hαβ|(rcases this with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩<;>first|exact absurd h1.symm hna|exact absurd h2.symm hna|exact h1.symm|exact h2.symm)
 have f8:∀ t∈T,¬G.Adj β t→G.Adj α t:=fun t ht hna=>by
  have:=g5 t ht
  simp only [r3,Finset.mem_insert,Finset.mem_singleton] at hαt hβt
  rcases hαt with rfl|rfl|rfl<;>rcases hβt with rfl|rfl|rfl <;>
   first|exact absurd rfl hαβ|(rcases this with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩<;>first|exact absurd h1.symm hna|exact absurd h2.symm hna|exact h1.symm|exact h2.symm)
 obtain ⟨M,R,hRT,hR,hR0,hRM,hnoA,p6⟩:=q3
  (G:=Gᶜ) (D:=(T:Set V))
  (A:={t|t∈T∧¬G.Adj α t}) (B:={t|t∈T∧¬G.Adj β t})
  (fun _ h=>h.1) (fun _ h=>h.1)
  ⟨x0,⟨hx0,hαx0⟩,y0,⟨hy0,hβy0⟩,hTcc x0 hx0 y0 hy0⟩
 have hM1:1≤ M:=by
  by_contra h0;push Not at h0
  have heq:R ⟨0,by omega⟩=R ⟨M,by omega⟩:=ca R (fe (by dsimp only;omega))
  exact hRM.2 (heq ▸ f9 _ hR0.1 hR0.2)
 exact v8 hA hM1 R hR α b β (m4 α hαt) hαβ (m4 β hβt).symm
  (fun i he=>g1 α hαt (he ▸ hRT i))
  (fun i he=>c8 hbC (he ▸ hRT i))
  (fun i he=>g1 β hβt (he ▸ hRT i))
  (fun h=>h9 α hαt h.symm) (h9 β hβt) hαβ_adj
  (fun i=>hbC _ (hRT i)) hR0.2
  (fun i hi=>by by_contra hna;exact hnoA i hi ⟨hRT i,hna⟩)
  hRM.2 (fun i hi=>by by_contra hna;exact p6 i hi ⟨hRT i,hna⟩)
private theorem y9 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) (H:IH G) {L:ℕ} (P:Fin (L+1)→V) (T:Finset V)
 (hP:IP G L P) (_hTne:T.Nonempty) (hTcc:y7 G T)
 (hHP_disj:∀ i j,H.f i≠P j)
 (hHT_disj:∀ i,H.f i∉T) (hPT_disj:∀ j,P j∉T)
 {a b c d:Fin H.len}
 (hab:G.Adj (H.f a) (H.f b)) (hcd:G.Adj (H.f c) (H.f d))
 (hne_ac:a≠c) (hne_ad:a≠d) (hne_bc:b≠c) (hne_bd:b≠d)
 (hHP_adj:∀ i j,G.Adj (H.f i) (P j)↔(i=a∨i=b)∧j.val=0)
 (hcC:IC G T (H.f c)) (hdC:IC G T (H.f d))
 (hyC:IC G T (P ⟨L,x6 L⟩)) :
 IC G T (H.f a)∨IC G T (H.f b):=by
 have n7:IsBerge G:=y4 hA
 let H1:=w7 H b
 have l3:H1.f ⟨0,by dsimp only [H1,w7];have:=H.hlen;omega⟩=H.f b:=by
  dsimp only [H1,w7];congr 1;exact fe (by simpa using x4 b.isLt)
 have f9:∃ (Hr:IH G) (c' d':Fin Hr.len),
  Hr.len=H.len∧
  Hr.f ⟨0,by have:=Hr.hlen;omega⟩=H.f a∧
  Hr.f ⟨Hr.len-1,by have:=Hr.hlen;omega⟩=H.f b∧
  ((Hr.f c'=H.f c∧Hr.f d'=H.f d)∨(Hr.f c'=H.f d∧Hr.f d'=H.f c))∧
  1≤ c'.val∧c'.val+1=d'.val∧d'.val≤ Hr.len-2∧
  (∀ i:Fin Hr.len,∃ i0:Fin H.len,Hr.f i=H.f i0):=by
  let ka:=(a.val+H.len-b.val) % H.len
  have l9:ka < H.len:=mod_lt _ (by have:=H.hlen;omega)
  have l1:H1.f ⟨ka,l9⟩=H.f a:=by
   dsimp only [H1,w7,ka];congr 1;exact fe (by
    dsimp only;rw [add_mod,mod_mod,←add_mod,show b.val+(a.val+H.len-b.val)=a.val+H.len by have:=b.isLt;omega,
     add_mod_right,x4 a.isLt])
  have h9:=(H1.hadj ⟨0,by dsimp only [H1,w7];have:=H.hlen;omega⟩ ⟨ka,l9⟩
   (fun h=>absurd (by rw [←l3,←l1,h]) (G.ne_of_adj hab).symm)).mp (by rw [l3,l1];exact hab.symm)
  have l4:ka=1∨ka=H.len-1:=by unfold CA at h9;dsimp only [H1,w7] at h9;omega
  rcases l4 with hka1|hkaL
  ·
   let Hr:=w7 H a
   have ha0:Hr.f ⟨0,by dsimp only [Hr,w7];have:=H.hlen;omega⟩=H.f a:=by
    dsimp only [Hr,w7];congr 1;exact fe (by simpa using x4 a.isLt)
   have hbL:Hr.f ⟨H.len-1,by dsimp only [Hr,w7];have:=H.hlen;omega⟩=H.f b:=by
    dsimp only [Hr,w7];congr 1;exact fe (by
     have n8:a.val=(b.val+1) % H.len:=by
      dsimp only [ka] at hka1
      have ha:=a.isLt;have hb:=b.isLt
      have l6:a.val≠b.val:=fun h=>G.ne_of_adj hab (ca H.f (fe h))
      by_cases hlt:b.val+1 < H.len
      ·rw [x4 hlt];by_cases hle:b.val≤ a.val
       ·rw [show a.val+H.len-b.val=(a.val-b.val)+H.len by omega,add_mod_right,x4 (by omega)] at hka1;omega
       ·rw [x4 (by omega)] at hka1;omega
      ·rw [show b.val+1=H.len by omega,mod_self]
       by_cases hle:b.val≤ a.val
       ·rw [show a.val+H.len-b.val=(a.val-b.val)+H.len by omega,add_mod_right,x4 (by omega)] at hka1;omega
       ·rw [x4 (by omega)] at hka1;omega
     dsimp only
     rw [n8,add_mod,mod_mod,←add_mod,show b.val+1+(H.len-1)=b.val+H.len by have:=H.hlen;omega,
      add_mod_right,x4 b.isLt])
   let c1:Fin H.len:=⟨(c.val+H.len-a.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩
   let d1:Fin H.len:=⟨(d.val+H.len-a.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩
   have hc1:Hr.f c1=H.f c:=by
    dsimp only [Hr,w7,c1];congr 1;exact fe (by
     dsimp only;rw [add_mod,mod_mod,←add_mod,show a.val+(c.val+H.len-a.val)=c.val+H.len by have:=a.isLt;omega,
      add_mod_right,x4 c.isLt])
   have hd1:Hr.f d1=H.f d:=by
    dsimp only [Hr,w7,d1];congr 1;exact fe (by
     dsimp only;rw [add_mod,mod_mod,←add_mod,show a.val+(d.val+H.len-a.val)=d.val+H.len by have:=a.isLt;omega,
      add_mod_right,x4 d.isLt])
   have m7:1≤ c1.val∧c1.val≤ H.len-2:=by
    have h1:c1.val≠0:=fun h=>hne_ac (H.hinj (by rw [←ha0,←hc1];congr 1;exact fe h.symm))
    have h2:c1.val≠H.len-1:=fun h=>hne_bc (H.hinj (by rw [←hbL,←hc1];congr 1;exact fe h.symm))
    have:=c1.isLt;omega
   have n2:1≤ d1.val∧d1.val≤ H.len-2:=by
    have h1:d1.val≠0:=fun h=>hne_ad (H.hinj (by rw [←ha0,←hd1];congr 1;exact fe h.symm))
    have h2:d1.val≠H.len-1:=fun h=>hne_bd (H.hinj (by rw [←hbL,←hd1];congr 1;exact fe h.symm))
    have:=d1.isLt;omega
   have g1:=(Hr.hadj c1 d1 (fun h=>G.ne_of_adj hcd (by rw [←hc1,←hd1,h]))).mp (by rw [hc1,hd1];exact hcd)
   have g0:c1.val+1=d1.val∨d1.val+1=c1.val:=by unfold CA at g1;omega
   rcases g0 with hs|hs
   ·exact ⟨Hr,c1,d1,rfl,ha0,hbL,Ol ⟨hc1,hd1⟩,m7.1,hs,n2.2,fun i=>⟨_,rfl⟩⟩
   ·exact ⟨Hr,d1,c1,rfl,ha0,hbL,u9 ⟨hd1,hc1⟩,n2.1,hs,m7.2,fun i=>⟨_,rfl⟩⟩
  ·
   let Hr0:=w7 H a
   have p5:Hr0.f ⟨0,by dsimp only [Hr0,w7];have:=H.hlen;omega⟩=H.f a:=by
    dsimp only [Hr0,w7];congr 1;exact fe (by simpa using x4 a.isLt)
   let Hr:IH G:={
    len:=H.len,hlen:=H.hlen,
    f:=fun i=>Hr0.f ⟨(H.len-i.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩,
    hinj:=fun i j h=>by
     have hv:=z9 (Hr0.hinj h);dsimp only at hv
     have hi:=i.isLt;have hj:=j.isLt
     by_cases hi0:i.val=0<;>by_cases hj0:j.val=0
     ·exact fe (by omega)
     ·rw [hi0,sub_zero,mod_self,x4 (by omega)] at hv;omega
     ·rw [hj0,sub_zero,mod_self,x4 (by omega)] at hv;omega
     ·rw [x4 (by omega),x4 (by omega)] at hv;exact fe (by omega),
    hadj:=fun i j hij=>by
     have hne:(⟨(H.len-i.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:Fin H.len) ≠
      ⟨(H.len-j.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:=fun h=>by
      have hv:=z9 h;dsimp only at hv
      have hi:=i.isLt;have hj:=j.isLt
      by_cases hi0:i.val=0<;>by_cases hj0:j.val=0
      ·exact hij (fe (by omega))
      ·rw [hi0,sub_zero,mod_self,x4 (by omega)] at hv;omega
      ·rw [hj0,sub_zero,mod_self,x4 (by omega)] at hv;omega
      ·rw [x4 (by omega),x4 (by omega)] at hv;exact hij (fe (by omega))
     have g2:=Hr0.hadj ⟨(H.len-i.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩ ⟨(H.len-j.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩ hne
     rw [g2];unfold CA;dsimp only [Hr0,w7]
     have hi:=i.isLt;have hj:=j.isLt;have:=H.hlen
     by_cases hi0:i.val=0<;>by_cases hj0:j.val=0
     ·exact absurd (fe (by omega)) hij
     ·rw [hi0,sub_zero,mod_self,x4 (by omega)];omega
     ·rw [hj0,sub_zero,mod_self,x4 (by omega)];omega
     ·rw [x4 (by omega),x4 (by omega)];omega}
   have hb1:Hr.f ⟨H.len-1,by dsimp only [Hr];have:=H.hlen;omega⟩=H.f b:=by
    dsimp only [Hr,Hr0,w7];congr 1;exact fe (by
     have m8:1 < H.len:=by have:=H.hlen;omega
     have n5:b.val=(a.val+1) % H.len:=by
      dsimp only [ka] at hkaL
      have ha:=a.isLt;have hb:=b.isLt
      have l6:a.val≠b.val:=fun h=>G.ne_of_adj hab (ca H.f (fe h))
      by_cases hlt:a.val+1 < H.len
      ·rw [x4 hlt]
       by_cases hle:b.val≤ a.val
       ·rw [show a.val+H.len-b.val=(a.val-b.val)+H.len by omega,add_mod_right,x4 (by omega)] at hkaL;omega
       ·rw [x4 (by omega)] at hkaL;omega
      ·rw [show a.val+1=H.len by omega,mod_self]
       by_cases hle:b.val≤ a.val
       ·rw [show a.val+H.len-b.val=(a.val-b.val)+H.len by omega,add_mod_right,x4 (by omega)] at hkaL;omega
       ·rw [x4 (by omega)] at hkaL;omega
     have:(a.val+(H.len-(H.len-1)) % H.len) % H.len=(a.val+1) % H.len:=by rw [show H.len-(H.len-1)=1 by have:=H.hlen;omega,x4 m8]
     exact this.trans n5.symm)
   have ha0:Hr.f ⟨0,by dsimp only [Hr];have:=H.hlen;omega⟩=H.f a:=by
    dsimp only [Hr];convert p5 using 2;exact fe (by dsimp only;simp)
   let c1:Fin H.len:=⟨(a.val+H.len-c.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩
   let d1:Fin H.len:=⟨(a.val+H.len-d.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩
   have g5:∀ x:Fin H.len,Hr.f ⟨(a.val+H.len-x.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩=H.f x:=fun x=>by
    dsimp only [Hr,Hr0,w7];congr 1;apply fe;dsimp only
    have ha:=a.isLt;have hx:=x.isLt
    by_cases h0:x.val=a.val
    ·rw [h0,show a.val+H.len-a.val=H.len by omega,mod_self,sub_zero,mod_self,
      show a.val+0=a.val by omega,x4 ha]
    ·by_cases hlt:x.val < a.val
     ·rw [show a.val+H.len-x.val=(a.val-x.val)+H.len by omega,add_mod_right,
       x4 (by omega:a.val-x.val < H.len),
       x4 (by omega:H.len-(a.val-x.val) < H.len),
       show a.val+(H.len-(a.val-x.val))=x.val+H.len by omega,add_mod_right,x4 hx]
     ·rw [x4 (by omega:a.val+H.len-x.val < H.len),
       x4 (by omega:H.len-(a.val+H.len-x.val) < H.len),
       show a.val+(H.len-(a.val+H.len-x.val))=x.val by omega,x4 hx]
   have hc1:Hr.f c1=H.f c:=g5 c
   have hd1:Hr.f d1=H.f d:=g5 d
   have m7:1≤ c1.val∧c1.val≤ H.len-2:=by
    have h1:c1.val≠0:=fun h=>hne_ac (H.hinj (by rw [←ha0,←hc1];congr 1;exact fe h.symm))
    have h2:c1.val≠H.len-1:=fun h=>hne_bc (H.hinj (by rw [←hb1,←hc1];congr 1;exact fe h.symm))
    have:=c1.isLt;omega
   have n2:1≤ d1.val∧d1.val≤ H.len-2:=by
    have h1:d1.val≠0:=fun h=>hne_ad (H.hinj (by rw [←ha0,←hd1];congr 1;exact fe h.symm))
    have h2:d1.val≠H.len-1:=fun h=>hne_bd (H.hinj (by rw [←hb1,←hd1];congr 1;exact fe h.symm))
    have:=d1.isLt;omega
   have g1:=(Hr.hadj c1 d1 (fun h=>G.ne_of_adj hcd (by rw [←hc1,←hd1,h]))).mp (by rw [hc1,hd1];exact hcd)
   have g0:c1.val+1=d1.val∨d1.val+1=c1.val:=by unfold CA at g1;omega
   rcases g0 with hs|hs
   ·exact ⟨Hr,c1,d1,rfl,ha0,hb1,Ol ⟨hc1,hd1⟩,m7.1,hs,n2.2,fun i=>⟨_,rfl⟩⟩
   ·exact ⟨Hr,d1,c1,rfl,ha0,hb1,u9 ⟨hd1,hc1⟩,n2.1,hs,m7.2,fun i=>⟨_,rfl⟩⟩
 obtain ⟨Hr,c',d',hlen_eq,hfa,hfb,hcd_or,hc1,hcd_s,hd2,p6⟩:=f9
 have g4:∀ (c0 d0:Fin H.len),
  G.Adj (H.f c0) (H.f d0)→c0≠a→d0≠a→c0≠b→d0≠b→
  IC G T (H.f c0)→IC G T (H.f d0)→
  Hr.f c'=H.f c0→Hr.f d'=H.f d0→
  IC G T (H.f a)∨IC G T (H.f b):=by
  intro c0 d0 hcd0 hca0 hda0 hcb0 hdb0 hcC0 hdC0 hfc hfd
  let p1:Fin (c'.val+1)→V:=fun i=>Hr.f ⟨i.val,by omega⟩
  let p2:Fin (Hr.len-1-d'.val+1)→V:=fun i=>Hr.f ⟨Hr.len-1-i.val,by omega⟩
  have hp1:IP G c'.val p1:=by simpa only [sub_zero,Nat.zero_add] using d9 Hr (zero_le _) (by have:=Hr.hlen;omega) (by have:=Hr.hlen;omega)
  have hp2:IP G (Hr.len-1-d'.val) p2:=
   by
   have h:=b6 (d9 Hr (by omega:d'.val≤ Hr.len-1) (by omega) (by omega))
   have heq:(fun i:Fin (Hr.len-1-d'.val+1)=>Hr.f ⟨d'.val+(Hr.len-1-d'.val-i.val),by omega⟩)=p2:=funext fun i=>by dsimp only [p2];congr 1;exact fe (by dsimp only;omega)
   rwa [heq] at h
  have n0:p1 (mk 0)=H.f a:=hfa
  have m6:p2 (mk 0)=H.f b:=hfb
  have n1:∀ i j,G.Adj (Hr.f i) (P j)↔(i.val=0∨i.val=Hr.len-1)∧j.val=0:=fun i j=>by
   obtain ⟨i0,hi0⟩:=p6 i
   rw [hi0,hHP_adj]
   have h0:i0=a↔i.val=0:=by rw [←H.hinj.eq_iff,←hi0,←hfa,Hr.hinj.eq_iff];simp [Fin.ext_iff]
   have hL:i0=b↔i.val=Hr.len-1:=by rw [←H.hinj.eq_iff,←hi0,←hfb,Hr.hinj.eq_iff];simp [Fin.ext_iff]
   rw [h0,hL]
  have g3:∀ i j,Hr.f i≠P j:=fun i j=>by obtain ⟨i0,hi0⟩:=p6 i;rw [hi0];exact hHP_disj i0 j
  have g8:∀ i,Hr.f i∉T:=fun i=>by obtain ⟨i0,hi0⟩:=p6 i;rw [hi0];exact hHT_disj i0
  have f8:∀ {A B:ℕ} (q1:Fin (A+1)→V) (q2:Fin (B+1)→V) (end1 end2:V),
   IP G A q1→IP G B q2→
   q1 ⟨0,by omega⟩=end1→q2 ⟨0,by omega⟩=end2→
   (∀ i,q1 i∉T)→(∀ j,q2 j∉T)→
   (∀ i j,q1 i≠q2 j)→(∀ i j,q1 i≠P j)→(∀ i j,q2 i≠P j)→
   (∀ i j,G.Adj (q1 i) (q2 j)↔i.val=0∧j.val=0∨i.val=A∧j.val=B)→
   (∀ i j,G.Adj (q1 i) (P j)↔i.val=0∧j.val=0)→
   (∀ i j,G.Adj (q2 i) (P j)↔i.val=0∧j.val=0)→
   IC G T (q1 ⟨A,by omega⟩)→IC G T (q2 ⟨B,by omega⟩)→
   1≤ A→1≤ B→
   ∀ t∈T,¬G.Adj t end1→G.Adj t end2∧G.Adj t (P ⟨0,by omega⟩):=by
   intro A B q1 q2 end1 end2 hq1 hq2 hq10 hq20 h1T h2T hd12 hd1P hd2P ha12 ha1P ha2P h1C h2C hA1 hB1 t ht ht1
   obtain ⟨iu,hiu,l8⟩:=w5 (fun z=>G.Adj t z) q1 ⟨⟨A,by omega⟩,(h1C t ht).symm⟩
   obtain ⟨ju,hju,l5⟩:=w5 (fun z=>G.Adj t z) q2 ⟨⟨B,by omega⟩,(h2C t ht).symm⟩
   obtain ⟨ku,hku,m1⟩:=w5 (fun z=>G.Adj t z) P ⟨⟨L,by omega⟩,(hyC t ht).symm⟩
   have g7:0 < iu.val:=by by_contra h0;exact ht1 (by rw [←hq10];exact (show iu=⟨0,by omega⟩ from fe (by dsimp only;omega)) ▸ hiu)
   by_cases m3:iu.val=A∧ju.val=B
   ·exact False.elim (hA.2.2 ⟨{
     L1:=A,L2:=B,L3:=ku.val+1,hL1:=hA1,hL2:=hB1,hL3:=by omega,
     p1:=q1,p2:=q2,p3:=fun i=>if h:i.val=ku.val+1 then t else P ⟨i.val,by omega⟩,
     hp1:=hq1,hp2:=hq2,
     hp3:=b9 (show IP G ku.val (fun i=>P ⟨i.val,by omega⟩) from ⟨fun a b h=>fe (by have hv:=ca Fin.val (hP.1 h);dsimp only at hv;exact hv),fun a b=>hP.2 _ _⟩) t
      (fun i he=>hPT_disj _ (he.symm ▸ ht)) hku.symm
      (fun i hi ha=>m1 ⟨i.val,by omega⟩ hi ha.symm),
     hd12:=hd12,
     hd13:=fun i j=>by split_ifs;exact fun he=>h1T _ (he.symm ▸ ht);exact hd1P _ _,
     hd23:=fun i j=>by split_ifs;exact fun he=>h2T _ (he.symm ▸ ht);exact hd2P _ _,
     ha12:=ha12,
     ha13:=fun i j=>by
      split_ifs with h1'
      ·exact ⟨fun ha=>by by_contra hne;exact l8 ⟨i.val,by omega⟩ (by have:=i.isLt;have:=m3.1;dsimp only;omega) ha.symm,fun h=>by rw [show i=iu from fe (by omega)];exact hiu.symm⟩
      ·rw [ha1P];dsimp only;omega,
     ha23:=fun i j=>by
      split_ifs with h1'
      ·exact ⟨fun ha=>by by_contra hne;exact l5 ⟨i.val,by omega⟩ (by have:=i.isLt;have:=m3.2;dsimp only;omega) ha.symm,fun h=>by rw [show i=ju from fe (by omega)];exact hju.symm⟩
      ·rw [ha2P];dsimp only;omega}⟩)
   ·have n6:∀ (h2:(ju.val≠0)∨(ku.val≠0)),False:=fun h2=>
     y3 n7
      (h2.elim (fun hj=>Ol ⟨by omega,by omega⟩) (fun hk=>u9 (Ol ⟨by omega,by omega⟩)))
      (by omega) (by omega) (by omega)
      (fun i:Fin (iu.val+1+1)=>if h:i.val=iu.val+1 then t else q1 ⟨i.val,by omega⟩)
      (fun i:Fin (ju.val+1+1)=>if h:i.val=ju.val+1 then t else q2 ⟨i.val,by omega⟩)
      (fun i:Fin (ku.val+1+1)=>if h:i.val=ku.val+1 then t else P ⟨i.val,by omega⟩)
      (b9 (show IP G iu.val (fun i=>q1 ⟨i.val,by omega⟩) from ⟨fun a b h=>fe (by have hv:=ca Fin.val (hq1.1 h);dsimp only at hv;exact hv),fun a b=>hq1.2 _ _⟩) t
       (fun i he=>h1T _ (he.symm ▸ ht)) hiu.symm
       (fun i hi ha=>l8 ⟨i.val,by omega⟩ hi ha.symm))
      (b9 (show IP G ju.val (fun i=>q2 ⟨i.val,by omega⟩) from ⟨fun a b h=>fe (by have hv:=ca Fin.val (hq2.1 h);dsimp only at hv;exact hv),fun a b=>hq2.2 _ _⟩) t
       (fun i he=>h2T _ (he.symm ▸ ht)) hju.symm
       (fun i hi ha=>l5 ⟨i.val,by omega⟩ hi ha.symm))
      (b9 (show IP G ku.val (fun i=>P ⟨i.val,by omega⟩) from ⟨fun a b h=>fe (by have hv:=ca Fin.val (hP.1 h);dsimp only at hv;exact hv),fun a b=>hP.2 _ _⟩) t
       (fun i he=>hPT_disj _ (he.symm ▸ ht)) hku.symm
       (fun i hi ha=>m1 ⟨i.val,by omega⟩ hi ha.symm))
      (by simp) (by simp)
      (fun i j hi hj=>by split_ifs;omega;omega;omega;exact hd12 _ _)
      (fun i j hi hj=>by split_ifs;omega;omega;omega;exact hd1P _ _)
      (fun i j hi hj=>by split_ifs;omega;omega;omega;exact hd2P _ _)
      (fun i j hi hj=>by split_ifs;omega;omega;omega;rw [ha12];dsimp only;omega)
      (fun i j hi hj=>by split_ifs;omega;omega;omega;rw [ha1P])
      (fun i j hi hj=>by split_ifs;omega;omega;omega;rw [ha2P])
    exact ⟨by by_contra r2;exact n6 (Or.inl (fun h0=>r2 (by rw [←hq20];exact (show ju=⟨0,by omega⟩ from fe h0) ▸ hju))),
     by by_contra hnp;exact n6 (u9 (fun h0=>hnp ((show ku=⟨0,by omega⟩ from fe h0) ▸ hku)))⟩
  have g6:=f8 p1 p2 (H.f a) (H.f b) hp1 hp2 hfa hfb (fun i=>g8 _) (fun j=>g8 _)
   (fun i j he=>by have:=z9 (Hr.hinj he);dsimp only [p1,p2] at this;omega)
   (fun i j=>g3 _ _) (fun i j=>g3 _ _)
   (fun i j=>by rw [Hr.hadj _ _ (fun h=>by have:=z9 h;dsimp only at this;omega)];unfold CA;dsimp only;omega)
   (fun i j=>by rw [n1];dsimp only;omega) (fun i j=>by rw [n1];dsimp only;omega)
   (by dsimp only [p1];exact (show Hr.f ⟨c'.val,by omega⟩=H.f c0 by rw [←hfc]) ▸ hcC0) (by dsimp only [p2];exact (show Hr.f ⟨Hr.len-1-(Hr.len-1-d'.val),by omega⟩=H.f d0 by rw [←hfd];congr 1;exact fe (by dsimp only;omega)) ▸ hdC0) (by omega) (by omega)
  by_contra n3;push Not at n3
  obtain ⟨hna,r2⟩:=n3
  unfold IC at hna r2;push Not at hna r2
  obtain ⟨u0,hu0,p0⟩:=hna
  obtain ⟨v0,hv0,n4⟩:=r2
  obtain ⟨M,R,hRT,hR,hR0,hRM,hnoA,n9⟩:=q3
   (G:=Gᶜ) (D:=(T:Set V))
   (A:={t|t∈T∧¬G.Adj (H.f a) t}) (B:={t|t∈T∧¬G.Adj (H.f b) t})
   (fun _ h=>h.1) (fun _ h=>h.1)
   ⟨u0,⟨hu0,p0⟩,v0,⟨hv0,n4⟩,hTcc u0 hu0 v0 hv0⟩
  have hM1:1≤ M:=by
   by_contra h0;push Not at h0
   have heq:R ⟨0,by omega⟩=R ⟨M,by omega⟩:=ca R (fe (by dsimp only;omega))
   exact hRM.2 (heq ▸ (g6 _ hR0.1 (fun h=>hR0.2 h.symm)).1.symm)
  have g9:∀ w:V,w∈({P ⟨L,x6 L⟩,H.f c0,H.f d0}:Finset V)→
   ¬G.Adj (H.f a) w→¬G.Adj (H.f b) w→False:=fun w hw haw hbw=>by
   have p9:IC G T w:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl;exact hyC;exact hcC0;exact hdC0
   have p8:w∉T:=c8 p9
   have p7:w≠H.f a:=fun h=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl;exact hHP_disj a _ h.symm;exact hca0 (H.hinj h);exact hda0 (H.hinj h)
   have r3:w≠H.f b:=fun h=>by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl|rfl;exact hHP_disj b _ h.symm;exact hcb0 (H.hinj h);exact hdb0 (H.hinj h)
   exact v8 hA hM1 R hR (H.f a) w (H.f b) p7.symm (G.ne_of_adj hab) r3
    (fun i he=>hHT_disj a (he ▸ hRT i)) (fun i he=>p8 (he ▸ hRT i)) (fun i he=>hHT_disj b (he ▸ hRT i))
    haw (fun h=>hbw h.symm) hab (fun i=>p9 _ (hRT i)) hR0.2
    (fun i hi=>by by_contra hna';exact hnoA i hi ⟨hRT i,hna'⟩)
    hRM.2 (fun i hi=>by by_contra hnb';exact n9 i hi ⟨hRT i,hnb'⟩)
  have hL0:L=0:=by
   by_contra p4
   exact g9 (P ⟨L,x6 L⟩) (by simp)
    (fun h=>by have:=(hHP_adj a ⟨L,x6 L⟩).mp h;dsimp only at this;omega)
    (fun h=>by have:=(hHP_adj b ⟨L,x6 L⟩).mp h;dsimp only at this;omega)
  have l2:¬G.Adj (H.f b) (H.f c0):=fun h=>by
   have:=(Hr.hadj ⟨Hr.len-1,by have:=Hr.hlen;omega⟩ c' (fun he=>by have:=z9 he;dsimp only at this;omega)).mp (by rwa [hfb,hfc])
   unfold CA at this;dsimp only at this;omega
  have l0:¬G.Adj (H.f a) (H.f d0):=fun h=>by
   have:=(Hr.hadj ⟨0,by have:=Hr.hlen;omega⟩ d' (fun he=>by have:=z9 he;dsimp only at this;omega)).mp (by rwa [hfa,hfd])
   unfold CA at this;dsimp only at this;omega
  have m5:G.Adj (H.f a) (H.f c0):=by
   by_contra hna';exact g9 (H.f c0) (by simp) hna' l2
  have m4:G.Adj (H.f b) (H.f d0):=by
   by_contra hnb';exact g9 (H.f d0) (by simp) l0 hnb'
  have m2:P ⟨L,x6 L⟩=P ⟨0,by omega⟩:=by congr 1;exact fe hL0
  have hay:G.Adj (H.f a) (P ⟨L,x6 L⟩):=by rw [m2,hHP_adj];exact ⟨Or.inl rfl,rfl⟩
  have hby:G.Adj (H.f b) (P ⟨L,x6 L⟩):=by rw [m2,hHP_adj];exact ⟨Or.inr rfl,rfl⟩
  have l7:¬G.Adj (H.f c0) (P ⟨L,x6 L⟩):=by rw [m2,hHP_adj];rintro ⟨h|h,_⟩;exact hca0 h;exact hcb0 h
  have m0:¬G.Adj (H.f d0) (P ⟨L,x6 L⟩):=by rw [m2,hHP_adj];rintro ⟨h|h,_⟩;exact hda0 h;exact hdb0 h
  have m9:Injective ![H.f a,H.f b,H.f c0,H.f d0,P ⟨L,x6 L⟩]:=fun i j hij=>by
   fin_cases i<;>fin_cases j<;>simp only [Fin.isValue,Fin.zero_eta,Fin.mk_one,cons_val_zero,Matrix.cons_val_one] at hij
   all_goals first
    | rfl|exact absurd hij (G.ne_of_adj hab)|exact absurd hij.symm (G.ne_of_adj hab)
    | exact absurd (H.hinj hij).symm hca0|exact absurd (H.hinj hij) hca0
    | exact absurd (H.hinj hij).symm hda0|exact absurd (H.hinj hij) hda0
    | exact absurd (H.hinj hij).symm hcb0|exact absurd (H.hinj hij) hcb0
    | exact absurd (H.hinj hij).symm hdb0|exact absurd (H.hinj hij) hdb0
    | exact absurd (H.hinj hij) (G.ne_of_adj hcd0)|exact absurd (H.hinj hij).symm (G.ne_of_adj hcd0)
    | exact absurd (H.hinj hij) (by intro he;exact G.ne_of_adj hcd0 (ca H.f he))
    | exact absurd (H.hinj hij).symm (by intro he;exact G.ne_of_adj hcd0 (ca H.f he))
    | exact absurd hij (hHP_disj _ _)|exact absurd hij.symm (hHP_disj _ _)
  exact k4 hA hM1 R hR (H.f a) (H.f b) (H.f c0) (H.f d0) (P ⟨L,x6 L⟩) m9
   (fun i he=>hHT_disj a (he ▸ hRT i)) (fun i he=>hHT_disj b (he ▸ hRT i))
   (fun i he=>hHT_disj c0 (he ▸ hRT i)) (fun i he=>hHT_disj d0 (he ▸ hRT i))
   (fun i he=>hPT_disj _ (he ▸ hRT i))
   hab m5 hay m4 hby hcd0 l0 l2 l7 m0
   (fun i=>hcC0 _ (hRT i)) (fun i=>hdC0 _ (hRT i)) (fun i=>hyC _ (hRT i))
   hR0.2 (fun i hi=>by by_contra hna';exact hnoA i hi ⟨hRT i,hna'⟩)
   hRM.2 (fun i hi=>by by_contra hnb';exact n9 i hi ⟨hRT i,hnb'⟩)
 rcases hcd_or with ⟨hfc,hfd⟩|⟨hfc,hfd⟩
 ·exact g4 c d hcd hne_ac.symm hne_ad.symm hne_bc.symm hne_bd.symm hcC hdC hfc hfd
 ·exact g4 d c hcd.symm hne_ad.symm hne_ac.symm hne_bd.symm hne_bc.symm hdC hcC hfc hfd
private theorem z2 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) :
 ∀ (sz:ℕ) (H:IH G) {L:ℕ} (P:Fin (L+1)→V) (T:Finset V),
  (Finset.univ.image H.f∪Finset.univ.image P).card=sz→
  IP G L P→T.Nonempty→y7 G T→
  (∀ i,H.f i∉T)→(∀ j,P j∉T)→
  (∀ a:Fin H.len,(G.induce ((Finset.univ.image H.f∪Finset.univ.image P:Finset V):Set V)).Reachable
   ⟨P ⟨0,x5 L⟩,z8 (u7 _ (mem_univ _))⟩
   ⟨H.f a,z7 (u7 _ (mem_univ _))⟩)→
  ∀ (u v:Fin H.len),G.Adj (H.f u) (H.f v)→
  P ⟨0,x5 L⟩≠H.f u→P ⟨0,x5 L⟩≠H.f v→
  IC G T (H.f u)→IC G T (H.f v)→IC G T (P ⟨0,x5 L⟩)→
  (∃ j:Fin (L+1),G.Adj (P j) (H.f u)∨G.Adj (P j) (H.f v))∨
  (∃ i:Fin H.len,i≠u∧i≠v∧H.f i≠P ⟨0,x5 L⟩∧IC G T (H.f i)):=by
 intro sz
 induction sz using Nat.strong_induction_on with
 | h sz ih=>
  intro H L P T hsz hP hTne hTcc hHT hPT hcn u v huv hxu hxv huC hvC hxC
  by_contra r7;push Not at r7
  obtain ⟨hP_no_uv,h9⟩:=r7
  by_cases t9:∃ i0:Fin H.len,H.f i0=P ⟨0,x5 L⟩
  ·obtain ⟨i0,hi0⟩:=t9
   have f8:¬G.Adj (H.f i0) (H.f u)∧¬G.Adj (H.f i0) (H.f v):=by
    constructor<;>intro ha
    ·exact (hP_no_uv ⟨0,by omega⟩).1 (by rwa [←hi0])
    ·exact (hP_no_uv ⟨0,by omega⟩).2 (by rwa [←hi0])
   have s6:Even (w8 G T H):=
    z5 hA H T hTne hTcc hHT f8.1 (fun h=>hxu (hi0.symm.trans (ca H.f h))) (hi0.symm ▸ hxC) huC
   have l5:=(H.hadj u v (fun he=>G.ne_of_adj huv (ca H.f he))).mp huv
   have r4:0 < w8 G T H:=by
    classical
    unfold w8;refine card_pos.mpr ?_
    rcases l5 with h1|h1|⟨h1,h2⟩|⟨h1,h2⟩
    ·refine ⟨u,?_⟩;simp only [mem_filter,mem_univ,true_and];exact ⟨huC,by
      have:(⟨(u.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:Fin H.len)=v:=fe (by dsimp only;rw [h1,x4 v.isLt])
      exact this ▸ hvC⟩
    ·refine ⟨v,?_⟩;simp only [mem_filter,mem_univ,true_and];exact ⟨hvC,by
      have:(⟨(v.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:Fin H.len)=u:=fe (by dsimp only;rw [h1,x4 u.isLt])
      exact this ▸ huC⟩
    ·refine ⟨v,?_⟩;simp only [mem_filter,mem_univ,true_and];exact ⟨hvC,by
      have:(⟨(v.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:Fin H.len)=u:=fe (by dsimp only;rw [h2,mod_self,h1])
      exact this ▸ huC⟩
    ·refine ⟨u,?_⟩;simp only [mem_filter,mem_univ,true_and];exact ⟨huC,by
      have:(⟨(u.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:Fin H.len)=v:=fe (by dsimp only;rw [h2,mod_self,h1])
      exact this ▸ hvC⟩
   have t4:2≤ w8 G T H:=by rw [even_iff] at s6;omega
   classical
   by_contra _
   have s9:(Finset.univ.filter fun i:Fin H.len=>
    IC G T (H.f i)∧IC G T (H.f ⟨(i.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩)).card≤1:=by
    refine Finset.card_le_one.mpr fun i hi j hj=>?_
    simp only [mem_filter,mem_univ,true_and] at hi hj
    have g7:∀ a:Fin H.len,
     IC G T (H.f a)∧IC G T (H.f ⟨(a.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩)→
     (a=u∧(⟨(a.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:Fin H.len)=v)∨
     (a=v∧(⟨(a.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:Fin H.len)=u):=by
     intro a ⟨h1,h2⟩
     let b:Fin H.len:=⟨(a.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩
     have n1:a≠b:=fun h=>by
      have hv':=z9 h;dsimp only [b] at hv';rw [k9 a.isLt] at hv';have:=H.hlen;split_ifs at hv'<;>omega
     have l3:G.Adj (H.f a) (H.f b):=(H.hadj a b n1).mpr (by
      unfold CA;dsimp only [b];rw [k9 a.isLt];have:=H.hlen;split_ifs<;>omega)
     have n3:a=u∨a=v∨a=i0:=by
      by_contra hno;push Not at hno;exact h9 a hno.1 hno.2.1 (by rw [←hi0];exact fun he=>hno.2.2 (H.hinj he)) h1
     have n8:b=u∨b=v∨b=i0:=by
      by_contra hno;push Not at hno;exact h9 b hno.1 hno.2.1 (by rw [←hi0];exact fun he=>hno.2.2 (H.hinj he)) h2
     rcases n3 with rfl|rfl|rfl<;>rcases n8 with hb'|hb'|hb'
     ·exact absurd hb'.symm n1
     ·exact Ol ⟨rfl,hb'⟩
     ·exact absurd (hb' ▸ l3).symm f8.1
     ·exact u9 ⟨rfl,hb'⟩
     ·exact absurd hb'.symm n1
     ·exact absurd (hb' ▸ l3).symm f8.2
     ·exact absurd (hb' ▸ l3) f8.1
     ·exact absurd (hb' ▸ l3) f8.2
     ·exact absurd hb'.symm n1
    rcases g7 i hi with ⟨rfl,hiu⟩|⟨rfl,hiv⟩<;>rcases g7 j hj with ⟨rfl,hju⟩|⟨rfl,hjv⟩
    ·rfl
    ·exfalso;have h1':(i.val+1) % H.len=j.val:=z9 hiu;have h2':(j.val+1) % H.len=i.val:=z9 hjv
     rw [k9 i.isLt] at h1';rw [k9 j.isLt] at h2';have:=H.hlen;split_ifs at h1' h2'<;>omega
    ·exfalso;have h1':(i.val+1) % H.len=j.val:=z9 hiv;have h2':(j.val+1) % H.len=i.val:=z9 hju
     rw [k9 i.isLt] at h1';rw [k9 j.isLt] at h2';have:=H.hlen;split_ifs at h1' h2'<;>omega
    ·rfl
   have r6:w8 G T H≤1:=by
    unfold w8
    refine le_trans (le_of_eq (Finset.card_bij (t:=Finset.univ.filter fun i:Fin H.len=>IC G T (H.f i)∧IC G T (H.f ⟨(i.val+1) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩)) (fun i _=>i) (fun i hi=>u4 ⟨mem_univ _,((@mem_filter _ _ (Classical.decPred _) Finset.univ i).mp hi).2⟩) (fun _ _ _ _ h=>h) (fun j hj=>⟨j,(@mem_filter _ _ (Classical.decPred _) Finset.univ j).mpr ⟨mem_univ _,(u3 hj).2⟩,rfl⟩))) s9
   omega
  push Not at t9
  have l7:∃ j:Fin (L+1),∃ i:Fin H.len,G.Adj (P j) (H.f i):=by
   obtain ⟨wk⟩:=hcn u
   have g2:∀ {a b:↥((Finset.univ.image H.f∪Finset.univ.image P:Finset V):Set V)},
    (G.induce _).Walk a b→
    (∀ i,H.f i≠a.1)→(∃ j,P j=a.1)→(∃ i,H.f i=b.1)→
    ∃ j:Fin (L+1),∃ i:Fin H.len,G.Adj (P j) (H.f i):=by
    intro a b p
    induction p with
    | nil=>intro hnotH _ ⟨i,hi⟩;exact absurd hi (hnotH i)
    | @cons p1 p2 p3 hp12 _ ih'=>
     intro _ ⟨j,hj⟩ hb
     by_cases a5:∃ i,H.f i=p2.1
     ·obtain ⟨i,hi⟩:=a5;exact ⟨j,i,by rw [hj,hi];exact hp12⟩
     ·push Not at a5
      have t8:∃ j',P j'=p2.1:=by
       have hm:p2.1∈Finset.univ.image H.f∪Finset.univ.image P:=p2.2
       rcases Finset.mem_union.mp hm with h1|h2
       ·obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h1;exact absurd hi (a5 i)
       ·obtain ⟨j',_,hj'⟩:=Finset.mem_image.mp h2;exact ⟨j',hj'⟩
      exact ih' a5 t8 hb
   by_cases a7:∃ j:Fin (L+1),∃ i:Fin H.len,H.f i=P j
   ·obtain ⟨j,hj,_⟩:=w5 (fun z=>∃ i:Fin H.len,H.f i=z) P a7
    obtain ⟨i,hi⟩:=hj
    have hj0:0 < j.val:=by by_contra h0;exact t9 i (by rwa [show j=⟨0,by omega⟩ from fe (by dsimp only;omega)] at hi)
    exact ⟨⟨j.val-1,by omega⟩,i,by rw [hi];exact (hP.2 ⟨j.val-1,by omega⟩ j).mpr (Or.inl (by dsimp only;omega))⟩
   ·exact g2 wk t9 ⟨⟨0,by omega⟩,rfl⟩ ⟨u,rfl⟩
  obtain ⟨jx,hjx_hit,l2⟩:=w5 (fun z=>∃ i:Fin H.len,G.Adj z (H.f i)) P l7
  have m2:∀ j:Fin (L+1),j.val≤ jx.val→∀ i:Fin H.len,P j≠H.f i:=by
   intro j hj i he
   by_cases hj0:j.val=0
   ·exact t9 i (by rw [show j=⟨0,by omega⟩ from fe hj0] at he;exact he.symm)
   ·exact l2 ⟨j.val-1,by omega⟩ (by dsimp only;omega) ⟨i,by rw [←he];exact (hP.2 ⟨j.val-1,by omega⟩ j).mpr (Or.inl (by dsimp only;omega))⟩
  have l0:∃ Hr:IH G,Hr.len=H.len∧
   Hr.f ⟨0,by have:=Hr.hlen;omega⟩=H.f u∧
   Hr.f ⟨Hr.len-1,by have:=Hr.hlen;omega⟩=H.f v∧
   (∀ i,∃ i0,Hr.f i=H.f i0)∧
   (∀ i0,∃ i,Hr.f i=H.f i0):=by
   let kv:=(v.val+H.len-u.val) % H.len
   have m6:kv < H.len:=mod_lt _ (by have:=H.hlen;omega)
   let Hr0:=w7 H u
   have m7:∀ i0:Fin H.len,∃ i:Fin H.len,Hr0.f i=H.f i0:=fun i0=>
    ⟨⟨(i0.val+H.len-u.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩,by
     dsimp only [Hr0,w7];congr 1;exact fe (by
      dsimp only;rw [add_mod,mod_mod,←add_mod,show u.val+(i0.val+H.len-u.val)=i0.val+H.len by have:=u.isLt;omega,
       add_mod_right,x4 i0.isLt])⟩
   have hu0:Hr0.f ⟨0,by dsimp only [Hr0,w7];have:=H.hlen;omega⟩=H.f u:=by
    dsimp only [Hr0,w7];congr 1;exact fe (by simpa using x4 u.isLt)
   have n6:Hr0.f ⟨kv,m6⟩=H.f v:=by
    dsimp only [Hr0,w7,kv];congr 1;exact fe (by
     dsimp only;rw [add_mod,mod_mod,←add_mod,show u.val+(v.val+H.len-u.val)=v.val+H.len by have:=u.isLt;omega,
      add_mod_right,x4 v.isLt])
   have hadj:=(Hr0.hadj ⟨0,by dsimp only [Hr0,w7];have:=H.hlen;omega⟩ ⟨kv,m6⟩
    (fun h=>G.ne_of_adj huv (by rw [←hu0,←n6,h]))).mp (by rw [hu0,n6];exact huv)
   have a6:kv=1∨kv=H.len-1:=by unfold CA at hadj;dsimp only [Hr0,w7] at hadj;omega
   rcases a6 with h1|hL
   ·refine ⟨{
     len:=H.len,hlen:=H.hlen,
     f:=fun i=>Hr0.f ⟨(H.len-i.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩,
     hinj:=fun i j h=>by
      have hv:=z9 (Hr0.hinj h);dsimp only at hv
      have hi:=i.isLt;have hj:=j.isLt
      by_cases hi0:i.val=0<;>by_cases hj0:j.val=0
      ·exact fe (by omega)
      ·rw [hi0,sub_zero,mod_self,x4 (by omega)] at hv;omega
      ·rw [hj0,sub_zero,mod_self,x4 (by omega)] at hv;omega
      ·rw [x4 (by omega),x4 (by omega)] at hv;exact fe (by omega),
     hadj:=fun i j hij=>by
      have hne:(⟨(H.len-i.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:Fin H.len) ≠
       ⟨(H.len-j.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩:=fun h=>by
       have hv:=z9 h;dsimp only at hv
       have hi:=i.isLt;have hj:=j.isLt
       by_cases hi0:i.val=0<;>by_cases hj0:j.val=0
       ·exact hij (fe (by omega))
       ·rw [hi0,sub_zero,mod_self,x4 (by omega)] at hv;omega
       ·rw [hj0,sub_zero,mod_self,x4 (by omega)] at hv;omega
       ·rw [x4 (by omega),x4 (by omega)] at hv;exact hij (fe (by omega))
      have l6:=Hr0.hadj ⟨(H.len-i.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩ ⟨(H.len-j.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩ hne
      rw [l6];unfold CA;dsimp only [Hr0,w7]
      have hi:=i.isLt;have hj:=j.isLt;have:=H.hlen
      by_cases hi0:i.val=0<;>by_cases hj0:j.val=0
      ·exact absurd (fe (by omega)) hij
      ·rw [hi0,sub_zero,mod_self,x4 (by omega)];omega
      ·rw [hj0,sub_zero,mod_self,x4 (by omega)];omega
      ·rw [x4 (by omega),x4 (by omega)];omega},rfl,
     by simpa using hu0,
     by dsimp only [Hr0,w7] at n6 ⊢;exact (ca H.f (fe (by dsimp only;have:=H.hlen;rw [show H.len-(H.len-1)=1 by omega,x4 (show 1 < H.len by omega),←h1]))).trans n6,
     fun i=>⟨_,rfl⟩,
     fun i0=>by
      obtain ⟨j,hj⟩:=m7 i0
      refine ⟨⟨(H.len-j.val) % H.len,mod_lt _ (by have:=H.hlen;omega)⟩,?_⟩
      dsimp only;rw [←hj];congr 1;exact fe (by
       have:=j.isLt;by_cases hj0:j.val=0
       ·rw [hj0];simp
       ·have:=H.hlen;have:=j.isLt;dsimp only;rw [x4 (show H.len-j.val < H.len by omega),show H.len-(H.len-j.val)=j.val by omega,x4 j.isLt])⟩
   ·exact ⟨Hr0,rfl,hu0,by dsimp only [Hr0,w7] at n6 ⊢;exact (ca H.f (fe (by dsimp only;rw [hL]))).trans n6,fun i=>⟨_,rfl⟩,m7⟩
  obtain ⟨Hr,_,hfu,hfv,hsub_r,l1⟩:=l0
  have n5:∃ i:Fin Hr.len,G.Adj (P jx) (Hr.f i):=by
   obtain ⟨i,hi⟩:=hjx_hit;obtain ⟨i',hi'⟩:=l1 i;exact ⟨i',hi'.symm ▸ hi⟩
  let HrF:Fin (Hr.len-1+1)→V:=fun i=>Hr.f ⟨i.val,by have:=Hr.hlen;omega⟩
  have n0:∃ i:Fin (Hr.len-1+1),G.Adj (P jx) (HrF i):=by
   obtain ⟨i,hi⟩:=n5;exact ⟨⟨i.val,by have:=Hr.hlen;omega⟩,hi⟩
  obtain ⟨u'_,hu'_adj,g4⟩:=w5 (fun z=>G.Adj (P jx) z) HrF n0
  obtain ⟨v'_,hv'_adj,g3⟩:=w6 (fun z=>G.Adj (P jx) z) HrF n0
  let u':Fin Hr.len:=⟨u'_.val,by have:=Hr.hlen;omega⟩
  let v':Fin Hr.len:=⟨v'_.val,by have:=Hr.hlen;omega⟩
  have l4:∀ i:Fin Hr.len,i.val < u'.val→¬G.Adj (P jx) (Hr.f i):=fun i hi=>g4 ⟨i.val,by have:=Hr.hlen;omega⟩ hi
  have g8:∀ i:Fin Hr.len,v'.val < i.val→¬G.Adj (P jx) (Hr.f i):=fun i hi=>g3 ⟨i.val,by have:=Hr.hlen;omega⟩ hi
  have l8:1≤ u'.val:=by
   by_contra h0;have:=u'_.isLt;exact (hP_no_uv jx).1 (by rw [←hfu];convert hu'_adj using 2;exact fe (by dsimp only [u',HrF] at h0 ⊢;omega))
  have m5:v'.val≤ Hr.len-2:=by
   by_contra hge;have:=v'_.isLt;exact (hP_no_uv jx).2 (by rw [←hfv];convert hv'_adj using 2;exact fe (by dsimp only [v',HrF] at hge ⊢;have:=Hr.hlen;omega))
  have g0:u'.val≤ v'.val:=by
   by_contra hgt;exact g8 u' (by omega) hu'_adj
  have f9:∀ i:Fin Hr.len,i.val≠0→i.val≠Hr.len-1→¬IC G T (Hr.f i):=by
   intro i hi0 hiL hc
   obtain ⟨i0,r5⟩:=hsub_r i
   exact h9 i0 (fun h=>hi0 (by have:=Hr.hinj (r5.trans ((ca H.f h).trans hfu.symm));simpa [Fin.ext_iff] using this))
    (fun h=>hiL (by have:=Hr.hinj (r5.trans ((ca H.f h).trans hfv.symm));simpa [Fin.ext_iff] using this))
    (fun h=>m2 ⟨0,by omega⟩ (zero_le _) i0 h.symm) (r5 ▸ hc)
  let Px:Fin (jx.val+1)→V:=fun j=>P ⟨j.val,by omega⟩
  have t7:IP G jx.val Px:=by simpa only [sub_zero,Nat.zero_add] using b7 hP (zero_le _) (by have:=jx.isLt;omega)
  by_cases m3:u'.val=v'.val
  ·
   have s6:Even Hr.len:=d8 (y4 hA) Hr
   have m0:=c2 t7 (b6 (d9 Hr (zero_le u'.val) (by omega) (by omega)))
    (fun j i=>by have:=j.isLt;obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact m2 ⟨j.val,by omega⟩ (by dsimp only;omega) i0)
    (fun j i=>by
     by_cases r8:j.val=jx.val
     ·rw [show j=⟨jx.val,by omega⟩ from fe r8]
      constructor
      ·intro ha
       have h1:=l4 ⟨u'.val-i.val,by omega⟩
       have h2:=g8 ⟨u'.val-i.val,by omega⟩
       have ha':G.Adj (P jx) (Hr.f ⟨u'.val-i.val,by omega⟩):=by dsimp only [Px] at ha;convert ha using 2;exact fe (by dsimp only;omega)
       have:¬(u'.val-i.val < u'.val):=fun h=>h1 h ha'
       have:¬(v'.val < u'.val-i.val):=fun h=>h2 h ha'
       exact ⟨rfl,by omega⟩
      ·rintro ⟨_,hi0⟩;simpa [hi0] using hu'_adj
     ·have p6:j.val < jx.val:=by have:=j.isLt;omega
      exact ⟨fun ha=>absurd (by obtain ⟨i0,hi0⟩:=hsub_r _;exact ⟨i0,by dsimp only [Px] at ha;rwa [hi0] at ha⟩) (l2 ⟨j.val,Nat.lt_trans p6 jx.isLt⟩ p6),fun h=>by omega⟩)
   have m1:=c2 t7 (d9 Hr (by omega:v'.val≤ Hr.len-1) (by omega) (by omega))
    (fun j i=>by have:=j.isLt;obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact m2 ⟨j.val,by omega⟩ (by dsimp only;omega) i0)
    (fun j i=>by
     by_cases r8:j.val=jx.val
     ·rw [show j=⟨jx.val,by omega⟩ from fe r8]
      constructor
      ·intro ha
       have h1:=l4 ⟨v'.val+i.val,by omega⟩
       have h2:=g8 ⟨v'.val+i.val,by omega⟩
       have:¬(v'.val+i.val < u'.val):=fun h=>h1 h ha
       have:¬(v'.val < v'.val+i.val):=fun h=>h2 h ha
       exact ⟨rfl,by omega⟩
      ·rintro ⟨_,hi0⟩;simpa [hi0] using hv'_adj
     ·have p6:j.val < jx.val:=by have:=j.isLt;omega
      exact ⟨fun ha=>absurd (by obtain ⟨i0,hi0⟩:=hsub_r _;exact ⟨i0,by dsimp only [Px] at ha;rwa [hi0] at ha⟩) (l2 ⟨j.val,Nat.lt_trans p6 jx.isLt⟩ p6),fun h=>by omega⟩)
   have g1:∀ (M:ℕ) (q:Fin (M+1)→V),IP G M q→2≤ M→Odd M→
    (∀ i,q i∉T)→IC G T (q (mk 0))→IC G T (q (mk M))→
    (∀ i:Fin (M+1),i.val=0∨i.val=M∨
     (∃ j:Fin (L+1), 0 < j.val∧j.val≤ jx.val∧q i=P j)∨
     (∃ t:Fin Hr.len, 0 < t.val∧t.val < Hr.len-1∧q i=Hr.f t))→
    ∃ j'':Fin (L+1), 0 < j''.val∧j''.val≤ jx.val∧IC G T (P j''):=by
    intro M q hq hM2 hMo hqT hq0 hqM hmem
    have m9:=((z4 hA q T hq hTne hTcc hqT hq0 hqM).resolve_left (fun ⟨e,_⟩=>(x7.mpr hMo) e)).2
    obtain ⟨ie,h1,h2⟩:=v7 m9
    have n4:∀ k:Fin (M+1),IC G T (q k)→
     k.val=0∨k.val=M∨(∃ j'':Fin (L+1), 0 < j''.val∧j''.val≤ jx.val∧IC G T (P j'')):=by
     intro k hkc
     rcases hmem k with h0|hM|⟨j'',hj1,hj2,he⟩|⟨t,ht1,ht2,he⟩
     ·exact Ol h0
     ·exact u9 (Ol hM)
     ·exact u9 (u9 ⟨j'',hj1,hj2,he ▸ hkc⟩)
     ·exact False.elim (f9 t (by omega) (by omega) (he ▸ hkc))
    by_cases hi0:ie.val=0
    ·rcases n4 ⟨ie.val+1,by omega⟩ h2 with h|h|hex
     ·dsimp only at h;omega
     ·exfalso;dsimp only at h;rw [odd_iff] at hMo;omega
     ·exact hex
    ·rcases n4 ⟨ie.val,by omega⟩ h1 with h|h|hex
     ·dsimp only at h;omega
     ·have:=ie.isLt;dsimp only at h;omega
     ·exact hex
   have l9:∃ j'':Fin (L+1), 0 < j''.val∧j''.val≤ jx.val∧IC G T (P j''):=by
    by_cases n7:Odd (jx.val+u'.val+1)
    ·exact g1 _ _ m0 (by omega) n7
      (fun i=>by dsimp only;split_ifs;exact hPT _;obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact hHT i0)
      (by simpa [Px] using hxC)
      (by
       simpa [show u'.val-(jx.val+u'.val+1-jx.val-1)=0 by omega,hfu] using huC)
      (fun i=>by
       dsimp only
       split_ifs with h1'
       ·by_cases h0:i.val=0
        ·exact Ol h0
        ·exact Or.inr (Or.inr (Or.inl ⟨⟨i.val,by omega⟩,by dsimp only;omega,by dsimp only;omega,rfl⟩))
       ·by_cases hL':i.val=jx.val+u'.val+1
        ·exact u9 (Ol hL')
        ·exact Or.inr (Or.inr (Or.inr ⟨⟨u'.val-(i.val-jx.val-1),by omega⟩,by dsimp only;omega,by dsimp only;omega,ca Hr.f (fe (by dsimp only;omega))⟩)))
    ·have p0:Odd (jx.val+(Hr.len-1-v'.val)+1):=by
      rw [x8,even_iff] at n7;rw [even_iff] at s6;rw [odd_iff];omega
     exact g1 _ _ m1 (by have:=v'.isLt;omega) p0
      (fun i=>by dsimp only;split_ifs;exact hPT _;obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact hHT i0)
      (by simpa [Px] using hxC)
      (by
       simp only [show ¬(jx.val+(Hr.len-1-v'.val)+1≤ jx.val) by omega,↓reduceDIte]
       simpa [show v'.val+(jx.val+(Hr.len-1-v'.val)+1-jx.val-1)=Hr.len-1 by omega,hfv] using hvC)
      (fun i=>by
       dsimp only
       split_ifs with h1'
       ·by_cases h0:i.val=0
        ·exact Ol h0
        ·exact Or.inr (Or.inr (Or.inl ⟨⟨i.val,by omega⟩,by dsimp only;omega,by dsimp only;omega,rfl⟩))
       ·by_cases hL':i.val=jx.val+(Hr.len-1-v'.val)+1
        ·exact u9 (Ol hL')
        ·exact Or.inr (Or.inr (Or.inr ⟨⟨v'.val+(i.val-jx.val-1),by omega⟩,by dsimp only;omega,by dsimp only;omega,rfl⟩)))
   obtain ⟨j'',hj1,hj2,p9⟩:=l9
   let P':Fin (jx.val-j''.val+1)→V:=fun t=>P ⟨j''.val+t.val,by omega⟩
   have g6:(Finset.univ.image H.f∪Finset.univ.image P') ⊂ (Finset.univ.image H.f∪Finset.univ.image P):=by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz=>by
     rcases Finset.mem_union.mp hz with h1|h2
     ·exact mem_union_left _ h1
     ·obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp h2;exact z8 (u7 _ (mem_univ _)),?_⟩
    intro heq
    have hmem:P ⟨0,by omega⟩∈Finset.univ.image H.f∪Finset.univ.image P':=by
     rw [heq];exact z8 (u7 _ (mem_univ _))
    rcases Finset.mem_union.mp hmem with h1|h2
    ·obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h1;exact t9 i hi
    ·obtain ⟨t,_,ht⟩:=Finset.mem_image.mp h2;have:=z9 (hP.1 ht);dsimp only at this;omega
   have s5:=ih _ (hsz ▸ card_lt_card g6) H P' T rfl
    (b7 hP (by omega) (by omega)) hTne hTcc hHT (fun t=>hPT _)
    (fun a=>by
     let D:Set V:=((Finset.univ.image H.f∪Finset.univ.image P':Finset V):Set V)
     have hr1:(G.induce D).Reachable
      ⟨P' (mk 0),z8 (u7 _ (mem_univ _))⟩
      ⟨P' (mk (jx.val-j''.val)),z8 (u7 _ (mem_univ _))⟩:=
      c6 (G:=G) (D:=D) (q:=P')
       (fun t=>z8 (u7 _ (mem_univ _)))
       (show IP G (jx.val-j''.val) P' from ⟨fun x y h=>fe (by have:=ca Fin.val (hP.1 h);dsimp only at this;omega),fun x y=>by rw [hP.2];dsimp only;omega⟩)
     have m8:P' ⟨jx.val-j''.val,by omega⟩=P jx:=by dsimp only [P'];exact ca P (fe (by dsimp only;omega))
     have hr2:(G.induce D).Reachable
      ⟨P' (mk (jx.val-j''.val)),z8 (u7 _ (mem_univ _))⟩
      ⟨Hr.f u',mem_union_left _ (by obtain ⟨i0,hi0⟩:=hsub_r u';rw [hi0];exact u7 _ (mem_univ _))⟩:=
      SimpleGraph.Adj.reachable (show (G.induce D).Adj ⟨P' ⟨jx.val-j''.val,by omega⟩,z8 (u7 _ (mem_univ _))⟩ ⟨Hr.f u',mem_union_left _ (by obtain ⟨i0,hi0⟩:=hsub_r u';rw [hi0];exact u7 _ (mem_univ _))⟩ from by rw [SimpleGraph.induce_adj];dsimp only;rw [m8];exact hu'_adj)
     have hr3:(G.induce D).Reachable
      ⟨Hr.f u',mem_union_left _ (by obtain ⟨i0,hi0⟩:=hsub_r u';rw [hi0];exact u7 _ (mem_univ _))⟩
      ⟨H.f a,z7 (u7 _ (mem_univ _))⟩:=by
      obtain ⟨ka,t6⟩:=l1 a
      have r2:=w9 (G:=G) (D:=D) Hr
       (fun k=>mem_union_left _ (by obtain ⟨j0,hj0⟩:=hsub_r k;rw [hj0];exact u7 _ (mem_univ _))) u' ka
      exact (show (⟨Hr.f ka,_⟩:↥D)=⟨H.f a,_⟩ from Subtype.ext t6) ▸ r2
     exact hr1.trans (hr2.trans hr3))
    u v huv
    (fun h=>m2 j'' hj2 u (h.trans rfl)) (fun h=>m2 j'' hj2 v (h.trans rfl))
    huC hvC (by simpa [P'] using p9)
   rcases s5 with ⟨t,ht⟩|⟨i,h1,h2,_,hiC⟩
   ·exact ht.elim (hP_no_uv ⟨j''.val+t.val,by omega⟩).1 (hP_no_uv ⟨j''.val+t.val,by omega⟩).2
   ·exact h9 i h1 h2 (fun h=>m2 ⟨0,by omega⟩ (zero_le _) i h.symm) hiC
  ·
   by_cases g5:G.Adj (Hr.f u') (Hr.f v')
   ·
    have p7:u'.val+1=v'.val:=by
     have:=(Hr.hadj u' v' (fun h=>m3 (z9 h))).mp g5
     unfold CA at this;omega
    let Pxr:Fin (jx.val+1)→V:=fun j=>Px ⟨jx.val-j.val,by omega⟩
    have s5:=y9 hA Hr Pxr T (b6 t7) hTne hTcc
     (fun i j=>by obtain ⟨i0,hi0⟩:=hsub_r i;rw [hi0];exact (m2 ⟨jx.val-j.val,by omega⟩ (by dsimp only;omega) i0).symm)
     (fun i=>by obtain ⟨i0,hi0⟩:=hsub_r i;rw [hi0];exact hHT i0)
     (fun j=>hPT _)
     g5 (by rw [hfu,hfv];exact huv)
     (fun h=>by have:=z9 h;dsimp only at this;omega)
     (fun h=>by have:=z9 h;dsimp only at this;omega)
     (fun h=>by have:=z9 h;dsimp only at this;omega)
     (fun h=>by have:=z9 h;dsimp only at this;omega)
     (fun i j=>by
      by_cases hj0:j.val=0
      ·have t1:Pxr j=P jx:=by dsimp only [Pxr,Px];congr 1;exact fe (by dsimp only;omega)
       rw [t1];constructor
       ·intro ha
        have:¬(i.val < u'.val):=fun h=>l4 i h ha.symm
        have:¬(v'.val < i.val):=fun h=>g8 i h ha.symm
        exact ⟨by rcases (by omega:i.val=u'.val∨i.val=v'.val) with h|h<;>[exact Or.inl (fe h);exact Or.inr (fe h)],hj0⟩
       ·rintro ⟨rfl|rfl,_⟩;exact hu'_adj.symm;exact hv'_adj.symm
      ·have p6:jx.val-j.val < jx.val:=by have:=j.isLt;omega
       exact ⟨fun ha=>absurd (by obtain ⟨i0,hi0⟩:=hsub_r i;exact ⟨i0,by dsimp only [Pxr,Px] at ha;rw [hi0] at ha;exact ha.symm⟩) (l2 ⟨jx.val-j.val,Nat.lt_trans p6 jx.isLt⟩ p6),fun h=>by omega⟩)
     (hfu.symm ▸ huC) (hfv.symm ▸ hvC) (by simpa [Pxr,Px] using hxC)
    exact s5.elim (fun hc=>f9 u' (by omega) (by omega) hc) (fun hc=>f9 v' (by omega) (by omega) hc)
   ·
    have r9:u'.val+2≤ v'.val:=by
     by_contra hlt;exact g5 ((Hr.hadj u' v' (fun h=>m3 (z9 h))).mpr (Ol (by omega)))
    let r3:=u'.val+1+1+(Hr.len-v'.val)
    let f':Fin r3→V:=fun i=>
     if h1:i.val≤ u'.val then Hr.f ⟨i.val,by omega⟩
     else if h2:i.val=u'.val+1 then P jx
     else Hr.f ⟨v'.val+(i.val-u'.val-2),by omega⟩
    let H':IH G:={
     len:=r3,hlen:=by omega,f:=f',
     hinj:=fun i j hij=>by
      dsimp only [f'] at hij;split_ifs at hij with h1 h2 h3 h4
      ·exact fe (by have:=z9 (Hr.hinj hij);dsimp only at this;omega)
      ·exact absurd hij.symm (by obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact m2 jx le_rfl i0)
      ·have:=z9 (Hr.hinj hij);dsimp only at this;omega
      ·exact absurd hij (by obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact m2 jx le_rfl i0)
      ·exact fe (by omega)
      ·exact absurd hij (by obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact m2 jx le_rfl i0)
      ·have:=z9 (Hr.hinj hij);dsimp only at this;omega
      ·exact absurd hij.symm (by obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact m2 jx le_rfl i0)
      ·have:=z9 (Hr.hinj hij);dsimp only at this;omega,
     hadj:=fun i j hij=>by
      have s7:∀ x y:Fin r3,x.val < y.val→(G.Adj (f' x) (f' y)↔CA r3 x y):=by
       intro x y hxy;dsimp only [f',CA]
       by_cases hx1:x.val≤ u'.val
       ·simp only [hx1,↓reduceDIte]
        by_cases hy1:y.val≤ u'.val
        ·simp only [hy1,↓reduceDIte]
         rw [Hr.hadj _ _ (fun h=>by have:=z9 h;dsimp only at this;omega)];unfold CA;dsimp only;omega
        ·simp only [hy1,↓reduceDIte]
         by_cases hy2:y.val=u'.val+1
         ·simp only [hy2,↓reduceDIte]
          exact ⟨fun ha=>by have:=l4 ⟨x.val,by omega⟩;by_contra hno;exact this (by dsimp only;omega) ha.symm,fun h=>by
           have n9:x.val=u'.val:=by omega
           exact (show Hr.f ⟨x.val,by omega⟩=Hr.f u' from ca Hr.f (fe n9)) ▸ hu'_adj.symm⟩
         ·simp only [hy2,↓reduceDIte]
          rw [Hr.hadj _ _ (fun h=>by have:=z9 h;dsimp only at this;omega)];unfold CA;dsimp only;omega
       ·simp only [hx1,↓reduceDIte]
        by_cases hx2:x.val=u'.val+1
        ·simp only [hx2,show ¬(y.val≤ u'.val) by omega,show y.val≠u'.val+1 by omega,↓reduceDIte]
         exact ⟨fun ha=>by have:=g8 ⟨v'.val+(y.val-u'.val-2),by omega⟩;by_contra hno;exact this (by dsimp only;omega) ha,fun h=>by
          have p4:y.val=u'.val+2:=by omega
          exact (show Hr.f ⟨v'.val+(y.val-u'.val-2),by omega⟩=Hr.f v' from ca Hr.f (fe (by dsimp only;omega))) ▸ hv'_adj⟩
        ·simp only [hx2,show ¬(y.val≤ u'.val) by omega,show y.val≠u'.val+1 by omega,↓reduceDIte]
         rw [Hr.hadj _ _ (fun h=>by have:=z9 h;dsimp only at this;omega)];unfold CA;dsimp only;omega
      rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
      ·exact s7 i j h
      ·rw [G.adj_comm,s7 j i h];unfold CA;omega}
    have p8:Hr.f ⟨u'.val+1,by omega⟩∉Finset.univ.image H'.f∪Finset.univ.image Px:=by
     intro hm;rcases Finset.mem_union.mp hm with h1|h2
     ·obtain ⟨i,_,hi⟩:=Finset.mem_image.mp h1
      dsimp only [H',f'] at hi;split_ifs at hi
      ·have:=z9 (Hr.hinj hi);dsimp only at this;omega
      ·obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0] at hi;exact m2 jx le_rfl i0 hi
      ·have:=z9 (Hr.hinj hi);dsimp only at this;omega
     ·obtain ⟨j,_,hj⟩:=Finset.mem_image.mp h2
      have:=j.isLt;obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0] at hj;exact m2 ⟨j.val,by omega⟩ (by dsimp only;omega) i0 hj
    have m4:(Finset.univ.image H'.f∪Finset.univ.image Px) ⊂ (Finset.univ.image H.f∪Finset.univ.image P):=by
     refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz=>by
      rcases Finset.mem_union.mp hz with h1|h2
      ·obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h1
       dsimp only [H',f'];split_ifs
       ·obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact z7 (u7 _ (mem_univ _))
       ·exact z8 (u7 _ (mem_univ _))
       ·obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact z7 (u7 _ (mem_univ _))
      ·obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h2;exact z8 (u7 _ (mem_univ _)),?_⟩
     intro heq
     apply p8;rw [heq];obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0]
     exact z7 (u7 _ (mem_univ _))
    have s5:=ih _ (hsz ▸ card_lt_card m4) H' Px T rfl t7 hTne hTcc
     (fun i=>by dsimp only [H',f'];split_ifs;obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact hHT i0;exact hPT _;obtain ⟨i0,hi0⟩:=hsub_r _;rw [hi0];exact hHT i0)
     (fun j=>hPT _)
     (fun a=>by
      let D:Set V:=((Finset.univ.image H'.f∪Finset.univ.image Px:Finset V):Set V)
      have hr1:(G.induce D).Reachable
       ⟨Px ⟨0,by omega⟩,z8 (u7 _ (mem_univ _))⟩
       ⟨Px ⟨jx.val,by omega⟩,z8 (u7 _ (mem_univ _))⟩:=
       c6 (G:=G) (D:=D) (q:=Px)
        (fun j=>z8 (u7 _ (mem_univ _))) t7
      have g9:(⟨Px ⟨jx.val,by omega⟩,z8 (u7 _ (mem_univ _))⟩:↥D) =
       ⟨H'.f ⟨u'.val+1,by dsimp only [H',r3];omega⟩,z7 (u7 _ (mem_univ _))⟩:=
       Subtype.ext (by simp [H',f',Px])
      have hr3:(G.induce D).Reachable
       ⟨H'.f ⟨u'.val+1,by dsimp only [H',r3];omega⟩,z7 (u7 _ (mem_univ _))⟩
       ⟨H'.f a,z7 (u7 _ (mem_univ _))⟩:=
       w9 (G:=G) (D:=D) H' (fun t=>z7 (u7 _ (mem_univ _))) ⟨u'.val+1,by dsimp only [H',r3];omega⟩ a
      exact hr1.trans (g9 ▸ hr3))
     ⟨0,by dsimp only [H',r3];omega⟩ ⟨r3-1,by dsimp only [H',r3];omega⟩
     (by dsimp only [H',f'];rw [dif_pos (zero_le _),dif_neg (by omega),dif_neg (by omega),hfu,show (⟨v'.val+(r3-1-u'.val-2),by omega⟩:Fin Hr.len)=⟨Hr.len-1,by omega⟩ from fe (by dsimp only [r3];omega),hfv];exact huv)
     (by dsimp only [H',f',Px];rw [dif_pos (zero_le _),hfu];exact hxu)
     (by dsimp only [H',f',Px];rw [dif_neg (by omega),dif_neg (by omega)];rw [show (⟨v'.val+(r3-1-u'.val-2),by omega⟩:Fin Hr.len)=⟨Hr.len-1,by omega⟩ from fe (by dsimp only;omega),hfv];exact hxv)
     (by dsimp only [H',f'];rw [dif_pos (zero_le _),hfu];exact huC)
     (by dsimp only [H',f'];rw [dif_neg (by omega),dif_neg (by omega),show (⟨v'.val+(r3-1-u'.val-2),by omega⟩:Fin Hr.len)=⟨Hr.len-1,by omega⟩ from fe (by dsimp only;omega),hfv];exact hvC)
     (by dsimp only [Px];exact hxC)
    rcases s5 with ⟨j,hj⟩|⟨i,h1,h2,hne,hiC⟩
    ·have:=j.isLt;exact hj.elim (fun ha=>(hP_no_uv ⟨j.val,by omega⟩).1 (by dsimp only [H',f',Px] at ha;rwa [dif_pos (zero_le _),hfu] at ha)) (fun ha=>(hP_no_uv ⟨j.val,by omega⟩).2 (by dsimp only [H',f',Px] at ha;rwa [dif_neg (by omega),dif_neg (by omega),show (⟨v'.val+(r3-1-u'.val-2),by omega⟩:Fin Hr.len)=⟨Hr.len-1,by omega⟩ from fe (by dsimp only;omega),hfv] at ha))
    ·dsimp only [H',f'] at hiC hne
     split_ifs at hiC hne with h1' h2'
     ·have:=u'.isLt;have:=v'.isLt;have:=l8;have:=m5;have hi0:i.val≠0:=fun h=>h1 (fe h);exact f9 ⟨i.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega) hiC
     ·by_cases s8:jx.val=0
      ·exact hne (by dsimp only [Px];congr 1;exact fe s8)
      ·let P1:Fin 1→V:=![P jx]
       have n2:(Finset.univ.image H.f∪Finset.univ.image P1) ⊂ (Finset.univ.image H.f∪Finset.univ.image P):=by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz=>by
         rcases Finset.mem_union.mp hz with h'|h'
         ·exact mem_union_left _ h'
         ·obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp h';fin_cases t;exact z8 (u7 _ (mem_univ _)),fun heq=>by
          have hm:P ⟨0,by omega⟩∈Finset.univ.image H.f∪Finset.univ.image P1:=by rw [heq];exact z8 (u7 _ (mem_univ _))
          rcases Finset.mem_union.mp hm with h'|h'
          ·obtain ⟨k,_,hk⟩:=Finset.mem_image.mp h';exact t9 k hk
          ·obtain ⟨t,_,ht⟩:=Finset.mem_image.mp h';fin_cases t;exact s8 (z9 (hP.1 ht))⟩
       have p5:=ih _ (hsz ▸ card_lt_card n2) H P1 T rfl
        ⟨fun p q _=>by fin_cases p;fin_cases q;rfl,fun p q=>by fin_cases p;fin_cases q;simp⟩
        hTne hTcc hHT (fun t=>by fin_cases t;exact hPT jx)
        (fun a=>by
         obtain ⟨iu,hiu⟩:=hsub_r u'
         have h1:(G.induce ((Finset.univ.image H.f∪Finset.univ.image P1:Finset V):Set V)).Reachable ⟨P1 ⟨0,by decide⟩,z8 (u7 _ (mem_univ _))⟩ ⟨H.f iu,z7 (u7 _ (mem_univ _))⟩:=SimpleGraph.Adj.reachable (show (G.induce ((Finset.univ.image H.f∪Finset.univ.image P1:Finset V):Set V)).Adj ⟨P1 ⟨0,by decide⟩,z8 (u7 _ (mem_univ _))⟩ ⟨H.f iu,z7 (u7 _ (mem_univ _))⟩ from by change G.Adj (P1 ⟨0,by decide⟩) (H.f iu);dsimp only [P1];rw [←hiu];exact hu'_adj)
         exact h1.trans (w9 H (fun t=>z7 (u7 _ (mem_univ _))) iu a))
        u v huv (m2 jx le_rfl u) (m2 jx le_rfl v) huC hvC hiC
       rcases p5 with ⟨t,ht⟩|⟨i',hi1',hi2',_,hiC'⟩
       ·fin_cases t;exact ht.elim (hP_no_uv jx).1 (hP_no_uv jx).2
       ·exact h9 i' hi1' hi2' (fun he=>t9 i' he) hiC'
     ·have:=u'.isLt;have:=v'.isLt;have:=l8;have:=m5;have t5:i.val≠r3-1:=fun h=>h2 (fe h);exact f9 ⟨v'.val+(i.val-u'.val-2),by omega⟩ (by dsimp only;omega) (by dsimp only [r3] at t5;have:=i.isLt;dsimp only [H',r3] at *;omega) hiC
private def f2 {V:Type} (G:SimpleGraph V) (T:Finset V) (L:ℕ) (p:Fin (L+1)→V):Prop:=
 IP G L p∧¬G.Adj (p ⟨0,x5 L⟩) (p ⟨L,x6 L⟩)∧
 IC G T (p ⟨0,x5 L⟩)∧IC G T (p ⟨L,x6 L⟩)∧
 ∀ i:Fin (L+1), 0 < i.val→i.val < L→p i∉T∧¬IC G T (p i)
private lemma q4 {V:Type} [DecidableEq V] (S:Finset V)
 (R:V→V→Prop) (hirr:∀ x,¬R x x) (htrans:∀ x y z,R x y→R y z→R x z)
 (hSne:S.Nonempty):∃ m∈S,∀ x∈S,¬R m x:=by
 classical
 have hgo:∀ (k:ℕ) (x:V),x∈S→(S.filter (fun y=>R x y)).card=k→
  ∃ m∈S,∀ y∈S,¬R m y:=by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih=>
   intro x hx hk
   by_cases hex:∃ y∈S,R x y
   ·obtain ⟨y,hyS,hxy⟩:=hex
    have f8:S.filter (fun z=>R y z) ⊂ S.filter (fun z=>R x z):=
     Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz=>by
      rw [mem_filter] at hz ⊢;exact ⟨hz.1,htrans x y z hxy hz.2⟩,
      fun heq=>by
       have:y∈S.filter (fun z=>R y z):=heq ▸ u4 ⟨hyS,hxy⟩
       exact hirr y (u3 this).2⟩
    have hlt:(S.filter (fun z=>R y z)).card < k:=hk ▸ card_lt_card f8
    exact ih _ hlt y hyS rfl
   ·push Not at hex;exact ⟨x,hx,hex⟩
 obtain ⟨x0,hx0⟩:=hSne
 exact hgo _ x0 hx0 rfl
private lemma x3 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) {T:Finset V} (hTne:T.Nonempty) (hTcc:y7 G T)
 (hmax:∀ z:V,z∉T→¬IC G T z→
  ∀ x y:V,IC G T x→IC G T y→G.Adj z x→G.Adj z y→x≠y→G.Adj x y)
 {L:ℕ} {p:Fin (L+1)→V} (ho:f2 G T L p)
 (h0ne:p ⟨0,x5 L⟩≠p ⟨L,x6 L⟩) :
 Even L∧4≤ L:=by
 obtain ⟨hp,hna,h0c,hLc,g1⟩:=ho
 have hL2:2≤ L:=by
  by_contra hlt
  have h01:L=0∨L=1:=by omega
  rcases h01 with h0|h1
  ·subst h0;exact h0ne rfl
  ·subst h1;exact hna ((hp.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Ol rfl))
 have f9:∀ i:Fin (L+1),p i∉T:=fun i hm=>by
  by_cases h0:i.val=0
  ·exact c8 h0c (by simpa [show i=⟨0,by omega⟩ from fe h0] using hm)
  ·by_cases hL:i.val=L
   ·exact c8 hLc (by simpa [show i=⟨L,by omega⟩ from fe hL] using hm)
   ·exact (g1 i (by omega) (by omega)).1 hm
 have ht0:tc G T p=0:=w4 hL2 fun i h1 h2=>(g1 i h1 h2).2
 have g2:Even L:=(z4 hA p T hp hTne hTcc f9 h0c hLc).elim (fun h=>h.1)
  (fun ⟨_,ho'⟩=>by rw [ht0] at ho';exact False.elim (x9 ho'))
 have g0:4≤ L:=by
  by_contra hlt
  have f8:L=2:=by rw [even_iff] at g2;omega
  subst f8
  have ⟨hzT,hzC⟩:=g1 ⟨1,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)
  exact hna (hmax (p (mk 1)) hzT hzC (p (mk 0)) (p (mk 2)) h0c hLc
   ((hp.2 ⟨1,by omega⟩ ⟨0,by omega⟩).mpr (u9 rfl))
   ((hp.2 ⟨1,by omega⟩ ⟨2,by omega⟩).mpr (Ol rfl))
   (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega))
 exact ⟨g2,g0⟩
open scoped Classical in
private lemma f3 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) {T:Finset V} (hTne:T.Nonempty) (hTcc:y7 G T)
 {n:ℕ} (hn3:3≤ n) (Z':Fin n→V)
 (hZo:∀ i:Fin n,Z' i∉T∧¬IC G T (Z' i))
 {A B:Finset V}
 (hBdef:B=Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj v (Z' i))
 (hAC:∀ u∈A,IC G T u) (hBC:∀ v∈B,IC G T v)
 (h_abi:∀ w,IC G T w→(∃ i:Fin n,G.Adj w (Z' i))→w∈A∨w∈B∨(∀ x,x∈A∨x∈B→G.Adj w x))
 {u v:V} (huA:u∈A) (hvA:v∈A)
 (huZ:G.Adj u (Z' ⟨0,by omega⟩)) (hvZ:G.Adj v (Z' ⟨0,by omega⟩))
 {p q rv sv:ℕ} (hrv2:2≤ rv) (hrvp:rv < p) (hsv2:2≤ sv) (hsvq:sv < q)
 {Pu:Fin (p+1)→V} {Pv:Fin (q+1)→V}
 (hPu:IP G p Pu) (hPv:IP G q Pv)
 (hPu0:Pu ⟨0,by omega⟩=u) (hPu1:Pu ⟨1,by omega⟩=v)
 (hPv0:Pv ⟨0,by omega⟩=v) (hPv1:Pv ⟨1,by omega⟩=u)
 (hPvq:Pv ⟨q,by omega⟩∈B)
 (hnAv:∀ j:Fin (q+1), 2≤ j.val→Pv j∉A)
 (hnTu:∀ i:Fin (p+1), 2≤ i.val→Pu i∉T)
 (hnTv:∀ j:Fin (q+1), 2≤ j.val→Pv j∉T)
 (hH_ev:Even (rv+sv))
 (ht_adj:G.Adj (Pu ⟨rv,by omega⟩) (Pv ⟨sv+1,by omega⟩))
 (ht_max:∀ k:ℕ,sv+1 < k→(hk:k≤ q)→¬G.Adj (Pu ⟨rv,by omega⟩) (Pv ⟨k,by omega⟩))
 (hno_cross:∀ i j:ℕ, 1≤ i→(hi:i < rv)→1≤ j→(hj:j < q+1)→¬(i=1∧j=1)→¬G.Adj (Pu ⟨i,by omega⟩) (Pv ⟨j,hj⟩))
 (hno_eq_uv:∀ i j:ℕ, 1≤ i→(hi:i≤ rv)→1≤ j→(hj:j≤ q)→Pu ⟨i,by omega⟩≠Pv ⟨j,by omega⟩)
 (hzp2:G.Adj (Z' ⟨0,by omega⟩) (Pv ⟨2,by omega⟩))
 (hCPu2:IC G T (Pu ⟨2,by omega⟩))
 (hcnu:∀ i:ℕ, 3≤ i→(hi2:i≤ rv)→¬IC G T (Pu ⟨i,by omega⟩))
 (hcnv:∀ k:ℕ, 2≤ k→(hk2:k≤ sv)→¬IC G T (Pv ⟨k,by omega⟩))
 (hznu:∀ i:ℕ, 2≤ i→(hi2:i≤ rv)→¬G.Adj (Z' ⟨0,by omega⟩) (Pu ⟨i,by omega⟩))
 (hznv:∀ k:ℕ, 3≤ k→(hk2:k≤ sv)→¬G.Adj (Z' ⟨0,by omega⟩) (Pv ⟨k,by omega⟩))
 (hzxu:∀ i:ℕ, 2≤ i→(hi2:i≤ rv)→Z' ⟨0,by omega⟩≠Pu ⟨i,by omega⟩)
 (hzxh:∀ k:ℕ, 2≤ k→(hk2:k≤ sv)→Z' ⟨0,by omega⟩≠Pv ⟨k,by omega⟩) :
 False:=by
 classical
 have h9:IsBerge G:=y4 hA
 have l0:∀ {x},x∈B→x∈Finset.univ.filter fun w=>IC G T w∧G.Adj w (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj w (Z' i):=fun hx=>hBdef ▸ hx
 obtain ⟨m,hmC,g4⟩:=w5 (IC G T) (fun t':Fin (q-2+1)=>Pv (mk (2+t'.val)))
  ⟨⟨q-2,by omega⟩,(ca Pv (fe (by dsimp only;omega)):Pv ⟨q,by omega⟩=Pv ⟨2+(q-2),by omega⟩) ▸ hBC _ hPvq⟩
 let mv:=2+m.val
 have g5:mv=2+m.val:=rfl
 have g1:mv≤ q:=by have:=m.isLt;omega
 have f9:sv < mv:=by by_contra hle;exact hcnv mv (by omega) (by omega) hmC
 have l2:Odd mv:=by
  have l1:=b7 hPv (a:=1) (b:=mv) (by omega) g1
  have ht0:tc G T (fun t':Fin (mv-1+1)=>Pv (mk (1+t'.val)))=0:=
   w4 (by omega) fun t' ht1 ht2 hc=>
    g4 ⟨t'.val-1,by omega⟩ (by dsimp only;omega)
     ((ca Pv (fe (by dsimp only;omega)):Pv ⟨1+t'.val,by omega⟩=Pv ⟨2+(t'.val-1),by omega⟩) ▸ hc)
  exact (z4 hA _ T l1 hTne hTcc (fun t'=>by
   by_cases h0:t'.val=0
   ·rw [show Pv ⟨1+t'.val,by omega⟩=u from (ca Pv (fe (by dsimp only;omega))).trans hPv1]
    exact c8 (hAC u huA)
   ·exact hnTv _ (by dsimp only;omega))
   (by dsimp only;rw [show Pv ⟨1+0,by omega⟩=u from (ca Pv (fe rfl)).trans hPv1];exact hAC u huA)
   (by dsimp only;exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨mv,by omega⟩=Pv ⟨1+(mv-1),by omega⟩) ▸ hmC)).elim
   (fun ⟨he,_⟩=>by rw [even_iff] at he;rw [odd_iff];omega)
   (fun ⟨_,ho⟩=>by rw [ht0] at ho;exact False.elim (x9 ho))
 have l5:¬G.Adj (Z' ⟨0,by omega⟩) (Pv ⟨mv,by omega⟩):=fun ha=>by
  rcases h_abi _ hmC ⟨⟨0,by omega⟩,ha.symm⟩ with h1|h2|h3
  ·exact hnAv ⟨mv,by omega⟩ (by dsimp only;omega) h1
  ·exact (u3 (l0 h2)).2.2.2 ⟨0,by omega⟩ (by dsimp only;omega) ha.symm
  ·have hcv:G.Adj (Pv ⟨mv,by omega⟩) (Pv ⟨0,by omega⟩):=hPv0.symm ▸ h3 v (Ol hvA)
   rw [hPv.2] at hcv;dsimp only at hcv;omega
 by_cases hex:∃ j:Fin (mv-(sv+1)+1),G.Adj (Z' (mk 0)) (Pv ⟨sv+1+j.val,by have:=j.isLt;omega⟩)
 ·obtain ⟨j0,hj0,g2⟩:=w5 (fun w=>G.Adj (Z' (mk 0)) w)
   (fun t':Fin (mv-(sv+1)+1)=>Pv ⟨sv+1+t'.val,by have:=t'.isLt;omega⟩) hex
  let jv:=sv+1+j0.val
  have g6:jv=sv+1+j0.val:=rfl
  have g0:jv < mv:=by
   by_contra hge;have he:jv=mv:=by have:=j0.isLt;omega
   exact l5 ((ca Pv (fe (by dsimp only;omega)):Pv ⟨sv+1+j0.val,by omega⟩=Pv ⟨mv,by omega⟩) ▸ hj0)
  have hsi:=c2 (b7 hPu (a:=2) (b:=rv) (by omega) (by omega))
   (b7 hPv (a:=sv+1) (b:=jv) (by omega) (by omega))
   (fun i k=>hno_eq_uv _ _ (by omega) (by omega) (by omega) (by omega))
   (fun i k=>by
    by_cases hi:i.val=rv-2
    ·rw [show Pu ⟨2+i.val,by omega⟩=Pu ⟨rv,by omega⟩ from ca Pu (fe (by dsimp only;omega))]
     by_cases hk0:k.val=0
     ·exact ⟨fun _=>⟨hi,hk0⟩,fun _=>by rw [show Pv ⟨sv+1+k.val,by omega⟩=Pv ⟨sv+1,by omega⟩ from ca Pv (fe (by dsimp only;omega))];exact ht_adj⟩
     ·exact ⟨fun ha=>False.elim (ht_max (sv+1+k.val) (by omega) (by omega) ha),fun h=>absurd h.2 hk0⟩
    ·exact ⟨fun ha=>absurd ha (hno_cross _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),fun h=>absurd h.1 hi⟩)
  have g9:∀ k:ℕ,sv+1≤ k→(hk2:k≤ jv)→Z' ⟨0,by omega⟩≠Pv ⟨k,by omega⟩:=fun k hk1 hk2 he=>by
   by_cases l8:k=sv+1
   ·exact hznu rv (by omega) le_rfl (by rw [he,show Pv ⟨k,by omega⟩=Pv ⟨sv+1,by omega⟩ from ca Pv (fe l8)];exact ht_adj.symm)
   ·exact g2 ⟨k-1-(sv+1),by omega⟩ (by dsimp only;omega)
     (by rw [he];exact (hPv.2 ⟨k,by omega⟩ ⟨sv+1+(k-1-(sv+1)),by omega⟩).mpr (Or.inr (by dsimp only;omega)))
  by_cases hje:Even jv
  ·have hcl:Odd (rv-2+(jv-(sv+1))+1+1+2):=by rw [even_iff] at hH_ev hje;rw [odd_iff];omega
   have l3:3≤ rv-2+(jv-(sv+1))+1+1:=by rw [even_iff] at hH_ev hje;omega
   have hs1:=b8 hsi v
    (fun t'=>by
     dsimp only;split_ifs with hle
     ·exact fun he=>by have:=ca Fin.val (hPu.1 (hPu1.trans he));dsimp only at this;omega
     ·exact fun he=>by have:=ca Fin.val (hPv.1 (hPv0.trans he));dsimp only at this;omega)
    (by dsimp only;rw [dif_pos (zero_le _),←hPu1,hPu.2];dsimp only;omega)
    (fun t' ht=>by
     dsimp only;split_ifs with hle
     ·rw [←hPu1,hPu.2];dsimp only;omega
     ·rw [←hPv0,hPv.2];dsimp only;omega)
   exact w3 h9 l3 hcl _ hs1 (Z' (mk 0))
    (fun t' he=>by
     dsimp only at he;split_ifs at he with h1 h2
     ·exact (hZo _).2 (he ▸ hAC v hvA)
     ·exact hzxu _ (by omega) (by omega) he
     ·exact g9 _ (by omega) (by omega) he)
    (by dsimp only;rw [dif_pos rfl];exact hvZ.symm)
    (by dsimp only;rw [dif_neg (by omega),dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨sv+1+j0.val,by omega⟩=Pv ⟨sv+1+(rv-2+(jv-(sv+1))+1+1-1-(rv-2)-1),by omega⟩) ▸ hj0)
    (fun t' ht1 ht2=>by
     dsimp only;split_ifs with h1 h2
     ·omega
     ·exact hznu _ (by omega) (by omega)
     ·exact fun ha=>g2 ⟨t'.val-1-(rv-2)-1,by omega⟩ (by dsimp only;omega)
       ha)
  ·have l6:Odd jv:=x7.mp hje
   have hlo:Odd (rv-2+(jv-(sv+1))+1+1+1):=by rw [even_iff] at hH_ev;rw [odd_iff] at l6 ⊢;omega
   have h1:=b9 hsi (Z' (mk 0))
    (fun t' he=>by
     dsimp only at he;split_ifs at he with hle
     ·exact hzxu _ (by omega) (by omega) he
     ·exact g9 _ (by omega) (by omega) he)
    (by dsimp only;rw [dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨sv+1+j0.val,by omega⟩=Pv ⟨sv+1+(rv-2+(jv-(sv+1))+1-(rv-2)-1),by omega⟩) ▸ hj0.symm)
    (fun t' ht=>by
     dsimp only;split_ifs with hle
     ·exact fun ha=>hznu _ (by omega) (by omega) ha.symm
     ·exact fun ha=>g2 ⟨t'.val-(rv-2)-1,by omega⟩ (by dsimp only;omega)
       ha.symm)
   let Pj:Fin (rv-2+(jv-(sv+1))+1+1+1+1)→V:=fun t'=>
    if h1':t'.val=rv-2+(jv-(sv+1))+1+1+1 then u
    else if h2':t'.val=rv-2+(jv-(sv+1))+1+1 then Z' (mk 0)
    else if h3':t'.val≤ rv-2 then Pu ⟨2+t'.val,by omega⟩
    else Pv ⟨sv+1+(t'.val-(rv-2)-1),by have:=t'.isLt;omega⟩
   have h2:IP G (rv-2+(jv-(sv+1))+1+1+1) Pj:=b9 h1 u
    (fun t'=>by
     split_ifs
     ·exact fun he=>(hZo _).2 (he ▸ hAC u huA)
     ·exact fun he=>by have:=ca Fin.val (hPu.1 (hPu0.trans he));dsimp only at this;omega
     ·exact fun he=>by have:=ca Fin.val (hPv.1 (hPv1.trans he));dsimp only at this;omega)
    (by rw [dif_pos rfl];exact huZ.symm)
    (fun t' ht=>by
     split_ifs with h1' h2'
     ·omega
     ·rw [←hPu0,hPu.2];dsimp only;omega
     ·rw [←hPv1,hPv.2];dsimp only;omega)
   have ht0:tc G T Pj=0:=w4 (by omega) fun t' ht1 ht2 hc=>by
    dsimp only [Pj] at hc;split_ifs at hc with h1' h2' h3'
    ·omega
    ·exact (hZo _).2 hc
    ·exact hcnu _ (by omega) (by omega) hc
    ·exact g4 ⟨sv+1+(t'.val-(rv-2)-1)-2,by omega⟩ (by dsimp only;omega)
      ((ca Pv (fe (by dsimp only;omega)):Pv ⟨sv+1+(t'.val-(rv-2)-1),by omega⟩=Pv ⟨2+(sv+1+(t'.val-(rv-2)-1)-2),by omega⟩) ▸ hc)
   exact (z4 hA Pj T h2 hTne hTcc
    (fun t'=>by
     dsimp only [Pj];split_ifs
     ·exact c8 (hAC u huA)
     ·exact (hZo _).1
     ·exact hnTu _ (by dsimp only;omega)
     ·exact hnTv _ (by dsimp only;omega))
    (by dsimp only [Pj];rw [dif_neg (by omega),dif_neg (by omega),dif_pos (zero_le _)];exact hCPu2)
    (by dsimp only [Pj];rw [dif_pos rfl];exact hAC u huA)).elim
    (fun ⟨he,_⟩=>(x7.mpr hlo) he)
    (fun ⟨_,ho⟩=>by rw [ht0] at ho;exact False.elim (x9 ho))
 ·push Not at hex
  have f8:∀ k:ℕ, 2≤ k→(hk2:k≤ mv)→Z' ⟨0,by omega⟩≠Pv ⟨k,by omega⟩:=fun k hk1 hk2 he=>by
   by_cases l7:k≤ sv
   ·exact hzxh k hk1 l7 he
   ·by_cases g7:k=sv+1
    ·exact hznu rv (by omega) le_rfl (by rw [he,show Pv ⟨k,by omega⟩=Pv ⟨sv+1,by omega⟩ from ca Pv (fe g7)];exact ht_adj.symm)
    ·exact hex ⟨k-1-(sv+1),by omega⟩
      (by rw [he];exact (hPv.2 ⟨k,by omega⟩ ⟨sv+1+(k-1-(sv+1)),by omega⟩).mpr (Or.inr (by dsimp only;omega)))
  let Pz2:Fin (mv+1)→V:=fun t'=>
   if h:t'.val=0 then v else if h1:t'.val=1 then Z' (mk 0) else Pv (mk t'.val)
  have g3:IP G mv Pz2:=by
   refine ⟨fun a b hab=>?_,fun a b=>?_⟩
   ·dsimp only [Pz2] at hab;split_ifs at hab with ha1 ha2 hb1 hb2
    ·exact fe (by omega)
    ·exact absurd hab (fun he=>(hZo _).2 (he ▸ hAC v hvA))
    ·exact absurd (ca Fin.val (hPv.1 (hPv0.trans hab))) (by dsimp only;omega)
    ·exact absurd hab.symm (fun he=>(hZo _).2 (he ▸ hAC v hvA))
    ·exact fe (by omega)
    ·exact absurd hab (f8 b.val (by omega) (by omega))
    ·exact absurd (ca Fin.val (hPv.1 (hPv0.trans hab.symm))) (by dsimp only;omega)
    ·exact absurd hab.symm (f8 a.val (by omega) (by omega))
    ·exact fe (by have:=ca Fin.val (hPv.1 hab);dsimp only at this;exact this)
   ·have g8:∀ a b:Fin (mv+1),a.val < b.val→(G.Adj (Pz2 a) (Pz2 b)↔a.val+1=b.val∨b.val+1=a.val):=fun a b hlt=>by
     dsimp only [Pz2]
     by_cases ha0:a.val=0
     ·simp only [ha0,↓reduceDIte,show b.val≠0 by omega]
      by_cases hb1:b.val=1
      ·simp only [hb1,↓reduceDIte];exact ⟨fun _=>Or.inl trivial,fun _=>hvZ⟩
      ·simp only [hb1,↓reduceDIte];rw [←hPv0,hPv.2]
     ·by_cases ha1:a.val=1
      ·simp only [ha1,show b.val≠0 by omega,show b.val≠1 by omega,↓reduceDIte]
       by_cases hb2:b.val=2
       ·exact ⟨fun _=>Ol (by omega),fun _=>(ca Pv (fe hb2.symm):Pv ⟨2,by omega⟩=Pv ⟨b.val,by omega⟩) ▸ hzp2⟩
       ·by_cases l9:b.val≤ sv
        ·exact ⟨fun h=>absurd h (hznv b.val (by omega) l9),fun h=>by omega⟩
        ·by_cases l4:b.val=mv
         ·exact ⟨fun h=>absurd ((ca Pv (fe l4):Pv ⟨b.val,by omega⟩=Pv ⟨mv,by omega⟩) ▸ h) l5,fun h=>by omega⟩
         ·exact ⟨fun h=>absurd ((ca Pv (fe (by dsimp only;omega)):Pv ⟨b.val,by omega⟩=Pv ⟨sv+1+(b.val-(sv+1)),by omega⟩) ▸ h) (hex ⟨b.val-(sv+1),by have:=b.isLt;omega⟩),fun h=>by omega⟩
      ·simp only [ha0,ha1,show b.val≠0 by omega,show b.val≠1 by omega,↓reduceDIte];rw [hPv.2]
    by_cases hab:a=b
    ·subst hab;simp
    ·rcases lt_or_gt_of_ne (fun h=>hab (fe h)) with h|h
     ·exact g8 a b h
     ·rw [G.adj_comm,g8 b a h];omega
  have ht0:tc G T Pz2=0:=w4 (by omega) fun t' ht1 ht2 hc=>by
   dsimp only [Pz2] at hc;split_ifs at hc with h0 h1
   ·omega
   ·exact (hZo _).2 hc
   ·exact g4 ⟨t'.val-2,by omega⟩ (by dsimp only;omega)
     ((ca Pv (fe (by dsimp only;omega)):Pv ⟨t'.val,by omega⟩=Pv ⟨2+(t'.val-2),by omega⟩) ▸ hc)
  exact (z4 hA Pz2 T g3 hTne hTcc
   (fun t'=>by
    dsimp only [Pz2];split_ifs
    ·exact c8 (hAC v hvA)
    ·exact (hZo _).1
    ·exact hnTv _ (by dsimp only;omega))
   (by dsimp only [Pz2];rw [dif_pos rfl];exact hAC v hvA)
   (by dsimp only [Pz2];rw [dif_neg (by omega),dif_neg (by omega)];exact hmC)).elim
   (fun ⟨he,_⟩=>(x7.mpr l2) he)
   (fun ⟨_,ho⟩=>by rw [ht0] at ho;exact False.elim (x9 ho))
open scoped Classical in
private lemma f4 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) {T:Finset V} (hTne:T.Nonempty) (hTcc:y7 G T)
 {n:ℕ} (hn3:3≤ n) (Z':Fin n→V)
 (hZo:∀ i:Fin n,Z' i∉T∧¬IC G T (Z' i))
 {A B:Finset V}
 (hBdef:B=Finset.univ.filter fun w=>IC G T w∧G.Adj w (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj w (Z' i))
 (hAC:∀ u∈A,IC G T u) (hBC:∀ v∈B,IC G T v)
 (h_abi:∀ w,IC G T w→(∃ i:Fin n,G.Adj w (Z' i))→w∈A∨w∈B∨(∀ x,x∈A∨x∈B→G.Adj w x))
 {u v:V} (huA:u∈A) (hvA:v∈A) (huZ:G.Adj u (Z' ⟨0,by omega⟩))
 {p q rv sv:ℕ} (hrv2:2≤ rv) (hrvp:rv < p) (hsv2:2≤ sv) (hsvq:sv < q)
 {Pu:Fin (p+1)→V} {Pv:Fin (q+1)→V}
 (hPu:IP G p Pu) (hPv:IP G q Pv)
 (hPu0:Pu ⟨0,by omega⟩=u) (hPu1:Pu ⟨1,by omega⟩=v)
 (hPv0:Pv ⟨0,by omega⟩=v) (hPv1:Pv ⟨1,by omega⟩=u)
 (hPvq:Pv ⟨q,by omega⟩∈B)
 (hnAv:∀ j:Fin (q+1), 2≤ j.val→Pv j∉A)
 (hnTu:∀ i:Fin (p+1), 2≤ i.val→Pu i∉T)
 (hnTv:∀ j:Fin (q+1), 2≤ j.val→Pv j∉T)
 (hH_ev:Even (rv+sv))
 (ht_adj:G.Adj (Pu ⟨rv,by omega⟩) (Pv ⟨sv+1,by omega⟩))
 (ht_max:∀ k:ℕ,sv+1 < k→(hk:k≤ q)→¬G.Adj (Pu ⟨rv,by omega⟩) (Pv ⟨k,by omega⟩))
 (hno_cross:∀ i j:ℕ, 1≤ i→(hi:i < rv)→1≤ j→(hj:j < q+1)→¬(i=1∧j=1)→¬G.Adj (Pu ⟨i,by omega⟩) (Pv ⟨j,hj⟩))
 (hno_eq_uv:∀ i j:ℕ, 1≤ i→(hi:i≤ rv)→1≤ j→(hj:j≤ q)→Pu ⟨i,by omega⟩≠Pv ⟨j,by omega⟩)
 (hzPu2:G.Adj (Z' ⟨0,by omega⟩) (Pu ⟨2,by omega⟩))
 (hznu:∀ i:ℕ, 3≤ i→(hi2:i≤ rv)→¬G.Adj (Z' ⟨0,by omega⟩) (Pu ⟨i,by omega⟩))
 (hzxu:∀ i:ℕ, 2≤ i→(hi2:i≤ rv)→Z' ⟨0,by omega⟩≠Pu ⟨i,by omega⟩)
 (hCPv2:IC G T (Pv ⟨2,by omega⟩))
 (hcnu:∀ i:ℕ, 2≤ i→(hi2:i≤ rv)→¬IC G T (Pu ⟨i,by omega⟩))
 (hcnv:∀ k:ℕ, 3≤ k→(hk2:k≤ sv)→¬IC G T (Pv ⟨k,by omega⟩)) :
 False:=by
 classical
 have g7:∀ {x},x∈B→x∈Finset.univ.filter fun w=>IC G T w∧G.Adj w (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj w (Z' i):=fun hx=>hBdef ▸ hx
 obtain ⟨m,hmC,f9⟩:=w5 (IC G T) (fun t':Fin (q-(sv+1)+1)=>Pv ⟨sv+1+t'.val,by have:=t'.isLt;omega⟩)
  ⟨⟨q-(sv+1),by omega⟩,(ca Pv (fe (by dsimp only;omega)):Pv ⟨q,by omega⟩=Pv ⟨sv+1+(q-(sv+1)),by omega⟩) ▸ hBC _ hPvq⟩
 let mv:=sv+1+m.val
 have g0:mv=sv+1+m.val:=rfl
 have f8:mv≤ q:=by have:=m.isLt;omega
 have g1:4≤ mv:=by
  by_contra hlt
  have l1:mv=3:=by omega
  have g2:sv=2:=by omega
  have g6:¬G.Adj (Z' ⟨0,by omega⟩) (Pv ⟨3,by omega⟩):=fun ha=>by
   have g5:IC G T (Pv ⟨3,by omega⟩):=(ca Pv (fe l1):Pv ⟨mv,by omega⟩=Pv ⟨3,by omega⟩) ▸ hmC
   rcases h_abi _ g5 ⟨⟨0,by omega⟩,ha.symm⟩ with h1|h2|h3
   ·exact hnAv ⟨3,by omega⟩ (by dsimp only;omega) h1
   ·exact (u3 (g7 h2)).2.2.2 ⟨0,by omega⟩ (by dsimp only;omega) ha.symm
   ·have hcv:G.Adj (Pv ⟨3,by omega⟩) (Pv ⟨0,by omega⟩):=hPv0.symm ▸ h3 v (Ol hvA)
    rw [hPv.2] at hcv;dsimp only at hcv;omega
  have hp1:=b8 (b7 hPu (a:=2) (b:=rv) (by omega) (by omega)) (Z' ⟨0,by omega⟩)
   (fun t'=>hzxu _ (by omega) (by omega))
   hzPu2
   (fun t' ht=>hznu _ (by omega) (by omega))
  have hp2:=b8 hp1 u
   (fun t'=>by
    dsimp only;split_ifs
    ·exact fun he=>(hZo _).2 (he ▸ hAC u huA)
    ·exact fun he=>by have:=ca Fin.val (hPu.1 (hPu0.trans he));dsimp only at this;omega)
   (by dsimp only;rw [dif_pos rfl];exact huZ)
   (fun t' ht=>by
    dsimp only;split_ifs
    ·omega
    ·rw [←hPu0,hPu.2];dsimp only;omega)
  let P3:Fin (rv-2+1+1+1+1)→V:=fun t'=>
   if h2:t'.val=rv-2+1+1+1 then Pv (mk 3)
   else if h0:t'.val=0 then u
   else if h1:t'.val-1=0 then Z' (mk 0)
   else Pu ⟨2+(t'.val-1-1),by have:=t'.isLt;omega⟩
  have l0:IP G (rv-2+1+1+1) P3:=b9 hp2 (Pv (mk 3))
   (fun t'=>by
    dsimp only;split_ifs
    ·exact fun he=>by have:=ca Fin.val (hPv.1 (he.trans hPv1.symm));dsimp only at this;omega
    ·exact fun he=>(hZo _).2 (he ▸ ((ca Pv (fe l1):Pv ⟨mv,by omega⟩=Pv ⟨3,by omega⟩) ▸ hmC))
    ·exact (hno_eq_uv _ _ (by omega) (by omega) (by omega) (by omega)).symm)
   (by dsimp only;rw [dif_neg (by omega),dif_neg (by omega)];exact (ca Pv (fe (by omega:sv+1=3)):Pv ⟨sv+1,by omega⟩=Pv ⟨3,by omega⟩) ▸ ((ca Pu (fe (by dsimp only;omega)):Pu ⟨rv,by omega⟩=Pu ⟨2+(rv-2+1+1-1-1),by omega⟩) ▸ ht_adj))
   (fun t' ht=>by
    dsimp only;split_ifs
    ·rw [←hPv1,hPv.2];dsimp only;omega
    ·exact g6
    ·exact fun ha=>hno_cross _ _ (by omega) (by omega) (by omega) (by omega) (by omega) ha)
  have g4:Odd (rv-2+1+1+1):=by rw [even_iff] at hH_ev;rw [odd_iff];omega
  have g8:tc G T P3=0:=w4 (by omega) fun t' ht1 ht2 hc=>by
   dsimp only [P3] at hc;split_ifs at hc
   ·omega
   ·omega
   ·exact (hZo _).2 hc
   ·exact hcnu _ (by omega) (by omega) hc
  exact (z4 hA P3 T l0 hTne hTcc
   (fun t'=>by
    dsimp only [P3];split_ifs
    ·exact c8 ((ca Pv (fe l1):Pv ⟨mv,by omega⟩=Pv ⟨3,by omega⟩) ▸ hmC)
    ·exact c8 (hAC u huA)
    ·exact (hZo _).1
    ·exact hnTu _ (by dsimp only;omega))
   (by dsimp only [P3];rw [dif_neg (by omega),dif_pos rfl];exact hAC u huA)
   (by dsimp only [P3];rw [dif_pos rfl];exact (ca Pv (fe l1):Pv ⟨mv,by omega⟩=Pv ⟨3,by omega⟩) ▸ hmC)).elim
   (fun ⟨he,_⟩=>(x7.mpr g4) he)
   (fun ⟨_,ho⟩=>by rw [g8] at ho;exact False.elim (x9 ho))
 have g9:Even mv:=by
  have h9:=b7 hPv (a:=2) (b:=mv) (by omega) f8
  have ht0:tc G T (fun t':Fin (mv-2+1)=>Pv (mk (2+t'.val)))=0:=
   w4 (by omega) fun t' ht1 ht2 hc=>by
    by_cases hle:2+t'.val≤ sv
    ·exact hcnv (2+t'.val) (by omega) hle hc
    ·exact f9 ⟨2+t'.val-(sv+1),by omega⟩ (by dsimp only;omega)
      ((ca Pv (fe (by dsimp only;omega)):Pv ⟨2+t'.val,by omega⟩=Pv ⟨sv+1+(2+t'.val-(sv+1)),by omega⟩) ▸ hc)
  exact (z4 hA _ T h9 hTne hTcc (fun t'=>hnTv _ (by dsimp only;omega))
   (by dsimp only;exact (ca Pv (fe rfl):Pv ⟨2,by omega⟩=Pv ⟨2+0,by omega⟩) ▸ hCPv2)
   (by dsimp only;exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨mv,by omega⟩=Pv ⟨2+(mv-2),by omega⟩) ▸ hmC)).elim
   (fun ⟨he,_⟩=>by rw [even_iff] at he ⊢;omega)
   (fun ⟨_,ho⟩=>by rw [ht0] at ho;exact False.elim (x9 ho))
 have hsi:=c2 (b7 hPu (a:=1) (b:=rv) (by omega) (by omega))
  (b7 hPv (a:=sv+1) (b:=mv) (by omega) f8)
  (fun i k=>hno_eq_uv _ _ (by omega) (by omega) (by omega) (by omega))
  (fun i k=>by
   by_cases hi:i.val=rv-1
   ·rw [show Pu ⟨1+i.val,by omega⟩=Pu ⟨rv,by omega⟩ from ca Pu (fe (by dsimp only;omega))]
    by_cases hk0:k.val=0
    ·exact ⟨fun _=>⟨hi,hk0⟩,fun _=>by rw [show Pv ⟨sv+1+k.val,by omega⟩=Pv ⟨sv+1,by omega⟩ from ca Pv (fe (by dsimp only;omega))];exact ht_adj⟩
    ·exact ⟨fun ha=>False.elim (ht_max (sv+1+k.val) (by omega) (by omega) ha),fun h=>absurd h.2 hk0⟩
   ·exact ⟨fun ha=>absurd ha (hno_cross _ _ (by omega) (by omega) (by omega) (by omega) (by omega)),fun h=>absurd h.1 hi⟩)
 have hlo:Odd (rv-1+(mv-(sv+1))+1):=by rw [even_iff] at hH_ev g9;rw [odd_iff];omega
 let Pseg:Fin (rv-1+(mv-(sv+1))+1+1)→V:=fun t'=>
  if hle:t'.val≤ rv-1 then Pu ⟨1+t'.val,by omega⟩ else Pv (mk (sv+1+(t'.val-(rv-1)-1)))
 have g3:IP G (rv-1+(mv-(sv+1))+1) Pseg:=hsi
 have ht0:tc G T Pseg=0:=w4 (by omega) fun t' ht1 ht2 hc=>by
  dsimp only [Pseg] at hc;split_ifs at hc with hle
  ·exact hcnu (1+t'.val) (by omega) (by omega) hc
  ·exact f9 ⟨t'.val-(rv-1)-1,by omega⟩ (by dsimp only;omega) hc
 exact (z4 hA Pseg T g3 hTne hTcc
  (fun t'=>by
   dsimp only [Pseg];split_ifs
   ·by_cases h0:t'.val=0
    ·rw [show Pu ⟨1+t'.val,by omega⟩=v from (ca Pu (fe (by dsimp only;omega))).trans hPu1];exact c8 (hAC v hvA)
    ·exact hnTu _ (by dsimp only;omega)
   ·exact hnTv _ (by dsimp only;omega))
  (by dsimp only [Pseg];rw [dif_pos (zero_le _),show Pu ⟨1+0,by omega⟩=v from (ca Pu (fe rfl)).trans hPu1];exact hAC v hvA)
  (by dsimp only [Pseg];rw [dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨mv,by omega⟩=Pv ⟨sv+1+(rv-1+(mv-(sv+1))+1-(rv-1)-1),by omega⟩) ▸ hmC)).elim
  (fun ⟨he,_⟩=>(x7.mpr hlo) he)
  (fun ⟨_,ho⟩=>by rw [ht0] at ho;exact x9 ho)
open scoped Classical in
set_option maxHeartbeats 600000 in
private lemma f5 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) {T:Finset V} (hTne:T.Nonempty) (hTcc:y7 G T)
 {n:ℕ} (hn3:3≤ n) (_hno:Odd n)
 (Z':Fin n→V)
 (hZi:Injective Z')
 (hZa:∀ i j:Fin n,G.Adj (Z' i) (Z' j)↔i.val+1=j.val∨j.val+1=i.val)
 (hZo:∀ i:Fin n,Z' i∉T∧¬IC G T (Z' i))
 (A B:Finset V)
 (hAdef:A=Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨0,by omega⟩)∧∀ i:Fin n, 0 < i.val→¬G.Adj v (Z' i))
 (hBdef:B=Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj v (Z' i))
 (hAC:∀ u∈A,IC G T u) (hBC:∀ v∈B,IC G T v)
 (hAcl:∀ u∈A,∀ u'∈A,u≠u'→G.Adj u u')
 (hBcl:∀ v∈B,∀ v'∈B,v≠v'→G.Adj v v')
 (_hAB_no:∀ u∈A,∀ v∈B,u≠v∧¬G.Adj u v)
 (h_abi:∀ w,IC G T w→(∃ i:Fin n,G.Adj w (Z' i))→w∈A∨w∈B∨(∀ x,x∈A∨x∈B→G.Adj w x))
 (h_pq:∀ (L:ℕ) (P:Fin (L+1)→V),Odd L→IP G L P→
  P ⟨0,x5 L⟩∈A→P ⟨L,x6 L⟩∈B→
  ∃ (hL3:3≤ L),Xor (P ⟨1,by omega⟩∈A) (P ⟨L-1,by omega⟩∈B)) :
 ∀ u v:V,
  (u∈A∧v∈A∧∃ (L:ℕ) (P:Fin (L+1)→V),Odd L∧∃ (hL3:3≤ L),IP G L P∧
   P ⟨0,by omega⟩=u∧P ⟨1,by omega⟩=v∧P ⟨L,by omega⟩∈B)→
  (v∈A∧u∈A∧∃ (L:ℕ) (P:Fin (L+1)→V),Odd L∧∃ (hL3:3≤ L),IP G L P∧
   P ⟨0,by omega⟩=v∧P ⟨1,by omega⟩=u∧P ⟨L,by omega⟩∈B)→False:=by
 classical
 have r3:IsBerge G:=y4 hA
 have i4:∀ {x},x∈A→x∈Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨0,by omega⟩)∧∀ i:Fin n, 0 < i.val→¬G.Adj v (Z' i):=fun hx=>hAdef ▸ hx
 have i6:∀ {x},x∈B→x∈Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj v (Z' i):=fun hx=>hBdef ▸ hx
 intro u v ⟨huA,hvA,p,Pu,hpO,hp3,hPu,hPu0,hPu1,hPup⟩ ⟨_,_,q,Pv,hqO,hq3,hPv,hPv0,hPv1,hPvq⟩
 have r7:∀ i:Fin (p+1), 2≤ i.val→Pu i∉A:=fun i hi hm=>by
  have ha:=hAcl _ huA _ hm (fun he=>by rw [←hPu0] at he;have:=z9 (hPu.1 he);dsimp only at this;omega)
  rw [←hPu0,hPu.2] at ha;dsimp only at ha;omega
 have i5:∀ j:Fin (q+1), 2≤ j.val→Pv j∉A:=fun j hj hm=>by
  have ha:=hAcl _ hvA _ hm (fun he=>by rw [←hPv0] at he;have:=z9 (hPv.1 he);dsimp only at this;omega)
  rw [←hPv0,hPv.2] at ha;dsimp only at ha;omega
 have e7:∀ i:Fin (p+1),i.val < p→Pu i∉B:=fun i hi hm=>by
  by_cases h1:i.val=p-1
  ·have ⟨_,hor⟩:=h_pq (p-2) (fun t=>Pu ⟨1+t.val,by omega⟩) (by rw [odd_iff] at hpO ⊢;omega)
    (b7 hPu (a:=1) (b:=p-1) (by omega) (by omega)) (by dsimp only;rw [hPu1];exact hvA) (by dsimp only;rw [show (⟨1+(p-2),by omega⟩:Fin (p+1))=i from fe (by dsimp only;omega)];exact hm)
   rcases hor with ⟨h2A,_⟩|⟨hp2B,_⟩
   ·exact r7 ⟨2,by omega⟩ (by dsimp only;omega) (by simpa using h2A)
   ·have ha:=hBcl _ hPup _ hp2B (fun he=>by have:=z9 (hPu.1 he);dsimp only at this;omega)
    rw [hPu.2] at ha;dsimp only at ha;omega
  ·have ha:=hBcl _ hPup _ hm (fun he=>by have:=z9 (hPu.1 he);dsimp only at this;omega)
   rw [hPu.2] at ha;dsimp only at ha;omega
 have p8:∀ j:Fin (q+1),j.val < q→Pv j∉B:=fun j hj hm=>by
  by_cases h1:j.val=q-1
  ·have ⟨_,hor⟩:=h_pq (q-2) (fun t=>Pv ⟨1+t.val,by omega⟩) (by rw [odd_iff] at hqO ⊢;omega)
    (b7 hPv (a:=1) (b:=q-1) (by omega) (by omega)) (by dsimp only;rw [hPv1];exact huA) (by dsimp only;rw [show (⟨1+(q-2),by omega⟩:Fin (q+1))=j from fe (by dsimp only;omega)];exact hm)
   rcases hor with ⟨h2A,_⟩|⟨hq2B,_⟩
   ·exact i5 ⟨2,by omega⟩ (by dsimp only;omega) (by simpa using h2A)
   ·have ha:=hBcl _ hPvq _ hq2B (fun he=>by have:=z9 (hPv.1 he);dsimp only at this;omega)
    rw [hPv.2] at ha;dsimp only at ha;omega
  ·have ha:=hBcl _ hPvq _ hm (fun he=>by have:=z9 (hPv.1 he);dsimp only at this;omega)
   rw [hPv.2] at ha;dsimp only at ha;omega
 have m0:∃ r:Fin (p+1), 2≤ r.val∧∃ s:Fin (q+1), 2≤ s.val∧G.Adj (Pu r) (Pv s):=by
  by_cases heq:Pu ⟨p,by omega⟩=Pv (mk q)
  ·exact ⟨⟨p-1,by omega⟩,by dsimp only;omega,⟨q,by omega⟩,by dsimp only;omega,heq ▸ (hPu.2 ⟨p-1,by omega⟩ ⟨p,by omega⟩).mpr (Or.inl (by dsimp only;omega))⟩
  ·exact ⟨⟨p,by omega⟩,by dsimp only;omega,⟨q,by omega⟩,by dsimp only;omega,hBcl _ hPup _ hPvq heq⟩
 obtain ⟨r,hr_hit,l6⟩:=w5 (fun z=>∃ s:Fin (q+1), 2≤ s.val∧G.Adj z (Pv s))
  (fun i:Fin (p-2+1)=>Pu ⟨2+i.val,by omega⟩)
  (by obtain ⟨r0,hr0,s0,hs0,ha⟩:=m0;exact ⟨⟨r0.val-2,by omega⟩,s0,hs0,by simpa [show 2+(r0.val-2)=r0.val by omega] using ha⟩)
 let rv:ℕ:=2+r.val
 obtain ⟨s,hs_hit,l5⟩:=w5 (fun z=>G.Adj (Pu ⟨rv,by omega⟩) z)
  (fun j:Fin (q-2+1)=>Pv (mk (2+j.val)))
  (by obtain ⟨s0,hs0,ha⟩:=hr_hit;exact ⟨⟨s0.val-2,by omega⟩,by simpa [show 2+(s0.val-2)=s0.val by omega] using ha⟩)
 let sv:ℕ:=2+s.val
 have p0:G.Adj (Pu ⟨rv,by omega⟩) (Pv (mk sv)):=hs_hit
 have f9:∀ i j:ℕ, 1≤ i→(hi:i < rv)→1≤ j→(hj:j < q+1)→¬(i=1∧j=1)→¬G.Adj (Pu ⟨i,by omega⟩) (Pv ⟨j,hj⟩):=by
  intro i j hi1 hir hj1 hjq hne11 ha
  by_cases hi2:i=1
  ·have r9:j≠1:=fun h=>hne11 ⟨hi2,h⟩
   have he:Pu ⟨i,by omega⟩=Pv ⟨0,by omega⟩:=(ca Pu (fe (show i=1 by omega))).trans (hPu1.trans hPv0.symm);rw [he,hPv.2] at ha;dsimp only at ha;omega
  ·by_cases hj2:j=1
   ·have he:Pv ⟨j,by omega⟩=Pu ⟨0,by omega⟩:=(ca Pv (fe (show j=1 by omega))).trans (hPv1.trans hPu0.symm);rw [he,hPu.2] at ha;dsimp only at ha;omega
   ·exact l6 ⟨i-2,by omega⟩ (by dsimp only;omega) ⟨⟨j,by omega⟩,by dsimp only;omega,by simpa [show 2+(i-2)=i by omega] using ha⟩
 have f8:∀ i j:ℕ, 1≤ i→(hi:i≤ rv)→1≤ j→(hj:j≤ q)→Pu ⟨i,by omega⟩≠Pv (mk j):=by
  intro i j hi1 hir hj1 hjs he
  by_cases e4:j=1
  ·have h1:Pv ⟨j,by omega⟩=Pu ⟨0,by omega⟩:=(ca Pv (fe e4)).trans (hPv1.trans hPu0.symm);rw [h1] at he;have:=z9 (hPu.1 he);dsimp only at this;omega
  ·by_cases qk:i=1
   ·have h1:Pu ⟨i,by omega⟩=Pv ⟨0,by omega⟩:=(ca Pu (fe qk)).trans (hPu1.trans hPv0.symm);rw [h1] at he;have:=z9 (hPv.1 he);dsimp only at this;omega
   ·by_cases n8:i < rv
    ·exact f9 i (j-1) hi1 n8 (by omega) (by omega) (by omega) (he.symm ▸ (hPv.2 ⟨j,by omega⟩ ⟨j-1,by omega⟩).mpr (Or.inr (by dsimp only;omega)))
    ·have he':Pu ⟨rv,by omega⟩=Pv (mk j):=(ca Pu (fe (by omega:rv=i))).trans he
     exact f9 (rv-1) j (by omega) (by omega) hj1 (by omega) (by omega) (by rw [←he'];exact (hPu.2 ⟨rv-1,by omega⟩ ⟨rv,by omega⟩).mpr (Or.inl (by dsimp only;omega)))
 let Hlen:=rv+sv
 let Hf:Fin Hlen→V:=fun k=>
  if h:k.val < rv then Pu ⟨1+k.val,by omega⟩ else Pv (mk (sv-(k.val-rv)))
 let H:IH G:={
  len:=Hlen,hlen:=by omega,f:=Hf,
  hinj:=fun x y hxy=>by
   dsimp only [Hf] at hxy;split_ifs at hxy with hx hy
   ·have:=z9 (hPu.1 hxy);dsimp only at this;exact fe (by omega)
   ·exact absurd hxy (f8 _ _ (by omega) (by omega) (by omega) (by omega))
   ·exact absurd hxy.symm (f8 _ _ (by omega) (by omega) (by omega) (by omega))
   ·have:=z9 (hPv.1 hxy);dsimp only at this;exact fe (by omega),
  hadj:=fun x y hxy=>by
   have qj:∀ x' y':Fin Hlen,x'.val < y'.val→(G.Adj (Hf x') (Hf y')↔CA Hlen x' y'):=by
    intro x' y' hlt;dsimp only [Hf,CA]
    by_cases hx:x'.val < rv
    ·simp only [hx,↓reduceDIte]
     by_cases hy:y'.val < rv
     ·simp only [hy,↓reduceDIte];rw [hPu.2];dsimp only;omega
     ·simp only [hy,↓reduceDIte]
      by_cases hxr:x'.val=rv-1
      ·by_cases qw:y'.val=rv
       ·exact ⟨fun _=>by omega,fun _=>by simpa [show 1+x'.val=rv by omega,show sv-(y'.val-rv)=sv by omega] using p0⟩
       ·exact ⟨fun ha=>by
         have ha':G.Adj (Pu ⟨rv,by omega⟩) (Pv ⟨sv-(y'.val-rv),by omega⟩):=by simpa [show 1+x'.val=rv by omega] using ha
         by_cases e4:sv-(y'.val-rv)=1
         ·rw [show Pv ⟨sv-(y'.val-rv),by omega⟩=Pv ⟨1,by omega⟩ from ca Pv (fe (by dsimp only;omega)),hPv1,show u=Pu ⟨0,by omega⟩ from hPu0.symm,hPu.2] at ha';dsimp only at ha';omega
         ·have e9:G.Adj (Pu ⟨rv,by omega⟩) (Pv ⟨2+(sv-(y'.val-rv)-2),by omega⟩):=(ca Pv (fe (by dsimp only;omega)):Pv ⟨sv-(y'.val-rv),by omega⟩=Pv ⟨2+(sv-(y'.val-rv)-2),by omega⟩) ▸ ha'
          exact absurd e9 (l5 ⟨sv-(y'.val-rv)-2,by omega⟩ (by dsimp only;omega)),fun h=>by omega⟩
      ·by_cases hx0:x'.val=0
       ·by_cases hyL:y'.val=Hlen-1
        ·exact ⟨fun _=>by omega,fun _=>by rw [show Pu ⟨1+x'.val,by omega⟩=Pu ⟨1,by omega⟩ from ca Pu (fe (by dsimp only;omega)),show Pv ⟨sv-(y'.val-rv),by omega⟩=Pv ⟨1,by omega⟩ from ca Pv (fe (by dsimp only;omega)),hPu1,hPv1];exact hAcl _ hvA _ huA (fun he=>by have:=ca Fin.val (hPu.1 (hPu1.trans (he.trans hPu0.symm)));dsimp only at this;omega)⟩
        ·exact ⟨fun ha=>absurd ha (f9 (1+x'.val) (sv-(y'.val-rv)) (by omega) (by omega) (by omega) (by omega) (by omega)),fun h=>by omega⟩
       ·exact ⟨fun ha=>absurd ha (f9 (1+x'.val) (sv-(y'.val-rv)) (by omega) (by omega) (by omega) (by omega) (by omega)),fun h=>by omega⟩
    ·simp only [hx,↓reduceDIte,show ¬(y'.val < rv) by omega];rw [hPv.2];dsimp only;omega
   rcases lt_or_gt_of_ne (fun h=>hxy (fe h)) with h|h
   ·exact qj x y h
   ·rw [G.adj_comm,qj y x h];unfold CA;omega}
 have m4:Even Hlen:=d8 r3 H
 obtain ⟨t,ht_adj,l8⟩:=w6 (fun z=>G.Adj (Pu ⟨rv,by omega⟩) z)
  (fun j:Fin (q-2+1)=>Pv (mk (2+j.val))) ⟨s,hs_hit⟩
 let tv:ℕ:=2+t.val
 have i7:sv≤ tv:=by by_contra hgt;exact l8 s (by omega) hs_hit
 have t9:(rv=p∧sv=q)∨(rv < p∧sv < q∧tv=sv+1):=by
  by_cases m6:Even (tv-sv)
  ·
   have h9:Odd (rv-1+(q-tv)+1):=by rw [even_iff] at m4 m6;rw [odd_iff] at hqO ⊢;omega
   have a7:=c2 (b7 hPu (by omega:1≤ rv) (by omega))
    (b7 hPv (by omega:tv≤ q) le_rfl)
    (fun i j he=>by
     by_cases hi:i.val=rv-1
     ·by_cases hj0:j.val=0
      ·exact False.elim (G.ne_of_adj ht_adj (by simpa [show 1+i.val=rv by omega,hj0] using he))
      ·have ha:G.Adj (Pv ⟨tv+j.val,by omega⟩) (Pv ⟨tv,by omega⟩):=by rw [←he,show Pu ⟨1+i.val,by omega⟩=Pu ⟨rv,by omega⟩ from ca Pu (fe (by dsimp only;omega))];exact ht_adj
       rw [hPv.2] at ha;dsimp only at ha
       exact f9 (rv-1) (tv+j.val) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [←he,show Pu ⟨1+i.val,by omega⟩=Pu ⟨rv,by omega⟩ from ca Pu (fe (by dsimp only;omega))];exact (hPu.2 ⟨rv-1,by omega⟩ ⟨rv,by omega⟩).mpr (Or.inl (by dsimp only;omega)))
     ·by_cases qx:1+i.val=1∧tv+j.val-1=1
      ·have e9:Pv ⟨0,by omega⟩=Pv ⟨2,by omega⟩:=hPv0.trans (hPu1.symm.trans ((ca Pu (fe (by dsimp only;omega))).trans (he.trans (ca Pv (fe (by dsimp only;omega))))))
       have:=ca Fin.val (hPv.1 e9);dsimp only at this;omega
      ·exact f9 (1+i.val) (tv+j.val-1) (by omega) (by omega) (by omega) (by omega) qx (he.symm ▸ (hPv.2 ⟨tv+j.val,by omega⟩ ⟨tv+j.val-1,by omega⟩).mpr (Or.inr (by dsimp only;omega))))
    (fun i j=>by
     by_cases hi:i.val=rv-1
     ·rw [show (⟨1+i.val,by omega⟩:Fin (p+1))=⟨rv,by omega⟩ from fe (by dsimp only;omega)]
      constructor
      ·intro ha;have:=l8 ⟨tv+j.val-2,by omega⟩;exact ⟨hi,by by_contra hj;exact this (by dsimp only;omega) ((ca Pv (fe (by dsimp only;omega)):Pv ⟨tv+j.val,by omega⟩=Pv ⟨2+(tv+j.val-2),by omega⟩) ▸ ha)⟩
      ·rintro ⟨_,hj⟩;simpa [hj] using ht_adj
     ·exact ⟨fun ha=>absurd ha (f9 (1+i.val) (tv+j.val) (by omega) (by omega) (by omega) (by omega) (by omega)),fun h=>by omega⟩)
   have ⟨_,hor⟩:=h_pq _ _ h9 a7 (by simpa [hPu1] using hvA)
    (by simp only [show ¬(rv-1+(q-tv)+1≤ rv-1) by omega,↓reduceDIte];simpa [show tv+(rv-1+(q-tv)+1-(rv-1)-1)=q by omega] using hPvq)
   have hrp:rv=p:=by
    rcases hor with ⟨h1,_⟩|⟨h2,_⟩
    ·exfalso;exact r7 ⟨2,by omega⟩ (by dsimp only;omega) (by by_cases qc:1≤ rv-1;simpa [qc] using h1;omega)
    ·by_cases qf:tv < q
     ·exfalso;exact p8 ⟨q-1,by omega⟩ (by dsimp only;omega) (by dsimp only at h2;rw [dif_neg (by omega)] at h2;exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨tv+(rv-1+(q-tv)+1-1-(rv-1)-1),by omega⟩=Pv ⟨q-1,by omega⟩) ▸ h2)
     ·by_contra hne;exact e7 ⟨rv,by omega⟩ (by dsimp only;omega) (by dsimp only at h2;rw [dif_pos (by omega)] at h2;exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨1+(rv-1+(q-tv)+1-1),by omega⟩=Pu ⟨rv,by omega⟩) ▸ h2)
   have m9:Pu ⟨p,by omega⟩=Pu ⟨rv,by omega⟩:=ca Pu (fe hrp.symm)
   have m2:=b9 (b7 hPv (by omega:1≤ sv) (by omega)) (Pu ⟨p,by omega⟩)
    (fun i he=>f8 rv (1+i.val) (by omega) le_rfl (by omega) (by omega) (m9.symm.trans he))
    (by rw [show Pv ⟨1+(sv-1),by omega⟩=Pv ⟨sv,by omega⟩ from ca Pv (fe (by dsimp only;omega)),m9];exact p0.symm)
    (fun i hi ha=>by
     by_cases hi0:i.val=0
     ·rw [show Pv ⟨1+i.val,by omega⟩=Pv ⟨1,by omega⟩ from ca Pv (fe (by dsimp only;omega)),hPv1,←hPu0,hPu.2] at ha;dsimp only at ha;omega
     ·exact l5 ⟨1+i.val-2,by omega⟩ (by dsimp only;omega) (by rw [m9,show Pv ⟨1+i.val,by omega⟩=Pv ⟨2+(1+i.val-2),by omega⟩ from ca Pv (fe (by dsimp only;omega))] at ha;exact ha.symm))
   have ⟨_,hor2⟩:=h_pq _ _ (by rw [even_iff] at m4;rw [odd_iff] at hpO ⊢;omega) m2
    (by simpa [hPv1] using huA) (by simpa [hrp] using hPup)
   have qd:sv=q:=by
    rcases hor2 with ⟨h1,_⟩|⟨h2,_⟩
    ·exfalso;exact i5 ⟨2,by omega⟩ (by dsimp only;omega) (by dsimp only at h1;rw [dif_neg (by dsimp only [sv];omega)] at h1;exact (ca Pv (fe rfl):Pv ⟨1+1,by omega⟩=Pv ⟨2,by omega⟩) ▸ h1)
    ·by_contra hne;exact p8 ⟨sv,by omega⟩ (by dsimp only;omega) (by dsimp only at h2;rw [dif_neg (by dsimp only [sv];omega)] at h2;exact (ca Pv (fe (by dsimp only [sv];omega)):Pv ⟨1+(sv-1+1-1),by omega⟩=Pv ⟨sv,by omega⟩) ▸ h2)
   exact Ol ⟨hrp,qd⟩
  ·have n6:Odd (tv-sv):=x7.mp m6
   by_cases n4:tv≥ sv+3
   ·
    have m2:=b9 (b7 hPv (by omega:1≤ sv) (by omega)) (Pu ⟨rv,by omega⟩)
     (fun i he=>f8 rv (1+i.val) (by omega) le_rfl (by omega) (by omega) he)
     (by simpa [show 1+(sv-1)=sv by omega] using p0.symm)
     (fun i hi ha=>by
      by_cases h0:i.val=0
      ·rw [show Pv ⟨1+i.val,by omega⟩=Pv ⟨1,by omega⟩ from ca Pv (fe (by dsimp only;omega)),hPv1,←hPu0,hPu.2] at ha;dsimp only at ha;omega
      ·exact l5 ⟨1+i.val-2,by omega⟩ (by dsimp only;omega) (by simpa [show 2+(1+i.val-2)=1+i.val by omega] using ha.symm))
    have a7:=c2 m2 (b7 hPv (by omega:tv≤ q) le_rfl)
     (fun i j he=>by
      dsimp only at he;split_ifs at he
      ·have ha:G.Adj (Pv ⟨tv+j.val,by omega⟩) (Pv ⟨sv,by omega⟩):=by rw [←he];exact p0
       rw [hPv.2] at ha;dsimp only at ha;omega
      ·have:=z9 (hPv.1 he);dsimp only at this;omega)
     (fun i j=>by
      dsimp only;split_ifs with hi
      ·constructor
       ·intro ha;exact ⟨hi,by by_contra hj;exact l8 ⟨tv+j.val-2,by omega⟩ (by dsimp only;omega) (by simpa [show 2+(tv+j.val-2)=tv+j.val by omega] using ha)⟩
       ·rintro ⟨_,hj⟩;simpa [hj] using ht_adj
      ·rw [hPv.2];dsimp only;omega)
    have h9:Odd (sv-1+1+(q-tv)+1):=by rw [odd_iff] at n6 hqO ⊢;omega
    have ⟨_,hor⟩:=h_pq _ _ h9 a7 (by simpa [hPv1] using huA)
     (by dsimp only;rw [dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨q,by omega⟩=Pv ⟨tv+(sv-1+1+(q-tv)+1-(sv-1+1)-1),by omega⟩) ▸ hPvq)
    rcases hor with ⟨h1,_⟩|⟨h2,_⟩
    ·exfalso;exact i5 ⟨2,by omega⟩ (by dsimp only;omega) (by dsimp only at h1;rw [dif_pos (by dsimp only [sv];omega),dif_neg (by dsimp only [sv];omega)] at h1;exact (ca Pv (fe rfl):Pv ⟨1+1,by omega⟩=Pv ⟨2,by omega⟩) ▸ h1)
    ·by_cases qf:tv < q
     ·exact False.elim (p8 ⟨q-1,by omega⟩ (by dsimp only;omega) (by dsimp only at h2;rw [dif_neg (by omega)] at h2;exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨tv+(sv-1+1+(q-tv)+1-1-(sv-1+1)-1),by omega⟩=Pv ⟨q-1,by omega⟩) ▸ h2))
     ·have hrp:rv=p:=by
       by_contra hne
       exact e7 ⟨rv,by omega⟩ (by dsimp only;omega) (by dsimp only at h2;rw [dif_pos (by have:=t.isLt;dsimp only [tv];omega),dif_pos (by have:=t.isLt;dsimp only [tv,sv];omega)] at h2;exact h2)
      rw [even_iff] at m4;rw [odd_iff] at hpO hqO n6;omega
   ·have s9:tv=sv+1:=by rw [odd_iff] at n6;omega
    have qd:sv < q:=by omega
    have hrp:rv < p:=by
     by_contra hge
     have m3:rv=p:=by omega
     have m9:Pu ⟨p,by omega⟩=Pu ⟨rv,by omega⟩:=ca Pu (fe m3.symm)
     have m2:=b9 (b7 hPv (by omega:1≤ sv) (by omega)) (Pu ⟨p,by omega⟩)
      (fun i he=>f8 rv (1+i.val) (by omega) le_rfl (by omega) (by omega) (m9.symm.trans he))
      (by rw [show Pv ⟨1+(sv-1),by omega⟩=Pv ⟨sv,by omega⟩ from ca Pv (fe (by dsimp only;omega)),m9];exact p0.symm)
      (fun i hi ha=>by
       by_cases hi0:i.val=0
       ·rw [show Pv ⟨1+i.val,by omega⟩=Pv ⟨1,by omega⟩ from ca Pv (fe (by dsimp only;omega)),hPv1,←hPu0,hPu.2] at ha;dsimp only at ha;omega
       ·exact l5 ⟨1+i.val-2,by omega⟩ (by dsimp only;omega) (by rw [m9,show Pv ⟨1+i.val,by omega⟩=Pv ⟨2+(1+i.val-2),by omega⟩ from ca Pv (fe (by dsimp only;omega))] at ha;exact ha.symm))
     have ⟨_,hor2⟩:=h_pq _ _ (by rw [even_iff] at m4;rw [odd_iff] at hpO ⊢;omega) m2
      (by simpa [hPv1] using huA) (by simpa [m3] using hPup)
     rcases hor2 with ⟨h1,_⟩|⟨h2,_⟩
     ·exact i5 ⟨2,by omega⟩ (by dsimp only;omega) (by dsimp only at h1;rw [dif_neg (by dsimp only [sv];omega)] at h1;exact (ca Pv (fe rfl):Pv ⟨1+1,by omega⟩=Pv ⟨2,by omega⟩) ▸ h1)
     ·exact p8 ⟨sv,by omega⟩ (by dsimp only;omega) (by dsimp only at h2;rw [dif_neg (by dsimp only [sv];omega)] at h2;exact (ca Pv (fe (by dsimp only [sv];omega)):Pv ⟨1+(sv-1+1-1),by omega⟩=Pv ⟨sv,by omega⟩) ▸ h2)
    exact u9 ⟨hrp,qd,s9⟩
 have qv:H.f ⟨0,by dsimp only [H,Hlen];omega⟩=v:=by dsimp only [H,Hf];rw [dif_pos (by omega)];exact hPu1
 have t7:H.f ⟨Hlen-1,by dsimp only [H,Hlen];omega⟩=u:=by dsimp only [H,Hf];rw [dif_neg (by dsimp only [Hlen];omega)];exact (ca Pv (fe (by dsimp only [Hlen];omega))).trans hPv1
 have i8:∀ i:Fin Hlen,H.f i≠Z' ⟨0,by omega⟩:=fun i he=>by
  dsimp only [H,Hf] at he;split_ifs at he with h1
  ·by_cases hi0:i.val=0
   ·have heq:Pu ⟨1+i.val,by omega⟩=v:=(ca Pu (fe (by dsimp only;omega))).trans hPu1
    rw [heq] at he;exact (hZo _).2 (he ▸ hAC v hvA)
   ·have ha:G.Adj (Pu ⟨1+i.val,by omega⟩) (Pu ⟨0,by omega⟩):=by rw [he,hPu0];exact (u3 (i4 huA)).2.2.1.symm
    rw [hPu.2] at ha;dsimp only at ha;omega
  ·by_cases hiL:i.val=Hlen-1
   ·have heq:Pv ⟨sv-(i.val-rv),by omega⟩=u:=(ca Pv (fe (by dsimp only [Hlen] at *;omega))).trans hPv1
    rw [heq] at he;exact (hZo _).2 (he ▸ hAC u huA)
   ·have ha:G.Adj (Pv ⟨sv-(i.val-rv),by omega⟩) (Pv ⟨0,by omega⟩):=by rw [he,hPv0];exact (u3 (i4 hvA)).2.2.1.symm
    rw [hPv.2] at ha;dsimp only at ha;omega
 have e8:∃ i:Fin Hlen,i.val≠0∧i.val≠Hlen-1∧G.Adj (Z' (mk 0)) (H.f i):=by
  have g2:({Z' (mk 0)}:Finset V).Nonempty:=u2 _
  have g0:y7 G {Z' (mk 0)}:=c7 G _
  have n5:IC G {Z' ⟨0,by omega⟩} (Z' ⟨1,by omega⟩):=fun w hw=>by
   rw [ms hw];exact (hZa _ _).mpr (Or.inr rfl)
  have o3:(∃ i:Fin Hlen,i.val≠0∧i.val≠Hlen-1∧G.Adj (Z' (mk 0)) (H.f i)):=by
   rcases t9 with ⟨hrp,qd⟩|⟨hrp,qd,s9⟩
   ·let Pz:Fin (n-2+1)→V:=fun t=>Z' ⟨1+t.val,by omega⟩
    have n7:IP G (n-2) Pz:=⟨fun p q h=>fe (by have:=z9 (hZi h);dsimp only at this;omega),
     fun p q=>by rw [hZa];dsimp only;omega⟩
    have n3:=z2 hA _ H Pz {Z' (mk 0)} rfl n7 g2 g0
     (fun i hm=>i8 i (ms hm))
     (fun j hm=>by have:=z9 (hZi (ms hm));dsimp only at this;omega)
     (fun a=>by
      have g9:=c6 (G:=G) (D:=((Finset.univ.image H.f∪Finset.univ.image Pz:Finset V):Set V))
       (q:=Pz) (fun t=>z8 (u7 _ (mem_univ _))) n7
      have hadj:G.Adj (Pz ⟨n-2,by omega⟩) (H.f ⟨rv-1,by dsimp only [H,Hlen];omega⟩):=by
       dsimp only [Pz,H,Hf];rw [dif_pos (by omega)]
       have hp1:Pu ⟨1+(rv-1),by omega⟩=Pu ⟨p,by omega⟩:=ca Pu (fe (by dsimp only;omega))
       have hz1:Z' ⟨1+(n-2),by omega⟩=Z' ⟨n-1,by omega⟩:=ca Z' (fe (by dsimp only;omega))
       rw [hp1,hz1];exact (u3 (i6 hPup)).2.2.1.symm
      exact g9.trans ((SimpleGraph.Adj.reachable (G:=G.induce ((Finset.univ.image H.f∪Finset.univ.image Pz:Finset V):Set V)) (u:=⟨Pz ⟨n-2,by omega⟩,z8 (u7 _ (mem_univ _))⟩) (v:=⟨H.f ⟨rv-1,by dsimp only [H,Hlen];omega⟩,z7 (u7 _ (mem_univ _))⟩) hadj).trans (w9 H (fun i=>z7 (u7 _ (mem_univ _))) ⟨rv-1,by dsimp only [H,Hlen];omega⟩ a)))
     ⟨0,by dsimp only [H,Hlen];omega⟩ ⟨Hlen-1,by dsimp only [H,Hlen];omega⟩
     (by rw [qv,t7];exact hAcl _ hvA _ huA (G.ne_of_adj ((hPu.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl) |> (by rwa [hPu0,hPu1] at ·))).symm)
     (fun he=>(hZo ⟨1,by omega⟩).2 (he.trans qv ▸ hAC v hvA))
     (fun he=>(hZo ⟨1,by omega⟩).2 (he.trans t7 ▸ hAC u huA))
     (fun w hw=>by rw [ms hw,qv];exact (u3 (i4 hvA)).2.2.1)
     (fun w hw=>by rw [ms hw,t7];exact (u3 (i4 huA)).2.2.1)
     n5
    rcases n3 with ⟨j,hj⟩|⟨i,h1,h2,_,hiC⟩
    ·exfalso;rcases hj with h|h<;>[rw [qv] at h;rw [t7] at h]
     ·exact (u3 (i4 hvA)).2.2.2 ⟨1+j.val,by omega⟩ (by dsimp only;omega) h.symm
     ·exact (u3 (i4 huA)).2.2.2 ⟨1+j.val,by omega⟩ (by dsimp only;omega) h.symm
    ·exact ⟨i,fun h=>h1 (fe h),fun h=>h2 (fe h),(hiC _ (u1 _)).symm⟩
   ·have g1:tv≤ q:=by have:=t.isLt;dsimp only [tv];omega
    let D:Set V:={z|(∃ i:Fin n, 0 < i.val∧Z' i=z)∨(∃ j:Fin (q+1),tv≤ j.val∧Pv j=z)}
    have g6:(G.induce D).Reachable
     ⟨Z' ⟨1,by omega⟩,Or.inl ⟨⟨1,by omega⟩,by dsimp only;omega,rfl⟩⟩
     ⟨Pv (mk tv),u9 ⟨⟨tv,by omega⟩,le_rfl,rfl⟩⟩:=by
     have hr1:=c6 (G:=G) (D:=D)
      (q:=fun t':Fin (n-2+1)=>Z' ⟨1+t'.val,by omega⟩) (fun t'=>Or.inl ⟨⟨1+t'.val,by omega⟩,by dsimp only;omega,rfl⟩)
      ⟨fun p' q' h=>fe (by have:=z9 (hZi h);dsimp only at this;omega),fun p' q'=>by rw [hZa];dsimp only;omega⟩
     have hr2:(G.induce D).Reachable ⟨Z' ⟨n-1,by omega⟩,Or.inl ⟨⟨n-1,by omega⟩,by dsimp only;omega,rfl⟩⟩ ⟨Pv ⟨q,by omega⟩,Or.inr ⟨⟨q,by omega⟩,g1,rfl⟩⟩:=
      SimpleGraph.Adj.reachable (G:=G.induce D) (u:=⟨Z' ⟨n-1,by omega⟩,Or.inl ⟨⟨n-1,by omega⟩,by dsimp only;omega,rfl⟩⟩) (v:=⟨Pv ⟨q,by omega⟩,Or.inr ⟨⟨q,by omega⟩,g1,rfl⟩⟩) (u3 (i6 hPvq)).2.2.1.symm
     have hr3:=c6 (G:=G) (D:=D)
      (q:=fun t':Fin (q-tv+1)=>Pv ⟨q-t'.val,by omega⟩) (fun t'=>Or.inr ⟨⟨q-t'.val,by omega⟩,by dsimp only;omega,rfl⟩)
      ⟨fun p' q' h=>fe (by have:=ca Fin.val (hPv.1 h);dsimp only at this;omega),fun p' q'=>by rw [hPv.2];dsimp only;omega⟩
     have qh:(⟨Z' ⟨1+(n-2),by omega⟩,Or.inl ⟨⟨1+(n-2),by omega⟩,by dsimp only;omega,rfl⟩⟩:↥D)=⟨Z' ⟨n-1,by omega⟩,Or.inl ⟨⟨n-1,by omega⟩,by dsimp only;omega,rfl⟩⟩:=Subtype.ext (ca Z' (fe (by dsimp only;omega)))
     have h3e:(⟨Pv ⟨q-(q-tv),by omega⟩,Or.inr ⟨⟨q-(q-tv),by omega⟩,by dsimp only;omega,rfl⟩⟩:↥D)=⟨Pv ⟨tv,by omega⟩,Or.inr ⟨⟨tv,by omega⟩,le_rfl,rfl⟩⟩:=Subtype.ext (ca Pv (fe (by dsimp only;omega)))
     exact (qh ▸ hr1).trans (hr2.trans (h3e ▸ hr3))
    obtain ⟨PL,Pz,hPzD,n7,hPz0,n9⟩:=c5 (G:=G) (D:=D) (Or.inl ⟨⟨1,by omega⟩,by dsimp only;omega,rfl⟩) (Or.inr ⟨⟨tv,by omega⟩,le_rfl,rfl⟩) g6
    have n3:=z2 hA _ H Pz {Z' (mk 0)} rfl n7 g2 g0
     (fun i hm=>i8 i (ms hm))
     (fun j hm=>by
      have he:=ms hm
      rcases hPzD j with ⟨i,hi,hei⟩|⟨k,hk,hek⟩
      ·have:=z9 (hZi (hei.trans he));dsimp only at this;omega
      ·have ha:G.Adj (Pv k) (Pv ⟨0,by omega⟩):=by rw [hek.trans he,hPv0];exact (u3 (i4 hvA)).2.2.1.symm
       rw [hPv.2] at ha;dsimp only at ha;omega)
     (fun a=>by
      have hr1:=c6 (G:=G) (D:=((Finset.univ.image H.f∪Finset.univ.image Pz:Finset V):Set V))
       (q:=Pz) (fun j=>z8 (u7 _ (mem_univ _))) n7
      have hadj:G.Adj (Pz ⟨PL,by omega⟩) (H.f ⟨rv-1,by dsimp only [H,Hlen];omega⟩):=by
       rw [n9];dsimp only [H,Hf];rw [dif_pos (by omega)]
       exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨1+(rv-1),by omega⟩=Pu ⟨rv,by omega⟩) ▸ ht_adj.symm
      exact hr1.trans ((SimpleGraph.Adj.reachable (G:=G.induce ((Finset.univ.image H.f∪Finset.univ.image Pz:Finset V):Set V)) (u:=⟨Pz ⟨PL,by omega⟩,z8 (u7 _ (mem_univ _))⟩) (v:=⟨H.f ⟨rv-1,by dsimp only [H,Hlen];omega⟩,z7 (u7 _ (mem_univ _))⟩) hadj).trans (w9 H (fun i=>z7 (u7 _ (mem_univ _))) ⟨rv-1,by dsimp only [H,Hlen];omega⟩ a)))
     ⟨0,by dsimp only [H,Hlen];omega⟩ ⟨Hlen-1,by dsimp only [H,Hlen];omega⟩
     (by rw [qv,t7];exact hAcl _ hvA _ huA (G.ne_of_adj ((hPu.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl) |> (by rwa [hPu0,hPu1] at ·))).symm)
     (by rw [hPz0];exact fun he=>(hZo ⟨1,by omega⟩).2 (he.trans qv ▸ hAC v hvA))
     (by rw [hPz0];exact fun he=>(hZo ⟨1,by omega⟩).2 (he.trans t7 ▸ hAC u huA))
     (fun w hw=>by rw [ms hw,qv];exact (u3 (i4 hvA)).2.2.1)
     (fun w hw=>by rw [ms hw,t7];exact (u3 (i4 huA)).2.2.1)
     (by rw [hPz0];exact n5)
    rcases n3 with ⟨j,hj⟩|⟨i,h1,h2,_,hiC⟩
    ·exfalso;rcases hPzD j with ⟨i,hi,hei⟩|⟨k,hk,hek⟩
     ·rcases hj with h|h<;>[rw [←hei,qv] at h;rw [←hei,t7] at h]
      ·exact (u3 (i4 hvA)).2.2.2 i hi h.symm
      ·exact (u3 (i4 huA)).2.2.2 i hi h.symm
     ·rcases hj with h|h<;>[rw [←hek,qv,←hPv0,hPv.2] at h;rw [←hek,t7,←hPv1,hPv.2] at h]<;>(dsimp only at h;omega)
    ·exact ⟨i,fun h=>h1 (fe h),fun h=>h2 (fe h),(hiC _ (u1 _)).symm⟩
  exact o3
 have l2:∀ i:Fin Hlen,H.f i∉T:=fun i hm=>by
  dsimp only [H,Hf] at hm;split_ifs at hm
  ·have:=hAC _ hvA _ hm;rw [←hPu1,hPu.2] at this;dsimp only at this
   have:=hAC _ huA _ hm;rw [←hPu0,hPu.2] at this;dsimp only at this;omega
  ·have:=hAC _ huA _ hm;rw [←hPv1,hPv.2] at this;dsimp only at this
   have:=hAC _ hvA _ hm;rw [←hPv0,hPv.2] at this;dsimp only at this;omega
 have o8:IC G T (H.f ⟨rv-1,by dsimp only [H,Hlen];omega⟩)∨IC G T (H.f ⟨rv,by dsimp only [H,Hlen];omega⟩):=by
  rcases t9 with ⟨hrp,qd⟩|⟨hrp,qd,s9⟩
  ·exact Or.inl (by dsimp only [H,Hf];rw [dif_pos (by omega)];exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨p,by omega⟩=Pu ⟨1+(rv-1),by omega⟩) ▸ hBC _ hPup)
  ·let a6:=fun t:Fin (q-tv+1)=>Pv ⟨tv+t.val,by omega⟩
   have o3:=y9 hA H a6 T (b7 hPv (by omega) le_rfl) hTne hTcc
    (fun i j=>by
     dsimp only [H,Hf,a6];split_ifs with h1
     ·exact f8 _ _ (by omega) (by omega) (by omega) (by have:=j.isLt;omega)
     ·exact fun he=>by have:=z9 (hPv.1 he);dsimp only at this;omega)
    l2
    (fun j hm=>by
     have:=hAC _ hvA _ hm;rw [←hPv0,hPv.2] at this;dsimp only at this
     have:=hAC _ huA _ hm;rw [←hPv1,hPv.2] at this;dsimp only at this;omega)
    (a:=⟨rv-1,by dsimp only [H,Hlen];omega⟩) (b:=⟨rv,by dsimp only [H,Hlen];omega⟩)
    (c:=⟨0,by dsimp only [H,Hlen];omega⟩) (d:=⟨Hlen-1,by dsimp only [H,Hlen];omega⟩)
    (by dsimp only [H,Hf];rw [dif_pos (by dsimp only [rv];omega),dif_neg (by omega)];exact (ca Pu (fe (by dsimp only [rv];omega)):Pu ⟨rv,by have:=r.isLt;dsimp only [rv];omega⟩=Pu ⟨1+(rv-1),by omega⟩) ▸ (ca Pv (fe (by dsimp only [sv];omega)):Pv ⟨sv,by omega⟩=Pv ⟨sv-(rv-rv),by omega⟩) ▸ p0)
    (by rw [qv,t7];exact hAcl _ hvA _ huA (G.ne_of_adj ((hPu.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl) |> (by rwa [hPu0,hPu1] at ·))).symm)
    (by intro h;have:=z9 h;dsimp only at this;omega) (by intro h;have:=z9 h;dsimp only at this;omega)
    (by intro h;have:=z9 h;dsimp only at this;omega) (by intro h;have:=z9 h;dsimp only at this;omega)
    (fun i j=>by
     dsimp only [H,Hf,a6];split_ifs with h1
     ·constructor
      ·intro ha
       by_cases hi:i.val=rv-1
       ·exact ⟨Or.inl (fe hi),by by_contra hj;exact l8 ⟨tv+j.val-2,by omega⟩ (by dsimp only;omega) (by simpa [show 1+i.val=rv by omega,show 2+(tv+j.val-2)=tv+j.val by omega] using ha)⟩
       ·exact False.elim (f9 (1+i.val) (tv+j.val) (by omega) (by omega) (by omega) (by omega) (by omega) ha)
      ·rintro ⟨h1'|h2',hj0⟩
       ·rw [show (⟨1+i.val,by omega⟩:Fin (p+1))=⟨rv,by omega⟩ from fe (by have:=ca Fin.val h1';dsimp only [rv] at *;omega),show (⟨tv+j.val,by omega⟩:Fin (q+1))=⟨tv,by omega⟩ from fe (by dsimp only;omega)];exact ht_adj
       ·have:=ca Fin.val h2';dsimp only at this;omega
     ·rw [hPv.2];dsimp only;constructor
      ·intro ha;exact ⟨Or.inr (fe (by dsimp only;omega)),by omega⟩
      ·rintro ⟨h1'|h2',hj0⟩
       ·have:=ca Fin.val h1';dsimp only at this;omega
       ·have:=ca Fin.val h2';dsimp only at this;omega)
    (by rw [qv];exact hAC v hvA)
    (by rw [t7];exact hAC u huA)
    (by dsimp only [a6];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨q,by omega⟩=Pv ⟨tv+(q-tv),by omega⟩) ▸ hBC _ hPvq)
   exact o3
 have o6:Even (w8 G T H):=by
  rcases o8 with hc1|hc2
  ·exact z5 hA H T hTne hTcc l2
    (by
     have o0:(⟨Hlen-1,by dsimp only [H,Hlen];omega⟩:Fin H.len)≠⟨rv-1,by dsimp only [H,Hlen];omega⟩:=fun h=>by have hv:Hlen-1=rv-1:=ca Fin.val h;dsimp only [Hlen,rv,sv] at hv;omega
     rw [H.hadj _ _ o0];unfold CA;dsimp only [H,Hlen,rv,sv];omega)
    (fun h=>by have hv:Hlen-1=rv-1:=ca Fin.val h;dsimp only [Hlen,rv,sv] at hv;omega)
    (by rw [t7];exact hAC u huA) hc1
  ·exact z5 hA H T hTne hTcc l2
    (by
     have o4:(⟨0,by dsimp only [H,Hlen];omega⟩:Fin H.len)≠⟨rv,by dsimp only [H,Hlen];omega⟩:=fun h=>by have hv:0=rv:=ca Fin.val h;dsimp only [rv] at hv;omega
     rw [H.hadj _ _ o4];unfold CA;dsimp only [H,Hlen,rv,sv];omega)
    (fun h=>by have hv:0=rv:=ca Fin.val h;dsimp only [rv] at hv;omega)
    (by rw [qv];exact hAC v hvA) hc2
 have l4:Even (w8 G T H):=o6
 have m8:G.Adj (Z' ⟨0,by omega⟩) (H.f ⟨0,by dsimp only [H,Hlen];omega⟩):=by rw [qv];exact (u3 (i4 hvA)).2.2.1.symm
 have n2:G.Adj (Z' ⟨0,by omega⟩) (H.f ⟨Hlen-1,by dsimp only [H,Hlen];omega⟩):=by rw [t7];exact (u3 (i4 huA)).2.2.1.symm
 have r8:Odd (tc G T (fun i:Fin (Hlen-1+1)=>H.f ⟨i.val,by dsimp only [H,Hlen];omega⟩)):=by
  have hsp:=f1 (G:=G) (T:=T) H (by dsimp only [H,Hlen,rv,sv];omega:Hlen-1 > 0) (by dsimp only [H,Hlen,rv,sv];omega:Hlen-1 < Hlen)
  have h1:tc G T (fun i:Fin (Hlen-(Hlen-1)+1)=>H.f ⟨(Hlen-1+i.val) % Hlen,by have:=mod_lt (Hlen-1+i.val) (show 0 < Hlen by dsimp only [Hlen,rv,sv];omega);dsimp only [H];exact this⟩)=1:=by
   have t1:tc G T (fun i:Fin (Hlen-(Hlen-1)+1)=>H.f ⟨(Hlen-1+i.val) % Hlen,by have:=mod_lt (Hlen-1+i.val) (show 0 < Hlen by dsimp only [Hlen,rv,sv];omega);dsimp only [H];exact this⟩)=tc G T ![u,v]:=
    d2 (by dsimp only [Hlen,rv,sv];omega) fun i=>by
     by_cases hi0:i.val=0
     ·rw [show i=⟨0,by omega⟩ from fe hi0];exact (ca H.f (fe (by dsimp only [H,Hlen,rv,sv];rw [Nat.add_zero,x4 (by omega)]))).trans t7
     ·rw [show i=⟨1,by omega⟩ from fe (by dsimp only [Hlen,rv,sv] at *;omega)];exact (ca H.f (fe (by dsimp only [H,Hlen,rv,sv];rw [show rv+sv-1+1=rv+sv by omega,mod_self]))).trans qv
   rw [t1,d3];simp [hAC u huA,hAC v hvA]
  have s8:w8 G T H=tc G T (fun i:Fin (Hlen-1+1)=>H.f ⟨i.val,by dsimp only [H,Hlen];omega⟩)+1:=by
   rw [hsp,h1]
  rw [even_iff] at l4;rw [odd_iff];omega
 obtain ⟨xr,yr,hxy_lt,hyr_le,hzx,hzy,hznomid,m5⟩:=d7 (fun w=>G.Adj (Z' (mk 0)) w)
  (Hlen-1) (fun i:Fin (Hlen-1+1)=>H.f ⟨i.val,by dsimp only [H,Hlen];omega⟩) (by dsimp only [Hlen,rv,sv];omega) m8 n2 r8
 have qy:¬(xr=0∧yr=Hlen-1):=fun ⟨h0',hL'⟩=>by
  obtain ⟨i,hi1,hi2,qg⟩:=e8;exact hznomid i.val (by omega) (by omega) qg
 let Q:Fin (yr-xr+1)→V:=fun t=>H.f ⟨xr+t.val,by dsimp only [H,Hlen];omega⟩
 have l0:IP G (yr-xr) Q:=d9 H (by omega) (by dsimp only [H,Hlen];omega) (by dsimp only [H,Hlen];omega)
 have l7:2≤ yr-xr:=by
  by_contra hlt;have h1:yr=xr+1:=by omega
  obtain ⟨ie,h1c,ql⟩:=v7 m5
  have g7:xr≠0∨yr≠Hlen-1:=by omega
  have p4:∀ k:ℕ,(hk:k < Hlen)→k≠0→k≠Hlen-1→
   G.Adj (Z' ⟨0,by omega⟩) (H.f ⟨k,hk⟩)→IC G T (H.f ⟨k,hk⟩)→False:=fun k hk hne0 hneL hzk hkC=>by
   rcases h_abi (H.f ⟨k,hk⟩) hkC ⟨⟨0,by omega⟩,hzk.symm⟩ with hA'|hB'|hCAB
   ·have:G.Adj (H.f ⟨k,hk⟩) v∧G.Adj (H.f ⟨k,hk⟩) u:=⟨hAcl _ hA' _ hvA (fun he=>hne0 (by have:=H.hinj (he.trans qv.symm);simpa [Fin.ext_iff] using this)),
     hAcl _ hA' _ huA (fun he=>hneL (by have:=H.hinj (he.trans t7.symm);simpa [Fin.ext_iff] using this))⟩
    rw [←qv,←t7,H.hadj _ _ (fun h=>hne0 (by have:=z9 h;dsimp only at this;exact this)),H.hadj _ _ (fun h=>hneL (by have:=z9 h;dsimp only at this;exact this))] at this
    unfold CA at this;dsimp only [H,Hlen,rv,sv] at this;omega
   ·exact (u3 (i6 hB')).2.2.2 ⟨0,by omega⟩ (by dsimp only;omega) hzk.symm
   ·have:G.Adj (H.f ⟨k,hk⟩) v∧G.Adj (H.f ⟨k,hk⟩) u:=⟨hCAB v (Ol hvA),hCAB u (Ol huA)⟩
    rw [←qv,←t7,H.hadj _ _ (fun h=>hne0 (by have:=z9 h;dsimp only at this;exact this)),H.hadj _ _ (fun h=>hneL (by have:=z9 h;dsimp only at this;exact this))] at this
    unfold CA at this;dsimp only [H,Hlen,rv,sv] at this;omega
  by_cases hx0:xr=0
  ·exact p4 yr (by omega) (by omega) (by omega) hzy (by simpa [show ie.val=0 by omega,h1] using ql)
  ·exact p4 xr (by omega) hx0 (by omega) hzx (by simpa [show ie.val=0 by omega] using h1c)
 have n0:Even (yr-xr):=by
  by_contra hne;have qb:Odd (yr-xr):=x7.mp hne
  exact w3 r3 (by rw [odd_iff] at qb;omega) (by rw [odd_iff] at qb ⊢;omega) Q l0 (Z' ⟨0,by omega⟩)
   (fun t he=>i8 ⟨xr+t.val,by dsimp only [H,Hlen];omega⟩ he.symm)
   ((ca H.f (fe (by dsimp only;omega)):H.f ⟨xr,_⟩=Q ⟨0,by omega⟩) ▸ hzx)
   ((ca H.f (fe (by dsimp only;omega)):H.f ⟨yr,_⟩=Q ⟨yr-xr,by omega⟩) ▸ hzy)
   (fun t ht1 ht2=>hznomid (xr+t.val) (by omega) (by omega))
 obtain ⟨ie,hie1,i9⟩:=v7 m5
 obtain ⟨x',hx'C,m1⟩:=w5 (IC G T) Q ⟨⟨ie.val,by omega⟩,hie1⟩
 obtain ⟨y',hy'C,l3⟩:=w6 (IC G T) Q ⟨⟨ie.val+1,by omega⟩,i9⟩
 have t6:x'.val < y'.val:=by
  by_contra hge
  have:ie.val≥ x'.val:=by by_contra h;exact m1 ⟨ie.val,by omega⟩ (by dsimp only;omega) hie1
  have:ie.val+1≤ y'.val:=by by_contra h;exact l3 ⟨ie.val+1,by omega⟩ (by dsimp only;omega) i9
  omega
 let L1h:=yr-xr+2
 let H1f:Fin L1h→V:=fun t=>if h:t.val≤ yr-xr then Q ⟨t.val,by omega⟩ else Z' ⟨0,by omega⟩
 let H1:IH G:={
  len:=L1h,hlen:=by omega,f:=H1f,
  hinj:=fun p' q' hpq=>by
   dsimp only [H1f] at hpq;split_ifs at hpq with h1 h2
   ·exact fe (by have:=ca Fin.val (l0.1 hpq);dsimp only at this;exact this)
   ·exact absurd hpq (i8 _)
   ·exact absurd hpq.symm (i8 _)
   ·exact fe (by omega),
  hadj:=fun p' q' hpq=>by
   have qj:∀ x1 y1:Fin L1h,x1.val < y1.val→(G.Adj (H1f x1) (H1f y1)↔CA L1h x1 y1):=by
    intro x1 y1 hlt;dsimp only [H1f,CA]
    by_cases hx1:x1.val≤ yr-xr
    ·simp only [hx1,↓reduceDIte]
     by_cases hy1:y1.val≤ yr-xr
     ·simp only [hy1,↓reduceDIte];rw [l0.2];dsimp only;omega
     ·simp only [hy1,↓reduceDIte]
      by_cases hx0:x1.val=0
      ·exact ⟨fun _=>by omega,fun _=>by simpa [Q,hx0] using hzx.symm⟩
      ·by_cases hxL:x1.val=yr-xr
       ·exact ⟨fun _=>by dsimp only [L1h] at *;omega,fun _=>by rw [show Q ⟨x1.val,by omega⟩=H.f ⟨yr,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];exact hzy.symm⟩
       ·exact ⟨fun ha=>absurd ha.symm (hznomid (xr+x1.val) (by omega) (by omega)),fun h=>by omega⟩
    ·omega
   rcases lt_or_gt_of_ne (fun h=>hpq (fe h)) with h|h
   ·exact qj p' q' h
   ·rw [G.adj_comm,qj q' p' h];unfold CA;omega}
 have g3:∀ t:Fin L1h,H1.f t∉T:=fun t=>by
  dsimp only [H1,H1f];split_ifs;exact l2 _;exact (hZo ⟨0,by omega⟩).1
 have t4:x'.val+1=y'.val:=by
  by_contra hne
  have l9:=z5 hA H1 T hTne hTcc g3
   (a:=⟨x'.val,by dsimp only [H1,L1h];omega⟩) (b:=⟨y'.val,by dsimp only [H1,L1h];omega⟩)
   (by dsimp only [H1,H1f];rw [dif_pos (show x'.val≤ yr-xr by omega),dif_pos (show y'.val≤ yr-xr by omega),l0.2];dsimp only;omega)
   (fun h=>by have hv:=z9 h;dsimp only at hv;omega)
   (by dsimp only [H1,H1f];rw [dif_pos (show x'.val≤ yr-xr by omega)];exact hx'C)
   (by dsimp only [H1,H1f];rw [dif_pos (show y'.val≤ yr-xr by omega)];exact hy'C)
  have e6:w8 G T H1=tc G T Q:=by
   rw [x2,d6 (G:=G) (T:=T) (by dsimp only [L1h];omega:yr-xr≤ L1h)]
   have hz:tc G T (fun i:Fin (L1h-(yr-xr)+1)=>
    H1.f ⟨(yr-xr+i.val) % L1h,mod_lt _ (by dsimp only [H1,L1h];omega)⟩)=0:=by
    refine d4 fun j=>by
     rintro ⟨h1,h2⟩
     by_cases hj0:j.val=0
     ·have hm:H1.f ⟨(yr-xr+(j.val+1)) % L1h,mod_lt _ (by dsimp only [H1,L1h];omega)⟩=Z' ⟨0,by omega⟩:=by
       have p6:(yr-xr+(j.val+1)) % L1h=yr-xr+1:=by rw [hj0];exact x4 (by dsimp only [L1h];omega)
       rw [show (⟨(yr-xr+(j.val+1)) % L1h,mod_lt _ (by dsimp only [H1,L1h];omega)⟩:Fin H1.len)=⟨yr-xr+1,by dsimp only [H1,L1h];omega⟩ from fe p6]
       dsimp only [H1,H1f];rw [dif_neg (by omega)]
      exact (hZo ⟨0,by omega⟩).2 (hm ▸ h2)
     ·have hm:H1.f ⟨(yr-xr+j.val) % L1h,mod_lt _ (by dsimp only [H1,L1h];omega)⟩=Z' ⟨0,by omega⟩:=by
       have hj1:j.val=1:=by have:=j.isLt;dsimp only [L1h] at *;omega
       have p6:(yr-xr+j.val) % L1h=yr-xr+1:=by rw [hj1];exact x4 (by dsimp only [L1h];omega)
       rw [show (⟨(yr-xr+j.val) % L1h,mod_lt _ (by dsimp only [H1,L1h];omega)⟩:Fin H1.len)=⟨yr-xr+1,by dsimp only [H1,L1h];omega⟩ from fe p6]
       dsimp only [H1,H1f];rw [dif_neg (by omega)]
      exact (hZo ⟨0,by omega⟩).2 (hm ▸ h1)
   rw [hz,add_zero]
   exact d2 rfl fun i=>by
    have hlt:i.val < L1h:=by have:=i.isLt;dsimp only [L1h];omega
    dsimp only [H1,H1f]
    have a5:i.val % L1h=i.val:=x4 hlt
    rw [dif_pos (by rw [a5];exact Nat.lt_succ_iff.mp i.isLt)];exact ca Q (fe a5)
  exact (x7.mpr m5) (e6 ▸ l9)
 have o9:∀ (M:ℕ) (P0:Fin (M+1)→V) (ep:V),Odd (M+2)→IP G M P0→
  (∀ t,∃ k:Fin Hlen, 0 < k.val∧k.val < Hlen-1∧P0 t=H.f k)→
  G.Adj (P0 ⟨M,x6 M⟩) (Z' (mk 0))→
  (∀ t:Fin (M+1),t.val < M→¬G.Adj (P0 t) (Z' (mk 0)))→
  IC G T (P0 ⟨0,x5 M⟩)→
  (∀ t:Fin (M+1), 0 < t.val→¬IC G T (P0 t))→
  (ep=u∨ep=v)→
  (∀ t:Fin (M+1),¬G.Adj (P0 t) ep)→False:=by
  intro M P0 ep hMo hP0 hP0_sub hzM hzno hC0 hCno hep hP0_ne_ep
  have r6:IC G T ep:=hep.elim (fun h=>h ▸ hAC u huA) (fun h=>h ▸ hAC v hvA)
  have r2:G.Adj (Z' ⟨0,by omega⟩) ep:=hep.elim (fun h=>h ▸ (u3 (i4 huA)).2.2.1.symm) (fun h=>h ▸ (u3 (i4 hvA)).2.2.1.symm)
  have hp1:=b9 hP0 (Z' (mk 0))
   (fun t he=>by obtain ⟨k,_,_,hk⟩:=hP0_sub t;exact i8 k (hk.symm.trans he.symm))
   hzM hzno
  let P2:Fin (M+1+1+1)→V:=fun t=>if h:t.val=M+1+1 then ep else if h':t.val=M+1 then Z' ⟨0,by omega⟩ else P0 ⟨t.val,by omega⟩
  have hp2:IP G (M+1+1) P2:=b9 hp1 ep
   (fun t=>by
    split_ifs
    ·exact fun he=>(hZo _).2 (he ▸ r6)
    ·obtain ⟨k,hk1,hk2,hk⟩:=hP0_sub _
     exact fun he=>by
      rcases hep with rfl|rfl
      ·exact absurd (ca Fin.val (H.hinj (hk.symm.trans (he.symm.trans t7.symm)))) (by dsimp only;omega)
      ·exact absurd (ca Fin.val (H.hinj (hk.symm.trans (he.symm.trans qv.symm)))) (by dsimp only;omega))
   (by dsimp only;rw [dif_pos rfl];exact r2)
   (fun t ht=>by
    split_ifs with h1
    ·omega
    ·exact hP0_ne_ep _)
  have ht0:tc G T P2=0:=w4 (by omega) fun t ht0 htL hc=>by
   dsimp only [P2] at hc;split_ifs at hc with h1 h2
   ·omega
   ·exact (hZo (mk 0)).2 hc
   ·exact hCno _ (by omega) hc
  exact (z4 hA P2 T hp2 hTne hTcc
   (fun t=>by
    dsimp only [P2];split_ifs
    ·exact c8 r6
    ·exact (hZo _).1
    ·obtain ⟨k,_,_,hk⟩:=hP0_sub _;exact hk ▸ l2 k)
   (by dsimp only [P2];rw [dif_neg (by omega),dif_neg (by omega)];exact hC0)
   (by dsimp only [P2];rw [dif_pos rfl];exact r6)).elim
   (fun ⟨e,_⟩=>(x7.mpr hMo) e)
   (fun ⟨_,ho'⟩=>by rw [ht0] at ho';exact x9 ho')
 have a9:∀ k:Fin Hlen, 0 < k.val→k.val < Hlen-2→¬G.Adj (H.f k) u:=fun k hk1 hk2=>by
  rw [←t7,H.hadj _ _ (fun h=>by have hv:k.val=Hlen-1:=ca Fin.val h;omega)]
  unfold CA;dsimp only [H,Hlen];omega
 have s5:∀ k:Fin Hlen, 1 < k.val→k.val < Hlen-1→¬G.Adj (H.f k) v:=fun k hk1 hk2=>by
  rw [←qv,H.hadj _ _ (fun h=>by have hv:k.val=0:=ca Fin.val h;omega)]
  unfold CA;dsimp only [H,Hlen];omega
 have p5:∀ i:Fin (p+1), 2≤ i.val→Pu i∉T:=fun i hi hm=>by
  have h1:=hAC _ huA _ hm;have h2:=hAC _ hvA _ hm;rw [←hPu0,hPu.2] at h1;rw [←hPu1,hPu.2] at h2;dsimp only at h1 h2;omega
 have qz:∀ j:Fin (q+1), 2≤ j.val→Pv j∉T:=fun j hj hm=>by
  have h1:=hAC _ hvA _ hm;have h2:=hAC _ huA _ hm;rw [←hPv0,hPv.2] at h1;rw [←hPv1,hPv.2] at h2;dsimp only at h1 h2;omega
 by_cases qq:xr=0
 ·have p7:x'.val=0:=by by_contra t8;exact m1 ⟨0,by omega⟩ (by dsimp only;omega) (by show IC G T (H.f ⟨xr+0,_⟩);rw [show H.f ⟨xr+0,_⟩=H.f ⟨0,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega)),qv];exact hAC v hvA)
  have e5:y'.val=1:=by omega
  by_cases i3:yr=Hlen-2
  ·have t5:rv < p∧sv < q∧tv=sv+1:=t9.resolve_left fun ⟨hrp,qd⟩=>
    l3 ⟨rv,by dsimp only [Hlen] at *;omega⟩ (by dsimp only;omega) (by show IC G T (H.f ⟨xr+rv,_⟩);rw [show H.f ⟨xr+rv,_⟩=H.f ⟨rv,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];dsimp only [H,Hf];rw [dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨q,by omega⟩=Pv ⟨sv-(rv-rv),by omega⟩) ▸ hBC _ hPvq)
   have a8:G.Adj (Z' (mk 0)) (Pv (mk 2)):=by
    have h:=hzy;dsimp only [H,Hf] at h;rw [dif_neg (by dsimp only [Hlen] at *;omega)] at h
    exact (ca Pv (fe (by dsimp only [Hlen] at *;omega)):Pv ⟨sv-(yr-rv),by omega⟩=Pv ⟨2,by omega⟩) ▸ h
   have n1:IC G T (Pu ⟨2,by omega⟩):=by
    have h:IC G T (H.f ⟨xr+y'.val,by dsimp only [H,Hlen];omega⟩):=hy'C
    rw [show H.f ⟨xr+y'.val,_⟩=H.f ⟨1,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))] at h
    dsimp only [H,Hf] at h;rw [dif_pos (by dsimp only [rv];omega)] at h;exact h
   have s6:∀ i:ℕ,(hi1:3≤ i)→(hi2:i≤ rv)→¬IC G T (Pu ⟨i,by omega⟩):=fun i hi1 hi2 hc=>
    l3 ⟨i-1,by dsimp only [Hlen] at *;omega⟩ (by dsimp only;omega) (by show IC G T (H.f ⟨xr+(i-1),_⟩);rw [show H.f ⟨xr+(i-1),_⟩=H.f ⟨i-1,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];dsimp only [H,Hf];rw [dif_pos (by omega)];exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨i,by omega⟩=Pu ⟨1+(i-1),by omega⟩) ▸ hc)
   have r4:∀ k:ℕ,(hk1:2≤ k)→(hk2:k≤ sv)→¬IC G T (Pv ⟨k,by omega⟩):=fun k hk1 hk2 hc=>
    l3 ⟨rv+sv-k,by dsimp only [Hlen] at *;omega⟩ (by dsimp only;omega) (by show IC G T (H.f ⟨xr+(rv+sv-k),_⟩);rw [show H.f ⟨xr+(rv+sv-k),_⟩=H.f ⟨rv+sv-k,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];dsimp only [H,Hf];rw [dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨k,by omega⟩=Pv ⟨sv-(rv+sv-k-rv),by omega⟩) ▸ hc)
   have o5:∀ i:ℕ,(hi1:2≤ i)→(hi2:i≤ rv)→¬G.Adj (Z' ⟨0,by omega⟩) (Pu ⟨i,by omega⟩):=fun i hi1 hi2 ha=>
    hznomid (i-1) (by omega) (by dsimp only [Hlen] at *;omega) (by dsimp only [H,Hf];rw [dif_pos (by omega)];exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨i,by omega⟩=Pu ⟨1+(i-1),by omega⟩) ▸ ha)
   have r5:∀ k:ℕ,(hk1:3≤ k)→(hk2:k≤ sv)→¬G.Adj (Z' ⟨0,by omega⟩) (Pv ⟨k,by omega⟩):=fun k hk1 hk2 ha=>
    hznomid (rv+sv-k) (by omega) (by dsimp only [Hlen] at *;omega) (by dsimp only [H,Hf];rw [dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨k,by omega⟩=Pv ⟨sv-(rv+sv-k-rv),by omega⟩) ▸ ha)
   have e0:∀ i:ℕ,(hi1:2≤ i)→(hi2:i≤ rv)→Z' ⟨0,by omega⟩≠Pu ⟨i,by omega⟩:=fun i hi1 hi2 he=>
    i8 ⟨i-1,by dsimp only [H,Hlen];omega⟩ (by dsimp only [H,Hf];rw [dif_pos (by omega)];exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨i,by omega⟩=Pu ⟨1+(i-1),by omega⟩) ▸ he.symm)
   have p9:∀ k:ℕ, 2≤ k→(hk2:k≤ sv)→Z' ⟨0,by omega⟩≠Pv ⟨k,by omega⟩:=fun k hk1 hk2 he=>
    i8 ⟨rv+sv-k,by dsimp only [H,Hlen];omega⟩ (by dsimp only [H,Hf];rw [dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨k,by omega⟩=Pv ⟨sv-(rv+sv-k-rv),by omega⟩) ▸ he.symm)
   exact f3 hA hTne hTcc hn3 Z' hZo hBdef hAC hBC h_abi huA hvA
    (u3 (i4 huA)).2.2.1 (u3 (i4 hvA)).2.2.1
    (by omega) t5.1 (by omega) t5.2.1
    hPu hPv hPu0 hPu1 hPv0 hPv1 hPvq i5 p5 qz m4
    ((ca Pv (fe t5.2.2):Pv ⟨tv,by omega⟩=Pv ⟨sv+1,by omega⟩) ▸ ht_adj)
    (fun k hk1 hk2 ha=>l8 ⟨k-2,by omega⟩ (by dsimp only;omega) ((ca Pv (fe (by dsimp only;omega)):Pv ⟨k,by omega⟩=Pv ⟨2+(k-2),by omega⟩) ▸ ha))
    f9 f8 a8 n1 s6 r4 o5 r5 e0 p9
  ·exact o9 (yr-xr-1) (fun t=>Q ⟨1+t.val,by omega⟩) u (by rw [even_iff] at n0;rw [odd_iff];omega)
    ⟨fun a b h=>fe (by have:=ca Fin.val (l0.1 h);dsimp only at this;omega),fun a b=>by rw [l0.2];dsimp only;omega⟩
    (fun t=>⟨⟨xr+(1+t.val),by dsimp only [H,Hlen];omega⟩,by dsimp only;omega,by dsimp only;omega,rfl⟩)
    (by show G.Adj (H.f ⟨xr+(1+(yr-xr-1)),_⟩) _;rw [show H.f ⟨xr+(1+(yr-xr-1)),_⟩=H.f ⟨yr,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];exact hzy.symm)
    (fun t ht ha=>hznomid (xr+(1+t.val)) (by omega) (by omega) ha.symm)
    ((ca Q (fe (by dsimp only;omega)):Q y'=Q ⟨1+0,by omega⟩) ▸ hy'C)
    (fun t ht=>l3 ⟨1+t.val,by omega⟩ (by dsimp only;omega)) (Or.inl rfl)
    (fun t=>a9 ⟨xr+(1+t.val),by dsimp only [H,Hlen];omega⟩ (by dsimp only;omega) (by dsimp only;omega))
 ·by_cases e3:yr=Hlen-1
  ·have s7:y'.val=yr-xr:=by by_contra hlt;exact l3 ⟨yr-xr,by omega⟩ (by dsimp only;omega) (by show IC G T (H.f ⟨xr+(yr-xr),_⟩);rw [show H.f ⟨xr+(yr-xr),_⟩=H.f ⟨Hlen-1,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega)),t7];exact hAC u huA)
   by_cases o7:xr=1
   ·have t5:rv < p∧sv < q∧tv=sv+1:=t9.resolve_left fun ⟨hrp,qd⟩=>
     m1 ⟨rv-1-xr,by dsimp only [Hlen] at *;omega⟩ (by dsimp only;omega) (by show IC G T (H.f ⟨xr+(rv-1-xr),_⟩);rw [show H.f ⟨xr+(rv-1-xr),_⟩=H.f ⟨rv-1,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];dsimp only [H,Hf];rw [dif_pos (by omega)];exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨p,by omega⟩=Pu ⟨1+(rv-1),by omega⟩) ▸ hBC _ hPup)
    have m7:IC G T (Pv (mk 2)):=by
     have h:IC G T (H.f ⟨xr+x'.val,by dsimp only [H,Hlen];omega⟩):=hx'C
     rw [show H.f ⟨xr+x'.val,_⟩=H.f ⟨Hlen-2,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))] at h
     dsimp only [H,Hf] at h;rw [dif_neg (by dsimp only [Hlen] at *;omega)] at h
     exact (ca Pv (fe (by dsimp only [Hlen] at *;omega)):Pv ⟨sv-(Hlen-2-rv),by omega⟩=Pv ⟨2,by omega⟩) ▸ h
    have s6:∀ i:ℕ,(hi1:2≤ i)→(hi2:i≤ rv)→¬IC G T (Pu ⟨i,by omega⟩):=fun i hi1 hi2 hc=>
     m1 ⟨i-1-xr,by dsimp only [Hlen] at *;omega⟩ (by dsimp only;omega) (by show IC G T (H.f ⟨xr+(i-1-xr),_⟩);rw [show H.f ⟨xr+(i-1-xr),_⟩=H.f ⟨i-1,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];dsimp only [H,Hf];rw [dif_pos (by omega)];exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨i,by omega⟩=Pu ⟨1+(i-1),by omega⟩) ▸ hc)
    have r4:∀ k:ℕ,(hk1:3≤ k)→(hk2:k≤ sv)→¬IC G T (Pv ⟨k,by omega⟩):=fun k hk1 hk2 hc=>
     m1 ⟨rv+sv-k-xr,by dsimp only [Hlen] at *;omega⟩ (by dsimp only;omega) (by show IC G T (H.f ⟨xr+(rv+sv-k-xr),_⟩);rw [show H.f ⟨xr+(rv+sv-k-xr),_⟩=H.f ⟨rv+sv-k,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];dsimp only [H,Hf];rw [dif_neg (by omega)];exact (ca Pv (fe (by dsimp only;omega)):Pv ⟨k,by omega⟩=Pv ⟨sv-(rv+sv-k-rv),by omega⟩) ▸ hc)
    have l1:G.Adj (Z' (mk 0)) (Pu ⟨2,by omega⟩):=by
     have h:=hzx;dsimp only [H,Hf] at h;rw [dif_pos (by dsimp only [rv];omega)] at h;exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨1+xr,by omega⟩=Pu ⟨2,by omega⟩) ▸ h
    have g8:∀ i:ℕ, 3≤ i→(hi2:i≤ rv)→¬G.Adj (Z' ⟨0,by omega⟩) (Pu ⟨i,by omega⟩):=fun i hi1 hi2 ha=>
     hznomid (i-1) (by omega) (by dsimp only [Hlen] at *;omega) (by dsimp only [H,Hf];rw [dif_pos (by omega)];exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨i,by omega⟩=Pu ⟨1+(i-1),by omega⟩) ▸ ha)
    have g4:∀ i:ℕ, 2≤ i→(hi2:i≤ rv)→Z' ⟨0,by omega⟩≠Pu ⟨i,by omega⟩:=fun i hi1 hi2 he=>
     i8 ⟨i-1,by dsimp only [H,Hlen];omega⟩ (by dsimp only [H,Hf];rw [dif_pos (by omega)];exact (ca Pu (fe (by dsimp only;omega)):Pu ⟨i,by omega⟩=Pu ⟨1+(i-1),by omega⟩) ▸ he.symm)
    exact f4 hA hTne hTcc hn3 Z' hZo hBdef hAC hBC h_abi huA hvA
     (u3 (i4 huA)).2.2.1
     (by omega) t5.1 (by omega) t5.2.1
     hPu hPv hPu0 hPu1 hPv0 hPv1 hPvq i5 p5 qz m4
     ((ca Pv (fe t5.2.2):Pv ⟨tv,by omega⟩=Pv ⟨sv+1,by omega⟩) ▸ ht_adj)
     (fun k hk1 hk2 ha=>l8 ⟨k-2,by omega⟩ (by dsimp only;omega) ((ca Pv (fe (by dsimp only;omega)):Pv ⟨k,by omega⟩=Pv ⟨2+(k-2),by omega⟩) ▸ ha))
     f9 f8 l1 g8 g4 m7 s6 r4
   ·exact o9 (yr-xr-1) (fun t=>Q ⟨yr-xr-1-t.val,by omega⟩) v (by rw [even_iff] at n0;rw [odd_iff];omega)
     ⟨fun a b h=>fe (by have:=ca Fin.val (l0.1 h);dsimp only at this;omega),fun a b=>by rw [l0.2];dsimp only;omega⟩
     (fun t=>⟨⟨xr+(yr-xr-1-t.val),by dsimp only [H,Hlen];omega⟩,by dsimp only;omega,by dsimp only;omega,rfl⟩)
     (by show G.Adj (H.f ⟨xr+(yr-xr-1-(yr-xr-1)),_⟩) _;rw [show H.f ⟨xr+(yr-xr-1-(yr-xr-1)),_⟩=H.f ⟨xr,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];exact hzx.symm)
     (fun t ht ha=>hznomid (xr+(yr-xr-1-t.val)) (by omega) (by omega) ha.symm)
     ((ca Q (fe (by dsimp only;omega)):Q x'=Q ⟨yr-xr-1-0,by omega⟩) ▸ hx'C)
     (fun t ht=>m1 ⟨yr-xr-1-t.val,by omega⟩ (by dsimp only;omega)) (Or.inr rfl)
     (fun t=>s5 ⟨xr+(yr-xr-1-t.val),by dsimp only [H,Hlen];omega⟩ (by dsimp only;omega) (by dsimp only;omega))
  ·have g5:Odd (x'.val+2)∨Odd (yr-xr-y'.val+2):=by
    rw [even_iff] at n0;rw [odd_iff,odd_iff];omega
   rcases g5 with h1o|h2o
   ·exact o9 x'.val (fun t=>Q (mk (x'.val-t.val))) (if xr=1 then u else v) h1o
     ⟨fun a b h=>fe (by have:=ca Fin.val (l0.1 h);dsimp only at this;omega),fun a b=>by rw [l0.2];dsimp only;omega⟩
     (fun t=>⟨⟨xr+(x'.val-t.val),by dsimp only [H,Hlen];omega⟩,by dsimp only;omega,by dsimp only;omega,rfl⟩)
     (by show G.Adj (H.f ⟨xr+(x'.val-x'.val),_⟩) _;rw [show H.f ⟨xr+(x'.val-x'.val),_⟩=H.f ⟨xr,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];exact hzx.symm)
     (fun t ht ha=>hznomid (xr+(x'.val-t.val)) (by omega) (by omega) ha.symm)
     ((ca Q (fe (by dsimp only;omega)):Q x'=Q ⟨x'.val-0,by omega⟩) ▸ hx'C)
     (fun t ht=>m1 ⟨x'.val-t.val,by omega⟩ (by dsimp only;omega))
     (by split_ifs;exact Ol rfl;exact u9 rfl)
     (fun t=>by
      split_ifs
      ·exact a9 ⟨xr+(x'.val-t.val),by dsimp only [H,Hlen];omega⟩ (by dsimp only;omega) (by dsimp only;omega)
      ·exact s5 ⟨xr+(x'.val-t.val),by dsimp only [H,Hlen];omega⟩ (by dsimp only;omega) (by dsimp only;omega))
   ·exact o9 (yr-xr-y'.val) (fun t=>Q (mk (y'.val+t.val))) (if yr=Hlen-2 then v else u) h2o
     ⟨fun a b h=>fe (by have:=ca Fin.val (l0.1 h);dsimp only at this;omega),fun a b=>by rw [l0.2];dsimp only;omega⟩
     (fun t=>⟨⟨xr+(y'.val+t.val),by dsimp only [H,Hlen];omega⟩,by dsimp only;omega,by dsimp only;omega,rfl⟩)
     (by show G.Adj (H.f ⟨xr+(y'.val+(yr-xr-y'.val)),_⟩) _;rw [show H.f ⟨xr+(y'.val+(yr-xr-y'.val)),_⟩=H.f ⟨yr,by dsimp only [H,Hlen];omega⟩ from ca H.f (fe (by dsimp only;omega))];exact hzy.symm)
     (fun t ht ha=>hznomid (xr+(y'.val+t.val)) (by omega) (by omega) ha.symm)
     ((ca Q (fe (by dsimp only;omega)):Q y'=Q ⟨y'.val+0,by omega⟩) ▸ hy'C)
     (fun t ht=>l3 ⟨y'.val+t.val,by omega⟩ (by dsimp only;omega))
     (by split_ifs;exact u9 rfl;exact Ol rfl)
     (fun t=>by
      split_ifs
      ·exact s5 ⟨xr+(y'.val+t.val),by dsimp only [H,Hlen];omega⟩ (by dsimp only;omega) (by dsimp only;omega)
      ·exact a9 ⟨xr+(y'.val+t.val),by dsimp only [H,Hlen];omega⟩ (by dsimp only;omega) (by dsimp only;omega))
open scoped Classical in
private lemma f6 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) {T:Finset V} (hTne:T.Nonempty) (hTcc:y7 G T)
 (hmax:∀ z:V,z∉T→¬IC G T z→
  ∀ x y:V,IC G T x→IC G T y→G.Adj z x→G.Adj z y→x≠y→G.Adj x y)
 {Lmin n:ℕ} (_hLmin_e:Even Lmin) (hLmin_4:4≤ Lmin) (hn_eq:n=Lmin-1) (hn3:3≤ n) (hno:Odd n)
 (hmou:∀ (L:ℕ) (p:Fin (L+1)→V),p ⟨0,x5 L⟩≠p ⟨L,x6 L⟩→
  f2 G T L p→Lmin≤ L)
 (mkAB:(Fin n→V)→Finset V × Finset V)
 (hmkAB:mkAB=fun Z'=>
  (Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨0,by omega⟩)∧∀ i:Fin n, 0 < i.val→¬G.Adj v (Z' i),
   Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj v (Z' i)))
 (Z':Fin n→V) :
 Injective Z'→
 (∀ i j:Fin n,G.Adj (Z' i) (Z' j)↔i.val+1=j.val∨j.val+1=i.val)→
 (∀ i:Fin n,Z' i∉T∧¬IC G T (Z' i))→
 (∃ u,IC G T u∧G.Adj u (Z' ⟨0,by omega⟩)∧∀ i:Fin n, 0 < i.val→¬G.Adj u (Z' i))→
 (∃ v,IC G T v∧G.Adj v (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj v (Z' i))→
 let A:=(mkAB Z').1
 let B:=(mkAB Z').2
 A.Nonempty∧B.Nonempty∧
 (∀ u∈A,IC G T u)∧(∀ v∈B,IC G T v)∧
 (∀ u∈A,∀ u'∈A,u≠u'→G.Adj u u')∧
 (∀ v∈B,∀ v'∈B,v≠v'→G.Adj v v')∧
 (∀ u∈A,∀ v∈B,u≠v∧¬G.Adj u v)∧
 (∀ w,IC G T w→(∃ i:Fin n,G.Adj w (Z' i))→w∈A∨w∈B∨(∀ x,x∈A∨x∈B→G.Adj w x))∧
 (∀ (L:ℕ) (P:Fin (L+1)→V),Odd L→IP G L P→
  P ⟨0,x5 L⟩∈A→P ⟨L,x6 L⟩∈B→
  ∃ (hL3:3≤ L),Xor (P ⟨1,by omega⟩∈A) (P ⟨L-1,by omega⟩∈B))∧
 (∃ a∈A,∀ a'∈A,¬(∃ (L:ℕ) (P:Fin (L+1)→V),Odd L∧∃ (hL3:3≤ L),IP G L P∧
  P ⟨0,by omega⟩=a∧P ⟨1,by omega⟩=a'∧P ⟨L,by omega⟩∈B)):=by
 classical
 have t1:IsBerge G:=y4 hA
 subst hmkAB
 intro hZi hZa hZo ⟨α',hα'C,hα'0,hα'no⟩ ⟨β',hβ'C,hβ'n,hβ'no⟩ A B
 have a9:A.Nonempty:=⟨α',u4 ⟨mem_univ _,hα'C,hα'0,hα'no⟩⟩
 have e5:B.Nonempty:=⟨β',u4 ⟨mem_univ _,hβ'C,hβ'n,hβ'no⟩⟩
 have hAC:∀ u∈A,IC G T u:=fun u hu=>(u3 hu).2.1
 have hBC:∀ v∈B,IC G T v:=fun v hv=>(u3 hv).2.1
 have i8:∀ u∈A,∀ u'∈A,u≠u'→G.Adj u u':=fun u hu u' hu' hne=>
  hmax (Z' (mk 0)) (hZo _).1 (hZo _).2 u u' (hAC u hu) (hAC u' hu')
   (u3 hu).2.2.1.symm (u3 hu').2.2.1.symm hne
 have i7:∀ v∈B,∀ v'∈B,v≠v'→G.Adj v v':=fun v hv v' hv' hne=>
  hmax (Z' (mk (n-1))) (hZo _).1 (hZo _).2 v v' (hBC v hv) (hBC v' hv')
   (u3 hv).2.2.1.symm (u3 hv').2.2.1.symm hne
 have m4:∀ u∈A,∀ v∈B,u≠v∧¬G.Adj u v:=fun u hu v hv=>by
  have hu':=u3 hu
  have hv':=u3 hv
  have hne:u≠v:=fun he=>by
   rw [he] at hu'
   exact hu'.2.2.2 ⟨n-1,by omega⟩ (by dsimp only;omega) hv'.2.2.1
  refine ⟨hne,fun ha=>?_⟩
  let Zp:Fin (n-1+1)→V:=fun i=>Z' ⟨i.val,by omega⟩
  have qy:IP G (n-1) Zp:=⟨fun i j h=>fe (by have hv:=ca Fin.val (hZi h);dsimp only at hv;exact hv),fun i j=>hZa _ _⟩
  exact v2 t1 (by omega) (by rw [odd_iff] at hno ⊢;omega) Zp qy u v hne ha
   (fun i he=>(hZo _).2 (he ▸ hu'.2.1))
   (fun i he=>(hZo _).2 (he ▸ hv'.2.1))
   hu'.2.2.1 hv'.2.2.1
   (fun i hi=>hu'.2.2.2 ⟨i.val,by omega⟩ hi)
   (fun i hi=>hv'.2.2.2 ⟨i.val,by omega⟩ hi)
 have p6:∀ w,IC G T w→(∃ i:Fin n,G.Adj w (Z' i))→
  w∈A∨w∈B∨(∀ x,x∈A∨x∈B→G.Adj w x):=by
  intro w hwC hwZ
  by_cases n2:∀ x∈A,G.Adj w x
  ·by_cases n3:∀ x∈B,G.Adj w x
   ·exact u9 (u9 fun x hx=>hx.elim (n2 x) (n3 x))
   ·push Not at n3;obtain ⟨v,hvB,hwv⟩:=n3
    by_cases e6:w=v
    ·exact u9 (Ol (e6 ▸ hvB))
    ·obtain ⟨i,hi,r7⟩:=w6 (fun z=>G.Adj w z) (fun t:Fin (n-1+1)=>Z' (mk t.val)) (by
      obtain ⟨j,hj⟩:=hwZ;exact ⟨⟨j.val,by have:=j.isLt;omega⟩,hj⟩)
     have i4:i.val=0:=by
      by_contra a7
      let op:Fin (n-1-i.val+1+1+1)→V:=fun t=>
       if h1:t.val=0 then w
       else if h2:t.val=n-1-i.val+2 then v
       else Z' (mk (i.val+(t.val-1)))
      have p4:IP G (n-1-i.val) (fun t:Fin (n-1-i.val+1)=>Z' (mk (i.val+t.val))):=
       ⟨fun p q h=>fe (by have:=z9 (hZi h);dsimp only at this;omega),
        fun p q=>by rw [hZa];dsimp only;omega⟩
      have t7:=b8 p4 w (fun t he=>(hZo _).2 (he ▸ hwC)) hi
       (fun t ht ha=>r7 ⟨i.val+t.val,by omega⟩ (by dsimp only;omega) ha)
      have t4:=b9 t7 v
       (fun t=>by dsimp only;split_ifs;exact Ne.symm e6;exact fun he=>(hZo _).2 (he ▸ hBC v hvB))
       (by
        simp only [show n-1-i.val+1≠0 by omega,↓reduceDIte]
        simpa [show i.val+(n-1-i.val)=n-1 by omega] using (u3 hvB).2.2.1.symm)
       (fun t ht=>by
        dsimp only;split_ifs with h0
        ·exact hwv
        ·exact fun ha=>(u3 hvB).2.2.2 ⟨i.val+(t.val-1),by omega⟩ (by dsimp only;omega) ha.symm)
      have hle:=hmou (n-1-i.val+1+1) _ (by simp;exact e6)
       ⟨t4,by simp [hwv],by simp [hwC],by simp [hBC v hvB],
        fun t ht1 ht2=>by dsimp only;split_ifs<;>(try omega);exact hZo _⟩
      omega
     exact Or.inl (u4 ⟨mem_univ _,hwC,by simpa [i4] using hi,
      fun j hj ha=>by have:=r7 ⟨j.val,by omega⟩ (by dsimp only;omega);exact this ha⟩)
  ·push Not at n2;obtain ⟨u,huA,hwu⟩:=n2
   by_cases e6:w=u
   ·exact Ol (e6 ▸ huA)
   ·obtain ⟨i,hi,r9⟩:=w5 (fun z=>G.Adj w z) (fun t:Fin (n-1+1)=>Z' (mk t.val)) (by
     obtain ⟨j,hj⟩:=hwZ;exact ⟨⟨j.val,by omega⟩,hj⟩)
    have e8:i.val=n-1:=by
     by_contra hlt
     have hu1:=b8
      (⟨fun p q h=>fe (by have hv:=ca Fin.val (hZi h);dsimp only at hv;exact hv),fun p q=>hZa _ _⟩ :
       IP G i.val (fun t:Fin (i.val+1)=>Z' (mk t.val)))
      u (fun t he=>(hZo _).2 (he ▸ hAC u huA)) (u3 huA).2.2.1
      (fun t ht=>(u3 huA).2.2.2 ⟨t.val,by omega⟩ ht)
     have hu2:=b9 hu1 w
      (fun t=>by dsimp only;split_ifs;exact e6;exact fun he=>(hZo _).2 (he ▸ hwC))
      (by simp only [show i.val+1≠0 by omega,↓reduceDIte];simpa using hi.symm)
      (fun t ht=>by
       dsimp only;split_ifs with h0
       ·exact fun ha=>hwu ha.symm
       ·exact fun ha=>r9 ⟨t.val-1,by omega⟩ (by dsimp only;omega) ha.symm)
     have hle:=hmou (i.val+1+1) _ (by simp;exact Ne.symm e6)
      ⟨hu2,by simp;exact fun ha=>hwu ha.symm,by simp [hAC u huA],by simp [hwC],
       fun t ht1 ht2=>by dsimp only;split_ifs<;>(try omega);exact hZo _⟩
     omega
    exact Or.inr (Or.inl (u4 ⟨mem_univ _,hwC,by simpa [e8] using hi,
     fun j hj ha=>r9 ⟨j.val,by omega⟩ (by dsimp only;omega) ha⟩))
 have s9:∀ (L:ℕ) (P:Fin (L+1)→V),Odd L→IP G L P→
  P ⟨0,x5 L⟩∈A→P ⟨L,x6 L⟩∈B→
  ∃ (hL3:3≤ L),Xor (P ⟨1,by omega⟩∈A) (P ⟨L-1,by omega⟩∈B):=by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih=>
   intro P hLo hP hP0 hPL
   have hL3:3≤ L:=by
    by_contra hlt
    have h1:L=1:=by rw [odd_iff] at hLo;omega
    subst h1;exact (m4 _ hP0 _ hPL).2 ((hP.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Ol rfl))
   refine ⟨hL3,?_⟩
   have n8:∀ i:Fin (L+1),P i∉T:=fun i hm=>by
    by_cases h0:i.val=0
    ·exact c8 (hAC _ hP0) (by simpa [show i=⟨0,by omega⟩ from fe h0] using hm)
    ·by_cases hL:i.val=L
     ·exact c8 (hBC _ hPL) (by simpa [show i=⟨L,by omega⟩ from fe hL] using hm)
     ·have ha1:G.Adj (P i) (P ⟨0,by omega⟩):=hAC _ hP0 _ hm |>.symm
      have ha2:G.Adj (P i) (P ⟨L,by omega⟩):=hBC _ hPL _ hm |>.symm
      rw [hP.2] at ha1 ha2;dsimp only at ha1 ha2;omega
   have l3:∀ i:Fin (L+1),¬(∀ x,x∈A∨x∈B→G.Adj (P i) x):=fun i hall=>by
    have ha1:=hall _ (Ol hP0);have ha2:=hall _ (u9 hPL)
    rw [hP.2] at ha1 ha2;dsimp only at ha1 ha2;omega
   have g0:P ⟨1,by omega⟩∈A∨P ⟨L-1,by omega⟩∈B:=by
    by_contra l4;push Not at l4
    obtain ⟨hnA,o7⟩:=l4
    have m6:∀ (t:Fin (L+1)) (i:Fin n),IC G T (P t)→G.Adj (P t) (Z' i)→
     (t.val=0∧i.val=0)∨(t.val=L∧i.val=n-1):=by
     intro t i htC hti
     have t9:=p6 (P t) htC ⟨i,hti⟩
     rcases t9 with hA'|hB'|hCAB
     ·have i3:t.val=0∨t.val=1:=by
       by_contra hno';push Not at hno'
       have ha:=i8 _ hP0 _ hA' (fun he=>by have:=z9 (hP.1 he);dsimp only at this;omega)
       rw [hP.2] at ha;dsimp only at ha;omega
      rcases i3 with h0|h1
      ·refine Or.inl ⟨h0,?_⟩;by_contra hi0;exact (u3 hP0).2.2.2 i (by omega) (by simpa [show t=⟨0,by omega⟩ from fe h0] using hti)
      ·exact absurd (by simpa [show t=⟨1,by omega⟩ from fe h1] using hA') hnA
     ·have t8:t.val=L∨t.val=L-1:=by
       by_contra hno';push Not at hno'
       have ha:=i7 _ hPL _ hB' (fun he=>by have:=z9 (hP.1 he);dsimp only at this;omega)
       rw [hP.2] at ha;dsimp only at ha;omega
      rcases t8 with hL'|hL1
      ·refine Or.inr ⟨hL',?_⟩;by_contra o8;exact (u3 hPL).2.2.2 i (by omega) (by simpa [show t=⟨L,by omega⟩ from fe hL'] using hti)
      ·exact absurd (by simpa [show t=⟨L-1,by omega⟩ from fe hL1] using hB') o7
     ·exact False.elim (l3 t hCAB)
    let n4:V→Prop:=fun z=>∃ i:Fin n,G.Adj z (Z' i)
    have p8:n4 (P ⟨0,by omega⟩):=⟨⟨0,by omega⟩,(u3 hP0).2.2.1⟩
    have r2:n4 (P ⟨L,by omega⟩):=⟨⟨n-1,by omega⟩,(u3 hPL).2.2.1⟩
    have n5:∃ t:Fin (L+1), 0 < t.val∧t.val < L∧n4 (P t):=by
     by_contra r6;push Not at r6
     have l1:∀ (t:Fin (L+1)) (i:Fin n),P t≠Z' i:=fun t i he=>by
      by_cases h0:t.val=0
      ·exact (hZo i).2 (he ▸ (show P t=P ⟨0,by omega⟩ by congr 1;exact fe h0) ▸ hAC _ hP0)
      ·by_cases hL':t.val=L
       ·exact (hZo i).2 (he ▸ (show P t=P ⟨L,by omega⟩ by congr 1;exact fe hL') ▸ hBC _ hPL)
       ·by_cases hi0:i.val=0
        ·exact r6 t (by omega) (by omega) ⟨⟨1,by omega⟩,by rw [he,hZa];dsimp only;omega⟩
        ·exact r6 t (by omega) (by omega) ⟨⟨i.val-1,by omega⟩,by rw [he,hZa];dsimp only;omega⟩
     let f:Fin (L+n+1)→V:=fun i=>
      if h:i.val≤ L then P ⟨i.val,by omega⟩ else Z' (mk (n-1-(i.val-L-1)))
     have m7:Injective f:=fun p q hpq=>by
      dsimp only [f] at hpq;split_ifs at hpq with h1 h2
      ·exact fe (by have hv:=ca Fin.val (hP.1 hpq);dsimp only at hv;exact hv)
      ·exact absurd hpq (l1 _ _)
      ·exact absurd hpq.symm (l1 _ _)
      ·have:=z9 (hZi hpq);dsimp only at this;exact fe (by omega)
     refine j3 t1 (by omega) (by rw [odd_iff] at hLo hno ⊢;omega) f m7 fun p q hpq=>?_
     have e9:∀ x y:Fin (L+n+1),x.val < y.val→(G.Adj (f x) (f y)↔CA (L+n+1) x y):=by
      intro x y hlt;dsimp only [f,CA]
      by_cases hx:x.val≤ L
      ·simp only [hx,↓reduceDIte]
       by_cases hy:y.val≤ L
       ·simp only [hy,↓reduceDIte];rw [hP.2];dsimp only;omega
       ·simp only [hy,↓reduceDIte]
        by_cases hx0:x.val=0
        ·rw [show (⟨x.val,by omega⟩:Fin (L+1))=⟨0,by omega⟩ from fe hx0]
         constructor
         ·intro ha;by_contra hno';exact (u3 hP0).2.2.2 ⟨n-1-(y.val-L-1),by omega⟩ (by dsimp only;omega) ha
         ·intro hcy;simpa [show n-1-(y.val-L-1)=0 by omega] using (u3 hP0).2.2.1
        ·by_cases hxL:x.val=L
         ·rw [show (⟨x.val,by omega⟩:Fin (L+1))=⟨L,by omega⟩ from fe hxL]
          constructor
          ·intro ha;by_contra hno';exact (u3 hPL).2.2.2 ⟨n-1-(y.val-L-1),by omega⟩ (by dsimp only;omega) ha
          ·intro hcy;simpa [show n-1-(y.val-L-1)=n-1 by omega] using (u3 hPL).2.2.1
         ·exact ⟨fun ha=>absurd ⟨_,ha⟩ (r6 ⟨x.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)),fun hcy=>by omega⟩
      ·simp only [hx,↓reduceDIte,show ¬(y.val≤ L) by omega];rw [hZa];dsimp only;omega
     rcases lt_or_gt_of_ne (fun h=>hpq (fe h)) with h|h
     ·exact e9 p q h
     ·rw [G.adj_comm,e9 q p h];unfold CA;omega
    have n6:=((z4 hA P T hP hTne hTcc n8 (hAC _ hP0) (hBC _ hPL)).resolve_left
     (fun ⟨e,_⟩=>(x7.mpr hLo) e)).2
    obtain ⟨r,s,hrs,hsL,hrM,hsM,hnomidM,l2⟩:=d7 n4 L P (by omega) p8 r2 n6
    have g3:¬(r=0∧s=L):=fun ⟨hr0,hsL'⟩=>by
     obtain ⟨t,ht1,ht2,o5⟩:=n5;exact hnomidM t.val (by omega) (by omega) o5
    have g7:∀ (Z'':Fin n→V) (P':Fin (L+1)→V) (r' s':ℕ),
     Injective Z''→
     (∀ i j:Fin n,G.Adj (Z'' i) (Z'' j)↔i.val+1=j.val∨j.val+1=i.val)→
     (∀ i:Fin n,Z'' i∉T∧¬IC G T (Z'' i))→
     IP G L P'→(∀ t,P' t∉T)→
     IC G T (P' (mk 0))→IC G T (P' (mk L))→
     (∀ t:Fin (L+1),∀ i:Fin n,IC G T (P' t)→G.Adj (P' t) (Z'' i)→
      (t.val=0∧i.val=0)∨(t.val=L∧i.val=n-1))→
     G.Adj (P' (mk L)) (Z'' ⟨n-1,by omega⟩)→
     (∀ i:Fin n,i.val < n-1→¬G.Adj (P' (mk L)) (Z'' i))→
     ∀ (hrs':r' < s') (hsL':s' < L),
     (∃ i:Fin n,G.Adj (P' (mk r')) (Z'' i))→
     (∃ j:Fin n,G.Adj (P' (mk s')) (Z'' j))→
     (∀ t:ℕ,r' < t→(ht:t < s')→∀ i:Fin n,¬G.Adj (P' (mk t)) (Z'' i))→
     Odd (tc G T (fun t:Fin (s'-r'+1)=>P' (mk (r'+t.val))))→False:=by
     intro Z'' P' r' s' hZ''inj hZ''adj hZ''out hP' hP'noT hP'0C hP'LC heq' hPLn hPLno hrs' hsL' hrM' hsM' hnm' hseg_o
     let Q:Fin (s'-r'+1)→V:=fun t=>P' ⟨r'+t.val,by omega⟩
     obtain ⟨ie,hie1,e4⟩:=v7 hseg_o
     obtain ⟨w',hw'C,m2⟩:=w5 (IC G T) Q ⟨⟨ie.val,by omega⟩,hie1⟩
     obtain ⟨x',hx'C,m3⟩:=w6 (IC G T) Q ⟨⟨ie.val+1,by omega⟩,e4⟩
     have g9:w'.val < x'.val:=by
      by_contra hge
      have:ie.val≥ w'.val:=by by_contra h;exact m2 ⟨ie.val,by omega⟩ (by dsimp only;omega) hie1
      have:ie.val+1≤ x'.val:=by by_contra h;exact m3 ⟨ie.val+1,by omega⟩ (by dsimp only;omega) e4
      omega
     have g6:∀ t:Fin (s'-r'+1),∀ i:Fin n,Q t≠Z'' i:=fun t i he=>by
      have hm:∃ j:Fin n,G.Adj (Q t) (Z'' j):=by
       by_cases hi0:i.val=0
       ·exact ⟨⟨1,by omega⟩,by rw [he,hZ''adj];dsimp only;omega⟩
       ·exact ⟨⟨i.val-1,by omega⟩,by rw [he,hZ''adj];dsimp only;omega⟩
      by_cases ht0:t.val=0
      ·have ht1:1 < s'-r'+1:=by omega
       have o6:∃ j:Fin n,G.Adj (Q ⟨1,ht1⟩) (Z'' j):=
        ⟨i,by rw [show Z'' i=Q ⟨0,by omega⟩ from he.symm.trans (ca Q (fe ht0))];exact (hP'.2 ⟨r'+1,by omega⟩ ⟨r',by omega⟩).mpr (Or.inr rfl)⟩
       by_cases hs1:s'-r'=1
       ·have s8:ie.val=0:=by omega
        have t6:IC G T (Q ⟨0,by omega⟩):=by dsimp only [Q];rw [show (⟨r'+0,by omega⟩:Fin (L+1))=⟨r'+ie.val,by omega⟩ from fe (by dsimp only;omega)];exact hie1
        exact (hZ''out i).2 (by rw [←he,show t=⟨0,by omega⟩ from fe ht0];exact t6)
       ·exact hnm' (r'+1) (by omega) (by omega) o6.choose o6.choose_spec
      ·by_cases hts:t.val=s'-r'
       ·have o6:∃ j:Fin n,G.Adj (Q (mk (s'-r'-1))) (Z'' j):=
         ⟨i,by rw [show Z'' i=Q ⟨s'-r',by omega⟩ from he.symm.trans (ca Q (fe hts))];have p7:Q ⟨s'-r',by omega⟩=P' ⟨s',by omega⟩:=ca P' (fe (by dsimp only;omega));rw [p7];exact (hP'.2 ⟨r'+(s'-r'-1),by omega⟩ ⟨s',by omega⟩).mpr (Or.inl (by dsimp only;omega))⟩
        by_cases hs1:s'-r'=1
        ·exact (hZ''out i).2 (by rw [←he,show t=⟨ie.val+1,by omega⟩ from fe (by dsimp only;omega)];exact e4)
        ·have r4:Q ⟨s'-r'-1,by omega⟩=P' ⟨s'-1,by omega⟩:=ca P' (fe (by dsimp only;omega))
         exact hnm' (s'-1) (by omega) (by omega) o6.choose (by rw [←r4];exact o6.choose_spec)
       ·exact hnm' (r'+t.val) (by omega) (by omega) hm.choose hm.choose_spec
     have n1:x'.val < s'-r':=by
      by_contra hge
      obtain ⟨j,hj⟩:=hsM'
      have a8:IC G T (P' ⟨s',by omega⟩):=(ca P' (fe (by dsimp only;omega)):Q x'=P' ⟨s',by omega⟩) ▸ hx'C
      have:=heq' ⟨s',by omega⟩ j a8 hj
      dsimp only at this;omega
     have i5:2≤ s'-r':=by omega
     have g2:∃ (k1 k2:Fin n),G.Adj (Q (mk 0)) (Z'' k1)∧G.Adj (Q (mk (s'-r'))) (Z'' k2):=by
      obtain ⟨k1,hk1⟩:=hrM';obtain ⟨k2,hk2⟩:=hsM';exact ⟨k1,k2,hk1,by dsimp only [Q];rw [show (⟨r'+(s'-r'),by omega⟩:Fin (L+1))=⟨s',by omega⟩ from fe (by dsimp only;omega)];exact hk2⟩
     obtain ⟨lenZ,Zp,hZpm,hZpi,hZp_0,hZpL,hzna,a6⟩:=q3
      (G:=G) (D:={z|∃ i:Fin n,Z'' i=z})
      (A:={z|(∃ i:Fin n,Z'' i=z)∧G.Adj (Q (mk 0)) z})
      (B:={z|(∃ i:Fin n,Z'' i=z)∧G.Adj (Q (mk (s'-r'))) z})
      (fun _ h=>h.1) (fun _ h=>h.1)
      (by
       obtain ⟨k1,k2,hk1,hk2⟩:=g2
       refine ⟨Z'' k1,⟨⟨k1,rfl⟩,hk1⟩,Z'' k2,⟨⟨k2,rfl⟩,hk2⟩,?_⟩
       have r5:∀ a b:Fin n,(G.induce {z|∃ i:Fin n,Z'' i=z}).Reachable ⟨Z'' a,⟨a,rfl⟩⟩ ⟨Z'' b,⟨b,rfl⟩⟩:=fun a b=>by
        by_cases hab:a.val≤ b.val
        ·have:=c6 (G:=G) (D:={z|∃ i:Fin n,Z'' i=z})
          (q:=fun t:Fin (b.val-a.val+1)=>Z'' ⟨a.val+t.val,by omega⟩)
          (fun t=>⟨⟨a.val+t.val,by omega⟩,rfl⟩)
          ⟨fun p q h=>fe (by have:=z9 (hZ''inj h);dsimp only at this;omega),
           fun p q=>by rw [hZ''adj];dsimp only;omega⟩
         have h0':(⟨Z'' ⟨a.val+0,by omega⟩,⟨⟨a.val+0,by omega⟩,rfl⟩⟩:↥{z|∃ i:Fin n,Z'' i=z})=⟨Z'' a,⟨a,rfl⟩⟩:=Subtype.ext (ca Z'' (fe (by dsimp only;omega)))
         have h1':(⟨Z'' ⟨a.val+(b.val-a.val),by omega⟩,⟨⟨a.val+(b.val-a.val),by omega⟩,rfl⟩⟩:↥{z|∃ i:Fin n,Z'' i=z})=⟨Z'' b,⟨b,rfl⟩⟩:=Subtype.ext (ca Z'' (fe (by dsimp only;omega)))
         exact h0' ▸ h1' ▸ this
        ·have:=c6 (G:=G) (D:={z|∃ i:Fin n,Z'' i=z})
          (q:=fun t:Fin (a.val-b.val+1)=>Z'' ⟨a.val-t.val,by omega⟩)
          (fun t=>⟨⟨a.val-t.val,by omega⟩,rfl⟩)
          ⟨fun p q h=>fe (by have:=z9 (hZ''inj h);dsimp only at this;omega),
           fun p q=>by rw [hZ''adj];dsimp only;omega⟩
         have h0':(⟨Z'' ⟨a.val-0,by omega⟩,⟨⟨a.val-0,by omega⟩,rfl⟩⟩:↥{z|∃ i:Fin n,Z'' i=z})=⟨Z'' a,⟨a,rfl⟩⟩:=Subtype.ext (ca Z'' (fe (by dsimp only;omega)))
         have h1':(⟨Z'' ⟨a.val-(a.val-b.val),by omega⟩,⟨⟨a.val-(a.val-b.val),by omega⟩,rfl⟩⟩:↥{z|∃ i:Fin n,Z'' i=z})=⟨Z'' b,⟨b,rfl⟩⟩:=Subtype.ext (ca Z'' (fe (by dsimp only;omega)))
         exact h0' ▸ h1' ▸ this
       exact r5 k1 k2)
     let hlen:=s'-r'+lenZ+2
     let hf:Fin hlen→V:=fun t=>
      if h1:t.val≤ s'-r' then Q (mk t.val)
      else Zp (mk (lenZ-(t.val-(s'-r')-1)))
     let H:IH G:={
      len:=hlen,hlen:=by omega,f:=hf,
      hinj:=fun p q hpq=>by
       dsimp only [hf] at hpq;split_ifs at hpq with h1 h2
       ·exact fe (by have:=z9 (hP'.1 hpq);dsimp only [Q] at this;omega)
       ·obtain ⟨i,hi⟩:=hZpm _;exact absurd (hpq.trans hi.symm) (g6 _ i)
       ·obtain ⟨i,hi⟩:=hZpm _;exact absurd (hpq.symm.trans hi.symm) (g6 _ i)
       ·have:=z9 (hZpi.1 hpq);dsimp only at this;exact fe (by omega),
      hadj:=fun p q hpq=>by
       have e9:∀ x y:Fin hlen,x.val < y.val→(G.Adj (hf x) (hf y)↔CA hlen x y):=by
        intro x y hxy;dsimp only [hf,CA]
        by_cases hx1:x.val≤ s'-r'
        ·simp only [hx1,↓reduceDIte]
         by_cases hy1:y.val≤ s'-r'
         ·simp only [hy1,↓reduceDIte];rw [hP'.2];dsimp only [Q];omega
         ·simp only [hy1,↓reduceDIte]
          by_cases hx0:x.val=0
          ·constructor
           ·intro ha
            by_contra hno'
            exact hzna ⟨lenZ-(y.val-(s'-r')-1),by omega⟩ (by dsimp only;omega) ⟨hZpm _,by simpa [hx0] using ha⟩
           ·intro hcy
            rw [show Q ⟨x.val,by omega⟩=Q ⟨0,by omega⟩ from ca Q (fe hx0),show Zp ⟨lenZ-(y.val-(s'-r')-1),by omega⟩=Zp ⟨0,by omega⟩ from ca Zp (fe (by dsimp only;omega))]
            exact hZp_0.2
          ·by_cases qk:x.val=s'-r'
           ·constructor
            ·intro ha
             by_contra hno'
             exact a6 ⟨lenZ-(y.val-(s'-r')-1),by omega⟩ (by dsimp only;omega) ⟨hZpm _,by simpa [qk] using ha⟩
            ·intro hcy
             rw [show Q ⟨x.val,by omega⟩=Q ⟨s'-r',by omega⟩ from ca Q (fe qk),show Zp ⟨lenZ-(y.val-(s'-r')-1),by omega⟩=Zp ⟨lenZ,by omega⟩ from ca Zp (fe (by dsimp only;omega))]
             exact hZpL.2
           ·obtain ⟨i,hi⟩:=hZpm ⟨lenZ-(y.val-(s'-r')-1),by omega⟩
            exact ⟨fun ha=>absurd (hi.symm ▸ ha) (hnm' (r'+x.val) (by omega) (by omega) i),fun hcy=>by omega⟩
        ·simp only [hx1,↓reduceDIte,show ¬(y.val≤ s'-r') by omega];rw [hZpi.2];dsimp only;omega
       rcases lt_or_gt_of_ne (fun h=>hpq (fe h)) with h|h
       ·exact e9 p q h
       ·rw [G.adj_comm,e9 q p h];unfold CA;omega}
     have m5:∀ t:Fin hlen,H.f t∉T:=fun t=>by
      dsimp only [H,hf];split_ifs;exact hP'noT _;obtain ⟨i,hi⟩:=hZpm _;exact hi ▸ (hZ''out i).1
     have g4:w8 G T H=tc G T Q:=by
      rw [x2,d6 (G:=G) (T:=T) (by omega:s'-r'≤ hlen)]
      have hz:tc G T (fun i:Fin (hlen-(s'-r')+1)=>
       H.f ⟨((s'-r')+i.val) % hlen,mod_lt _ (by omega)⟩)=0:=
       d4 fun j ⟨h1,h2⟩=>by
        by_cases hj0:j.val=0
        ·have s7:H.f ⟨((s'-r')+(j.val+1)) % hlen,mod_lt _ (by omega)⟩=Zp (mk lenZ):=by
          dsimp only [H,hf];simp only [hj0,Nat.zero_add,x4 (show s'-r'+1 < hlen by omega),show ¬(s'-r'+1≤ s'-r') by omega,↓reduceDIte];exact ca Zp (fe (by dsimp only;omega))
         obtain ⟨i,hi⟩:=hZpm _;exact (hZ''out i).2 (hi.symm ▸ (s7 ▸ h2))
        ·have s7:H.f ⟨((s'-r')+j.val) % hlen,mod_lt _ (by omega)⟩ =
          if j.val=lenZ+2 then Q (mk 0) else Zp (mk (lenZ-(j.val-1))):=by
          dsimp only [H,hf]
          by_cases hjm:j.val=lenZ+2
          ·simp only [hjm,↓reduceIte,show s'-r'+(lenZ+2)=hlen by omega,mod_self,zero_le,↓reduceDIte]
          ·simp only [hjm,↓reduceIte,x4 (show s'-r'+j.val < hlen by omega),show ¬(s'-r'+j.val≤ s'-r') by omega,↓reduceDIte];exact ca Zp (fe (by dsimp only;omega))
         by_cases hjm:j.val=lenZ+2
         ·omega
         ·rw [s7,if_neg hjm] at h1;obtain ⟨i,hi⟩:=hZpm _;exact (hZ''out i).2 (hi.symm ▸ h1)
      rw [hz,add_zero]
      refine d2 rfl fun i=>by dsimp only [H,hf];simp only [show i.val % hlen=i.val from x4 (by omega),show i.val≤ s'-r' by omega,↓reduceDIte]
     have n7:Odd (w8 G T H):=by rwa [g4]
     have f8:w'.val+1=x'.val:=by
      by_contra hne
      have hna:¬G.Adj (H.f ⟨w'.val,by have:=w'.isLt;dsimp only [H,hlen];omega⟩) (H.f ⟨x'.val,by have:=x'.isLt;dsimp only [H,hlen];omega⟩):=by
       dsimp only [H,hf];simp only [show w'.val≤ s'-r' by have:=w'.isLt;omega,show x'.val≤ s'-r' by have:=x'.isLt;omega,↓reduceDIte]
       rw [hP'.2];dsimp only [Q];omega
      exact (x7.mpr n7) (z5 hA H T hTne hTcc m5 hna
       (fun he=>by have:=z9 he;dsimp only at this;omega)
       (by dsimp only [H,hf];simp [show w'.val≤ s'-r' by omega,hw'C])
       (by dsimp only [H,hf];simp [show x'.val≤ s'-r' by omega,hx'C]))
     obtain ⟨i0,hi0⟩:=hZpm ⟨0,by omega⟩
     obtain ⟨j0,hj0⟩:=hZpm ⟨lenZ,by omega⟩
     let k:ℕ:=max i0.val j0.val
     have p9:k < n:=by have:=i0.isLt;have:=j0.isLt;omega
     let Ylen:ℕ:=n-1-k
     let Y:Fin (Ylen+1)→V:=fun t=>
      if h:t.val=Ylen then P' (mk L) else Z'' ⟨k+1+t.val,by omega⟩
     have m1:IP G Ylen Y:=by
      by_cases qv:k=n-1
      ·have:Ylen=0:=by omega
       exact ⟨fun p q _=>fe (by omega),fun p q=>by simp [show p=q from fe (by omega)]⟩
      ·have r5:IP G (n-1-(k+1)) (fun t:Fin (n-1-(k+1)+1)=>Z'' ⟨k+1+t.val,by omega⟩):=
        ⟨fun p q h=>fe (by have:=z9 (hZ''inj h);dsimp only at this;omega),
         fun p q=>by rw [hZ''adj];dsimp only;omega⟩
       have hs:=b9 r5 (P' (mk L))
        (fun t he=>by
         have:=(hZ''out (mk (k+1+t.val))).2
         exact this (he ▸ hP'LC))
        (by simpa [show k+1+(n-1-(k+1))=n-1 by omega] using hPLn.symm)
        (fun t ht ha=>hPLno ⟨k+1+t.val,by omega⟩ (by dsimp only;omega) ha.symm)
       have i6:n-1-(k+1)+1=Ylen:=by omega
       exact ⟨fun a b h=>by
        dsimp only [Y] at h;split_ifs at h with ha hb
        ·exact fe (by omega)
        ·exact absurd h.symm (fun he=>(hZ''out _).2 (he ▸ hP'LC))
        ·exact absurd h (fun he=>(hZ''out _).2 (he ▸ hP'LC))
        ·exact fe (by have:=ca Fin.val (hZ''inj h);dsimp only at this;omega),
        fun a b=>by
         dsimp only [Y];split_ifs with ha hb
         ·simp;omega
         ·exact ⟨fun ha=>by by_contra hno';have e0:b.val≠Ylen-1:=(by omega);exact hPLno ⟨k+1+b.val,by omega⟩ (by dsimp only;omega) ha,fun h=>by have p5:(⟨k+1+b.val,by omega⟩:Fin n)=⟨n-1,by omega⟩:=fe (by dsimp only;omega);exact p5 ▸ hPLn⟩
         ·exact ⟨fun ha=>by by_contra hno';have e0:a.val≠Ylen-1:=(by omega);exact hPLno ⟨k+1+a.val,by omega⟩ (by dsimp only;omega) ha.symm,fun h=>by have p0:(⟨k+1+a.val,by omega⟩:Fin n)=⟨n-1,by omega⟩:=fe (by dsimp only;omega);exact (p0 ▸ hPLn).symm⟩
         ·rw [hZ''adj];dsimp only;omega⟩
     have l0:∃ t:Fin (lenZ+1),Zp t=Z'' ⟨k,p9⟩:=by
      by_cases h:j0.val≤ i0.val
      ·exact ⟨⟨0,by omega⟩,by rw [show Zp ⟨0,by omega⟩=Z'' i0 from hi0.symm];exact ca Z'' (fe (by dsimp only [k];omega))⟩
      ·exact ⟨⟨lenZ,by omega⟩,by rw [show Zp ⟨lenZ,by omega⟩=Z'' j0 from hj0.symm];exact ca Z'' (fe (by dsimp only [k];omega))⟩
     obtain ⟨tk,htk⟩:=l0
     have l5:∃ ih:Fin hlen,H.f ih=Z'' ⟨k,p9⟩:=
      ⟨⟨s'-r'+1+(lenZ-tk.val),by omega⟩,by
       dsimp only [H,hf];simp only [show ¬(s'-r'+1+(lenZ-tk.val)≤ s'-r') by omega,↓reduceDIte]
       have:lenZ-(s'-r'+1+(lenZ-tk.val)-(s'-r')-1)=tk.val:=by omega
       simpa [this] using htk⟩
     obtain ⟨ihk,e3⟩:=l5
     have g1:∀ t:Fin (Ylen+1),¬(G.Adj (Y t) (H.f ⟨w'.val,by have:=w'.isLt;dsimp only [H,hlen];omega⟩)∨G.Adj (Y t) (H.f ⟨x'.val,by have:=x'.isLt;dsimp only [H,hlen];omega⟩)):=by
      intro t hhit
      have o4:H.f ⟨w'.val,by have:=w'.isLt;dsimp only [H,hlen];omega⟩=Q w':=by dsimp only [H,hf];simp [show w'.val≤ s'-r' by have:=w'.isLt;omega]
      have qq:H.f ⟨x'.val,by have:=x'.isLt;dsimp only [H,hlen];omega⟩=Q x':=by dsimp only [H,hf];simp [show x'.val≤ s'-r' by have:=x'.isLt;omega]
      rw [o4,qq] at hhit
      dsimp only [Y] at hhit;split_ifs at hhit with htL
      ·rcases hhit with ha|ha<;>(rw [hP'.2] at ha;dsimp only [Q] at ha;omega)
      ·rcases hhit with ha|ha
       ·have:=heq' ⟨r'+w'.val,by omega⟩ ⟨k+1+t.val,by omega⟩ hw'C ha.symm;dsimp only at this;omega
       ·have:=heq' ⟨r'+x'.val,by omega⟩ ⟨k+1+t.val,by omega⟩ hx'C ha.symm;dsimp only at this;omega
     let Yr:Fin (Ylen+1)→V:=fun t=>Y ⟨Ylen-t.val,by omega⟩
     have e7:=z2 hA _ H Yr T rfl (b6 m1) hTne hTcc m5
      (fun t=>by dsimp only [Yr,Y];split_ifs;exact hP'noT _;exact (hZ''out _).1)
      (fun a=>by
       have g5:(G.induce _).Reachable
        ⟨Yr (mk 0),z8 (u7 _ (mem_univ _))⟩
        ⟨H.f ihk,z7 (u7 _ (mem_univ _))⟩:=by
        have hr1:=c6 (G:=G) (D:=((Finset.univ.image H.f∪Finset.univ.image Yr:Finset V):Set V))
         (q:=Yr) (fun t=>z8 (u7 _ (mem_univ _))) (b6 m1)
        by_cases qv:k=n-1
        ·have hadj:G.Adj (Yr (mk Ylen)) (H.f ihk):=by
          rw [e3,show Yr ⟨Ylen,by omega⟩=P' ⟨L,by omega⟩ by dsimp only [Yr,Y];simp [show Ylen=0 by omega]]
          simpa [qv] using hPLn
         exact hr1.trans (ar hadj)
        ·have hadj:G.Adj (Yr (mk Ylen)) (H.f ihk):=by
          rw [e3];dsimp only [Yr,Y];simp only [sub_self,show ¬(0=Ylen) by omega,↓reduceDIte]
          exact (hZ''adj _ _).mpr (u9 rfl)
         exact hr1.trans (ar hadj)
       exact g5.trans (w9 H (fun i=>z7 (u7 _ (mem_univ _))) ihk a))
      ⟨w'.val,by have:=w'.isLt;dsimp only [H,hlen];omega⟩ ⟨x'.val,by have:=x'.isLt;dsimp only [H,hlen];omega⟩
      (by
       dsimp only [H,hf];simp only [show w'.val≤ s'-r' by omega,show x'.val≤ s'-r' by omega,↓reduceDIte]
       rw [hP'.2];dsimp only [Q];omega)
      (by dsimp only [Yr,Y,H,hf];simp [show w'.val≤ s'-r' by omega];exact fun he=>by have:=z9 (hP'.1 he);dsimp only [Q] at this;omega)
      (by dsimp only [Yr,Y,H,hf];simp [show x'.val≤ s'-r' by omega];exact fun he=>by have:=z9 (hP'.1 he);dsimp only [Q] at this;omega)
      (by dsimp only [H,hf];simp [show w'.val≤ s'-r' by omega,hw'C])
      (by dsimp only [H,hf];simp [show x'.val≤ s'-r' by omega,hx'C])
      (by dsimp only [Yr,Y];simp [hP'LC])
     rcases e7 with ⟨t,ht⟩|⟨i,h1,h2,_,hiC⟩
     ·exact g1 ⟨Ylen-t.val,by omega⟩ ht
     ·dsimp only [H,hf] at hiC
      split_ifs at hiC with hQ'
      ·have:¬(i.val < w'.val):=fun h=>m2 ⟨i.val,by omega⟩ h hiC
       have:¬(x'.val < i.val):=fun h=>m3 ⟨i.val,by omega⟩ h hiC
       have:i.val=w'.val∨i.val=x'.val:=by omega
       rcases this with he|he<;>[exact h1 (fe he);exact h2 (fe he)]
      ·obtain ⟨iz,hiz⟩:=hZpm _;exact (hZ''out iz).2 (hiz.symm ▸ hiC)
    by_cases r3:s < L
    ·exact False.elim (g7 Z' P r s hZi hZa hZo hP n8 (hAC _ hP0) (hBC _ hPL) m6
      (u3 hPL).2.2.1 (u3 hPL).2.2.2 hrs r3 hrM hsM (fun t h1 h2 i ha=>hnomidM t h1 h2 ⟨i,ha⟩) l2)
    ·have s6:s=L:=by omega
     have n0:0 < r:=by by_contra h0;exact g3 ⟨by omega,s6⟩
     exact False.elim (g7 (fun i=>Z' (mk (n-1-i.val))) (fun t=>P ⟨L-t.val,by omega⟩)
      (L-s) (L-r)
      (fun p q h=>fe (by have:=z9 (hZi h);dsimp only at this;omega))
      (fun p q=>by rw [hZa];dsimp only;omega)
      (fun i=>hZo _)
      (b6 hP) (fun t=>n8 _)
      (by simpa using hBC _ hPL) (by simpa using hAC _ hP0)
      (fun t i htC hti=>by have:=m6 ⟨L-t.val,by omega⟩ ⟨n-1-i.val,by omega⟩ htC hti;dsimp only at this;omega)
      (by simpa using (u3 hP0).2.2.1)
      (fun i hi=>by simpa using (u3 hP0).2.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega))
      (by omega) (by omega)
      (by obtain ⟨i,hi⟩:=hsM;exact ⟨⟨n-1-i.val,by omega⟩,(ca Z' (fe (by dsimp only;omega)):Z' ⟨n-1-(n-1-i.val),by omega⟩=Z' i) ▸ (ca P (fe (by dsimp only;omega)):P ⟨L-(L-s),by omega⟩=P ⟨s,by omega⟩) ▸ hi⟩)
      (by obtain ⟨i,hi⟩:=hrM;exact ⟨⟨n-1-i.val,by omega⟩,(ca Z' (fe (by dsimp only;omega)):Z' ⟨n-1-(n-1-i.val),by omega⟩=Z' i) ▸ (ca P (fe (by dsimp only;omega)):P ⟨L-(L-r),by omega⟩=P ⟨r,by omega⟩) ▸ hi⟩)
      (fun t h1 h2 i=>by
       have:=hnomidM (L-t) (by omega) (by omega)
       exact fun ha=>this ⟨⟨n-1-i.val,by omega⟩,ha⟩)
      (by
       have l6:L-r-(L-s)=s-r:=by omega
       have l9:=d5 (G:=G) (T:=T) (fun t:Fin (s-r+1)=>P ⟨r+t.val,by omega⟩)
       have a5:tc G T (fun t:Fin (L-r-(L-s)+1)=>P ⟨L-(L-s+t.val),by omega⟩) =
        tc G T (fun t:Fin (s-r+1)=>P ⟨r+(s-r-t.val),by omega⟩):=
        d2 l6 fun t=>ca P (fe (by dsimp only;omega))
       rwa [a5,l9]))
   have f9:¬(P ⟨1,by omega⟩∈A∧P ⟨L-1,by omega⟩∈B):=fun ⟨h1A,hL1B⟩=>by
    have n9:IP G (L-2) (fun t:Fin (L-2+1)=>P ⟨1+t.val,by omega⟩):=
     b7 hP (a:=1) (b:=L-1) (by omega) (by omega)
    have ⟨hge3',hor'⟩:=ih (L-2) (by omega) _ (by rw [odd_iff] at hLo ⊢;omega) n9
     (by simpa using h1A) (by simpa [show 1+(L-2)=L-1 by omega] using hL1B)
    rcases hor' with ⟨h2A,_⟩|⟨hL2B,_⟩
    ·have ha:=i8 _ hP0 _ h2A (fun he=>by have:=z9 (hP.1 he);dsimp only at this;omega)
     rw [hP.2] at ha;dsimp only at ha;omega
    ·have ha:=i7 _ hPL _ hL2B (fun he=>by have:=z9 (hP.1 he);dsimp only at this;omega)
     rw [hP.2] at ha;dsimp only at ha;omega
   rcases g0 with h1A|hL1B
   ·exact Ol ⟨h1A,fun hB=>f9 ⟨h1A,hB⟩⟩
   ·exact u9 ⟨hL1B,fun hA=>f9 ⟨hA,hL1B⟩⟩
 let o0:V→V→Prop:=fun u u'=>
  u∈A∧u'∈A∧∃ (L:ℕ) (P:Fin (L+1)→V),Odd L∧∃ (hL3:3≤ L),IP G L P∧
   P ⟨0,by omega⟩=u∧P ⟨1,by omega⟩=u'∧P ⟨L,by omega⟩∈B
 have h9:∀ u,¬o0 u u:=fun u ⟨_,_,L,P,_,hL3,hP,h0,h1,_⟩=>by
  have:=z9 (hP.1 (h0.trans h1.symm));dsimp only at this;omega
 have g8:∀ u v,o0 u v→ o0 v u→False:=f5 hA hTne hTcc hn3 hno Z' hZi hZa hZo A B rfl rfl hAC hBC i8 i7 m4 p6 s9
 have l7:∀ u v w,o0 u v→ o0 v w→ o0 u w:=by
  intro u v w huv hvw
  have ⟨huA,hvA,_⟩:=huv
  have ⟨_,hwA,q,P,hqO,hq3,hP,hP0,hP1,hPq⟩:=hvw
  have m0:u≠v:=fun h=>h9 u (h ▸ huv)
  by_cases hhit:∃ i:Fin (q+1), 2≤ i.val∧G.Adj u (P i)
  ·obtain ⟨i,hi,r7⟩:=w6 (fun z=>G.Adj u z) P (by obtain ⟨j,_,hj⟩:=hhit;exact ⟨j,hj⟩)
   have hi2:2≤ i.val:=by
    obtain ⟨i0,hi0,qj⟩:=hhit
    by_contra hlt;exact r7 i0 (by omega) qj
   have s5:i.val < q:=by by_contra hge;exact (m4 u huA _ hPq).2 (by simpa [show i=⟨q,by omega⟩ from fe (by dsimp only;omega)] using hi)
   by_cases o3:Even i.val
   ·have hc:=b8 (b7 hP (by omega:i.val≤ q) le_rfl) u
     (fun t he=>by
      have ha:=i8 _ huA _ hvA m0
      have h1:G.Adj (P ⟨0,by omega⟩) (P ⟨i.val+t.val,by omega⟩):=by rw [hP0,←he];exact ha.symm
      rw [hP.2] at h1;dsimp only at h1;omega)
     hi (fun t ht ha=>r7 ⟨i.val+t.val,by omega⟩ (by dsimp only;omega) ha)
    have hc2:=b8 hc v
     (fun t=>by dsimp only;split_ifs;exact m0.symm;exact fun he=>by rw [←hP0] at he;have:=z9 (hP.1 he);dsimp only at this;omega)
     (by simp;exact i8 _ hvA _ huA m0.symm)
     (fun t ht ha=>by
      dsimp only at ha;split_ifs at ha with h0
      ·omega
      ·rw [←hP0,hP.2] at ha;dsimp only at ha;omega)
    exact False.elim (g8 u v huv ⟨hvA,huA,_,_,by rw [even_iff] at o3;rw [odd_iff] at hqO ⊢;omega,by omega,hc2,by simp,by simp,
     by simp only [show ¬(q-i.val+1+1=0) by omega,↓reduceDIte];simpa [show i.val+(q-i.val)=q by omega] using hPq⟩)
   ·have o9:Odd i.val:=x7.mp o3
    have hc:=b8 (b7 hP (by omega:i.val≤ q) le_rfl) u
     (fun t he=>by
      have ha:=i8 _ huA _ hvA m0
      have h1:G.Adj (P ⟨0,by omega⟩) (P ⟨i.val+t.val,by omega⟩):=by rw [hP0,←he];exact ha.symm
      rw [hP.2] at h1;dsimp only at h1;omega)
     hi (fun t ht ha=>r7 ⟨i.val+t.val,by omega⟩ (by dsimp only;omega) ha)
    have ⟨_,hor⟩:=s9 _ _ (by rw [odd_iff] at o9 hqO ⊢;omega) hc (by simp [huA])
     (by simp only [show ¬(q-i.val+1=0) by omega,↓reduceDIte];simpa [show i.val+(q-i.val)=q by omega] using hPq)
    have t5:P ⟨q-1,by omega⟩∈B:=by
     rcases hor with ⟨h1A,_⟩|⟨h2B,_⟩
     ·exfalso;have ha:=i8 _ hvA _ (by simpa using h1A) (fun he=>by rw [←hP0] at he;have:=z9 (hP.1 he);dsimp only at this;omega)
      rw [←hP0,hP.2] at ha;dsimp only at ha;omega
     ·dsimp only at h2B;rw [dif_neg (by omega)] at h2B;exact (ca P (fe (by dsimp only;omega)):P ⟨i.val+(q-i.val+1-1-1),by omega⟩=P ⟨q-1,by omega⟩) ▸ h2B
    have m9:i.val≤ q-2:=by rw [odd_iff] at o9 hqO;omega
    have i9:=b8 (b7 hP (by omega:i.val≤ q-1) (by omega)) u
     (fun t he=>by
      have ha:=i8 _ huA _ hvA m0
      have h1:G.Adj (P ⟨0,by omega⟩) (P ⟨i.val+t.val,by omega⟩):=by rw [hP0,←he];exact ha.symm
      rw [hP.2] at h1;dsimp only at h1;omega)
     hi (fun t ht ha=>r7 ⟨i.val+t.val,by omega⟩ (by dsimp only;omega) ha)
    have hc2:=b8 i9 v
     (fun t=>by dsimp only;split_ifs;exact m0.symm;exact fun he=>by rw [←hP0] at he;have:=z9 (hP.1 he);dsimp only at this;omega)
     (by simp;exact i8 _ hvA _ huA m0.symm)
     (fun t ht ha=>by
      dsimp only at ha;split_ifs at ha with h0
      ·omega
      ·rw [←hP0,hP.2] at ha;dsimp only at ha;omega)
    exact False.elim (g8 u v huv ⟨hvA,huA,_,_,by rw [odd_iff] at o9 hqO ⊢;omega,by omega,hc2,by simp,by simp,
     by simp only [show ¬(q-1-i.val+1+1=0) by omega,↓reduceDIte];simpa [show i.val+(q-1-i.val)=q-1 by omega] using t5⟩)
  ·push Not at hhit
   have m8:u≠w:=fun he=>g8 u v huv (he ▸ hvw)
   have r8:=b8 (b7 hP (by omega:1≤ q) le_rfl) u
    (fun t he=>by
     by_cases ht0:t.val=0
     ·exact m8 (he.trans (by simpa [ht0] using hP1))
     ·have ha:=i8 _ huA _ hwA m8
      have h1:G.Adj (P ⟨1,by omega⟩) (P ⟨1+t.val,by omega⟩):=by rw [hP1,←he];exact ha.symm
      rw [hP.2] at h1;dsimp only at h1
      have hu2:u=P ⟨2,by omega⟩:=he.trans (ca P (fe (by dsimp only;omega)))
      exact hhit ⟨3,by omega⟩ (by dsimp only;omega) (by rw [hu2];exact (hP.2 ⟨2,by omega⟩ ⟨3,by omega⟩).mpr (Or.inl rfl)))
    (by simpa [hP1] using i8 _ huA _ hwA m8)
    (fun t ht ha=>hhit ⟨1+t.val,by omega⟩ (by dsimp only;omega) ha)
   exact ⟨huA,hwA,q-1+1,_,by rw [odd_iff] at hqO ⊢;omega,by omega,r8,
    by dsimp only;rw [dif_pos rfl],
    by dsimp only;rw [dif_neg (by omega)];exact (ca P (fe rfl)).trans hP1,
    by dsimp only;rw [dif_neg (by omega)];exact (ca P (fe (by dsimp only;omega)):P ⟨1+(q-1),by omega⟩=P ⟨q,by omega⟩) ▸ hPq⟩
 obtain ⟨am,hamA,l8⟩:=q4 A o0 h9 l7 a9
 exact ⟨a9,e5,hAC,hBC,i8,i7,m4,p6,s9,am,hamA,fun a' ha' hlt=>l8 a' ha' ⟨hamA,ha',hlt⟩⟩
set_option maxHeartbeats 800000 in
private theorem f7 {V:Type} [Fintype V] [DecidableEq V] {G:SimpleGraph V}
 (hA:IsInA G) {T:Finset V} (hTne:T.Nonempty) (hTcc:y7 G T)
 (hmax:∀ z:V,z∉T→¬IC G T z→
  ∀ x y:V,IC G T x→IC G T y→G.Adj z x→G.Adj z y→x≠y→G.Adj x y)
 {Lmin:ℕ} (hLmin_e:Even Lmin) (hLmin_4:4≤ Lmin)
 (hmou:∀ (L:ℕ) (p:Fin (L+1)→V),p ⟨0,x5 L⟩≠p ⟨L,x6 L⟩→
  f2 G T L p→Lmin≤ L)
 (out:Fin (Lmin+1)→V) (_hout_ne:out ⟨0,by omega⟩≠out ⟨Lmin,by omega⟩)
 (hout:f2 G T Lmin out) :
 ∃ a b:V,IC G T a∧IC G T b∧IsSpecialEvenPair G a b:=by
 classical
 have qt:IsBerge G:=y4 hA
 let n:ℕ:=Lmin-1
 have hn3:3≤ n:=by omega
 have hno:Odd n:=by rw [even_iff] at hLmin_e;rw [odd_iff];omega
 let Z:Fin n→V:=fun i=>out ⟨i.val+1,by omega⟩
 have r4:Injective Z:=fun i j h=>fe (by have:=z9 (hout.1.1 h);dsimp only [Z] at this;omega)
 have s8:∀ i j:Fin n,G.Adj (Z i) (Z j)↔i.val+1=j.val∨j.val+1=i.val:=fun i j=>by
  rw [hout.1.2];dsimp only;omega
 have s7:IP G (n-1) (fun i:Fin (n-1+1)=>Z ⟨i.val,by omega⟩):=
  ⟨fun i j h=>fe (by have hv:=ca Fin.val (r4 h);dsimp only at hv;exact hv),fun i j=>s8 _ _⟩
 have t8:∀ i:Fin n,Z i∉T∧¬IC G T (Z i):=fun i=>hout.2.2.2.2 ⟨i.val+1,by dsimp only [n] at i;omega⟩ (by dsimp only;omega) (by dsimp only [n] at i ⊢;omega)
 let vw:V→Prop:=fun v=>∃ i:Fin n,G.Adj v (Z i)
 let jg:(Fin n→V)→Finset V × Finset V:=fun Z'=>
  (Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨0,by omega⟩)∧∀ i:Fin n, 0 < i.val→¬G.Adj v (Z' i),
   Finset.univ.filter fun v=>IC G T v∧G.Adj v (Z' ⟨n-1,by omega⟩)∧∀ i:Fin n,i.val < n-1→¬G.Adj v (Z' i))
 have p4:=@f6 V _ _ G hA T hTne hTcc hmax Lmin n hLmin_e hLmin_4 rfl hn3 hno hmou jg rfl
 have jp:=p4 Z r4 s8 t8
  ⟨out ⟨0,by omega⟩,hout.2.2.1,(hout.1.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Ol rfl),
   fun i hi=>by rw [hout.1.2];dsimp only;omega⟩
  ⟨out ⟨Lmin,by omega⟩,hout.2.2.2.1,by dsimp only [Z];rw [show (⟨n-1+1,by omega⟩:Fin (Lmin+1))=⟨n,by omega⟩ from fe (by dsimp only;omega)];exact (hout.1.2 ⟨Lmin,by omega⟩ ⟨n,by omega⟩).mpr (Or.inr (by dsimp only;omega)),
   fun i hi=>by rw [hout.1.2];dsimp only;omega⟩
 have qx:=p4 (fun i=>Z ⟨n-1-i.val,by omega⟩)
  (fun p q h=>fe (by have:=ca Fin.val (r4 h);dsimp only at this;omega))
  (fun p q=>by rw [s8];dsimp only;omega)
  (fun i=>t8 _)
  ⟨out ⟨Lmin,by omega⟩,hout.2.2.2.1,by dsimp only [Z];rw [show (⟨n-1-0+1,by omega⟩:Fin (Lmin+1))=⟨n,by omega⟩ from fe (by dsimp only;omega)];exact (hout.1.2 ⟨Lmin,by omega⟩ ⟨n,by omega⟩).mpr (Or.inr (by dsimp only;omega)),
   fun i hi=>by rw [hout.1.2];dsimp only;omega⟩
  ⟨out ⟨0,by omega⟩,hout.2.2.1,by dsimp only [Z];rw [show (⟨n-1-(n-1)+1,by omega⟩:Fin (Lmin+1))=⟨1,by omega⟩ from fe (by dsimp only;omega)];exact (hout.1.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl),
   fun i hi=>by rw [hout.1.2];dsimp only;omega⟩
 obtain ⟨_,_,hAC,hBC,hAcl,hBcl,hAB_no,h_abi,h_pq,a,haA,t4⟩:=jp
 have ⟨_,_,_,_,hAcl',hBcl',_,h_abi',h_pq',b,hbB_raw,hb_max⟩:=qx
 let A:=(jg Z).1;let B:=(jg Z).2
 have yj:b∈B:=by
  simp only [B,jg,mem_filter,mem_univ,true_and] at hbB_raw ⊢
  exact ⟨hbB_raw.1,by simpa using hbB_raw.2.1,fun i hi=>by simpa [show n-1-(n-1-i.val)=i.val by omega] using hbB_raw.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega)⟩
 have a9:EvenPair G a b:=by
  refine ⟨(hAB_no a haA b yj).1,(hAB_no a haA b yj).2,fun L P hP hP0 hPL=>?_⟩
  by_contra hne;have hLo:Odd L:=x7.mp hne
  have ⟨hL3,hor⟩:=h_pq L P hLo hP (hP0.symm ▸ haA) (hPL.symm ▸ yj)
  rcases hor with ⟨h1A,_⟩|⟨hL1B,_⟩
  ·exact t4 (P ⟨1,by omega⟩) h1A ⟨L,P,hLo,hL3,hP,hP0,rfl,hPL.symm ▸ yj⟩
  ·refine hb_max (P ⟨L-1,by omega⟩) ?_ ⟨L,fun t=>P ⟨L-t.val,by omega⟩,hLo,hL3,b6 hP,by simpa using hPL,by simp,?_⟩
   ·simp only [jg,mem_filter,mem_univ,true_and] at hL1B ⊢
    exact ⟨hL1B.1,by simpa using hL1B.2.1,fun i hi=>by simpa [show n-1-(n-1-i.val)=i.val by omega] using hL1B.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega)⟩
   ·have zj:P ⟨0,x5 L⟩∈(jg Z).1:=hP0.symm ▸ haA
    have vb:=(u3 zj).2
    exact u4 ⟨mem_univ _,by simpa only [sub_self] using vb.1,by simpa using vb.2.1,fun i hi=>by simpa [show n-1-(n-1-i.val)=i.val by omega] using vb.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega)⟩
 refine ⟨a,b,hAC a haA,hBC b yj,a9,?_⟩
 rintro ⟨S,hprop⟩
 have kf:∀ {u v:V} (S':IsSnakeData G u v),IC G T u→IC G T v→
  (∀ i,S'.s1 i∉T)∧(∀ i,S'.s2 i∉T)∧(∀ i,S'.s3 i∉T)∧(∀ i,S'.s4 i∉T):=
  fun S' huC hvC=>
   ⟨fun i hm=>S'.ha12 i ⟨0,x5 S'.L2⟩ (by rw [S'.hb0];exact (hvC _ hm).symm),
    fun i hm=>S'.ha12 ⟨0,x5 S'.L1⟩ i (by rw [S'.ha0];exact huC _ hm),
    fun i hm=>by
     have h1:=(S'.ha13 ⟨0,x5 S'.L1⟩ i).mp (by rw [S'.ha0];exact huC _ hm)
     have h2:=(S'.ha23 ⟨0,x5 S'.L2⟩ i).mp (by rw [S'.hb0];exact hvC _ hm)
     have:=S'.hL3;omega,
    fun i hm=>by
     have h1:=(S'.ha14 ⟨0,x5 S'.L1⟩ i).mp (by rw [S'.ha0];exact huC _ hm)
     have h2:=(S'.ha24 ⟨0,x5 S'.L2⟩ i).mp (by rw [S'.hb0];exact hvC _ hm)
     have:=S'.hL4;omega⟩
 have vy:∀ (Z':Fin n→V) (u v:V) (S':IsSnakeData G u v),
  Injective Z'→
  (∀ i j:Fin n,G.Adj (Z' i) (Z' j)↔i.val+1=j.val∨j.val+1=i.val)→
  (∀ i:Fin n,Z' i∉T∧¬IC G T (Z' i))→
  let A':=(jg Z').1;let B':=(jg Z').2
  u∈A'→v∈B'→
  (∀ a'∈A',¬(∃ (L:ℕ) (P:Fin (L+1)→V),Odd L∧∃ (hL3:3≤ L),IP G L P∧P ⟨0,by omega⟩=u∧P ⟨1,by omega⟩=a'∧P ⟨L,by omega⟩∈B'))→
  (∀ b'∈B',¬(∃ (L:ℕ) (P:Fin (L+1)→V),Odd L∧∃ (hL3:3≤ L),IP G L P∧P ⟨0,by omega⟩=v∧P ⟨1,by omega⟩=b'∧P ⟨L,by omega⟩∈A'))→
  (∀ w,IC G T w→(∃ i:Fin n,G.Adj w (Z' i))→w∈A'∨w∈B'∨(∀ x,x∈A'∨x∈B'→G.Adj w x))→
  (∀ u'∈A',∀ u''∈A',u'≠u''→G.Adj u' u'')→
  (∀ v'∈B',∀ v''∈B',v'≠v''→G.Adj v' v'')→
  (∀ (L:ℕ) (P:Fin (L+1)→V),Odd L→IP G L P→P ⟨0,x5 L⟩∈A'→P ⟨L,x6 L⟩∈B'→
   ∃ (hL3:3≤ L),Xor (P ⟨1,by omega⟩∈A') (P ⟨L-1,by omega⟩∈B'))→
  EvenPair G u v→1≤ S'.L1→False:=by
  intro Z' u v S' hZi hZa hZo A' B' huA' hvB' hu_max hv_max h_abi' hAcl' hBcl' h_pq' hev' hL1
  have kh:=kf S' (u3 huA').2.1 (u3 hvB').2.1
  have hL3:=S'.hL3;have hL4:=S'.hL4
  let a':=S'.s1 ⟨S'.L1,by omega⟩;let a1:=S'.s1 ⟨S'.L1-1,by omega⟩
  let b':=S'.s2 ⟨S'.L2,by omega⟩
  let c:=S'.s3 ⟨0,by omega⟩;let c':=S'.s3 ⟨S'.L3,by omega⟩
  let d:=S'.s4 ⟨0,by omega⟩;let d':=S'.s4 ⟨S'.L4,by omega⟩
  let vl:=c2 S'.hs1 S'.hs3 S'.hd13 S'.ha13
  let i9:=c2 vl (b6 S'.hs2)
   (fun i j=>by split_ifs;exact S'.hd12 _ _;exact fun he=>S'.hd23 _ _ he.symm)
   (fun i j=>by split_ifs;exact ⟨fun ha=>absurd ha (S'.ha12 _ _),fun h=>by omega⟩;rw [G.adj_comm,S'.ha23];dsimp only;have:=i.isLt;have:=j.isLt;have:=S'.hL3;omega)
  have r5:Even (S'.L1+S'.L3+1+S'.L2+1):=
   hev'.2.2 _ _ i9 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L3+1+S'.L2+1≤ S'.L1+S'.L3+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L3+1+S'.L2+1-(S'.L1+S'.L3+1)-1)=0 by omega,S'.hb0])
  have kg:∀ w:V,w≠u→w≠v→
   ((∃ i,S'.s1 i=w)∨(∃ i,S'.s2 i=w)∨(∃ i,S'.s3 i=w)∨(∃ i,S'.s4 i=w))→
   IC G T w→(∀ i:Fin n,¬G.Adj w (Z' i)):=by
   intro w hwu hwv hmem hwC i hwz
   have l6:¬(∀ x,x∈A'∨x∈B'→G.Adj w x):=fun hall=>by
    have h1:=hall u (Ol huA');have h2:=hall v (u9 hvB')
    rw [←S'.ha0] at h1;rw [←S'.hb0] at h2
    rcases hmem with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    ·exact S'.ha12 _ _ h2
    ·exact S'.ha12 _ _ h1.symm
    ·have h1':=(S'.ha13 ⟨0,x5 S'.L1⟩ j).mp h1.symm
     have h2':=(S'.ha23 ⟨0,x5 S'.L2⟩ j).mp h2.symm
     have:=S'.hL3;omega
    ·have h1':=(S'.ha14 ⟨0,x5 S'.L1⟩ j).mp h1.symm
     have h2':=(S'.ha24 ⟨0,x5 S'.L2⟩ j).mp h2.symm
     have:=S'.hL4;omega
   have l3:=h_abi' w hwC ⟨i,hwz⟩
   rcases l3 with hwA|hwB|hCAB
   ·
    have r8:∀ (pL:ℕ) (p:Fin (pL+1)→V),Even pL→(hp4:4≤ pL)→IP G pL p→
     p ⟨0,x5 pL⟩=u→p ⟨pL,x6 pL⟩=v→p ⟨1,by omega⟩=w→False:=by
     intro pL p hpe hp4 hp h0 hL h1
     have kr:=b7 hp (a:=1) (b:=pL) (by omega) le_rfl
     have ⟨_,hor⟩:=h_pq' _ _ (by rw [even_iff] at hpe;rw [odd_iff];omega) kr (by dsimp only;rw [h1];exact hwA) (by dsimp only;rw [show (⟨1+(pL-1),by omega⟩:Fin (pL+1))=⟨pL,x6 pL⟩ from fe (by dsimp only;omega),hL];exact hvB')
     rcases hor with ⟨h2A,_⟩|⟨hb1B,_⟩
     ·have ha:G.Adj (p ⟨0,x5 pL⟩) (p ⟨2,by omega⟩):=by
       rw [h0];refine hAcl' _ huA' _ (by dsimp only at h2A;exact (ca p (fe rfl):p ⟨1+1,by omega⟩=p ⟨2,by omega⟩) ▸ h2A) ?_
       intro he;have:=ca Fin.val (hp.1 (h0.trans he));dsimp only at this;omega
      rw [hp.2] at ha;dsimp only at ha;omega
     ·have l1:IP G (pL-1) (fun t=>p ⟨pL-t.val,by omega⟩):=
       ⟨fun x y h=>fe (by have:=ca Fin.val (hp.1 h);dsimp only at this;omega),fun x y=>by rw [hp.2];dsimp only;omega⟩
      exact hv_max _ hb1B ⟨pL-1,fun t=>p ⟨pL-t.val,by omega⟩,by rw [even_iff] at hpe;rw [odd_iff];omega,by omega,
       l1,by dsimp only;exact (ca p (fe (sub_zero pL))).trans hL,
       by dsimp only;exact ca p (fe (by dsimp only;omega)),
       by dsimp only;rw [show (⟨pL-(pL-1),by omega⟩:Fin (pL+1))=⟨1,by omega⟩ from fe (by dsimp only;omega),h1];exact hwA⟩
    rcases hmem with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    ·have ha:G.Adj (S'.s1 ⟨0,x5 S'.L1⟩) (S'.s1 j):=by rw [S'.ha0];exact hAcl' _ huA' _ hwA hwu.symm
     rw [S'.hs1.2] at ha;dsimp only at ha
     exact r8 _ _ r5 (by rw [even_iff] at r5;omega) i9 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L3+1+S'.L2+1≤ S'.L1+S'.L3+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L3+1+S'.L2+1-(S'.L1+S'.L3+1)-1)=0 by omega,S'.hb0]) (by dsimp only;rw [dif_pos (by omega),dif_pos (by omega)];exact ca S'.s1 (fe (by dsimp only;omega)))
    ·exact False.elim (S'.ha12 ⟨0,x5 S'.L1⟩ j (by rw [S'.ha0];exact hAcl' _ huA' _ hwA hwu.symm))
    ·have ha:=(S'.ha13 ⟨0,x5 S'.L1⟩ j).mp (by rw [S'.ha0];exact hAcl' _ huA' _ hwA hwu.symm);dsimp only at ha;have:=S'.hL3
     exact r8 _ _ r5 (by rw [even_iff] at r5;omega) i9 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L3+1+S'.L2+1≤ S'.L1+S'.L3+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L3+1+S'.L2+1-(S'.L1+S'.L3+1)-1)=0 by omega,S'.hb0]) (by dsimp only;rw [dif_pos (by omega),dif_neg (by omega)];exact ca S'.s3 (fe (by dsimp only;omega)))
    ·have ha:=(S'.ha14 ⟨0,x5 S'.L1⟩ j).mp (by rw [S'.ha0];exact hAcl' _ huA' _ hwA hwu.symm);dsimp only at ha;have:=S'.hL4
     have qh:=c2 S'.hs1 S'.hs4 S'.hd14 S'.ha14
     have i4:=c2 qh (b6 S'.hs2)
      (fun i j'=>by split_ifs;exact S'.hd12 _ _;exact fun he=>S'.hd24 _ _ he.symm)
      (fun i j'=>by split_ifs;exact ⟨fun ha'=>absurd ha' (S'.ha12 _ _),fun h=>by omega⟩;rw [G.adj_comm,S'.ha24];dsimp only;have:=i.isLt;have:=j'.isLt;have:=S'.hL4;omega)
     have a7:=hev'.2.2 _ _ i4 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L4+1+S'.L2+1≤ S'.L1+S'.L4+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L4+1+S'.L2+1-(S'.L1+S'.L4+1)-1)=0 by omega,S'.hb0])
     exact r8 _ _ a7 (by rw [even_iff] at a7;omega) i4 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L4+1+S'.L2+1≤ S'.L1+S'.L4+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L4+1+S'.L2+1-(S'.L1+S'.L4+1)-1)=0 by omega,S'.hb0]) (by dsimp only;rw [dif_pos (by omega),dif_neg (by omega)];exact ca S'.s4 (fe (by dsimp only;omega)))
   ·
    have t7:∀ (pL:ℕ) (p:Fin (pL+1)→V),Even pL→4≤ pL→IP G pL p→
     p ⟨0,by omega⟩=u→p ⟨pL,by omega⟩=v→p ⟨pL-1,by omega⟩=w→False:=by
     intro pL p hpe hp4 hp h0 hL hL1
     have kr:IP G (pL-1) (fun t=>p ⟨t.val,by omega⟩):=⟨fun x y h=>fe (by have:=ca Fin.val (hp.1 h);dsimp only at this;exact this),fun x y=>hp.2 _ _⟩
     have ⟨_,hor⟩:=h_pq' _ _ (by rw [even_iff] at hpe;rw [odd_iff];omega) kr (by dsimp only;rw [h0];exact huA') (by dsimp only;rw [hL1];exact hwB)
     rcases hor with ⟨h1A,_⟩|⟨h2B,_⟩
     ·exact hu_max _ h1A ⟨_,fun t=>p ⟨t.val,by omega⟩,by rw [even_iff] at hpe;rw [odd_iff];omega,by omega,kr,h0,rfl,by dsimp only;rw [hL1];exact hwB⟩
     ·have ha:G.Adj (p ⟨pL,by omega⟩) (p ⟨pL-1-1,by omega⟩):=by
       rw [hL];exact hBcl' _ hvB' _ h2B (fun he=>by have:=ca Fin.val (hp.1 (hL.trans he));dsimp only at this;omega)
      rw [hp.2] at ha;dsimp only at ha;omega
    rcases hmem with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
    ·exact False.elim (S'.ha12 j ⟨0,x5 S'.L2⟩ (by rw [S'.hb0];exact (hBcl' _ hvB' _ hwB hwv.symm).symm))
    ·have ha:G.Adj (S'.s2 ⟨0,x5 S'.L2⟩) (S'.s2 j):=by rw [S'.hb0];exact hBcl' _ hvB' _ hwB hwv.symm
     rw [S'.hs2.2] at ha;dsimp only at ha
     exact t7 _ _ r5 (by omega) i9 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L3+1+S'.L2+1≤ S'.L1+S'.L3+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L3+1+S'.L2+1-(S'.L1+S'.L3+1)-1)=0 by omega,S'.hb0]) (by dsimp only;rw [dif_neg (by omega)];exact ca S'.s2 (fe (by dsimp only;omega)))
    ·have ha:=(S'.ha23 ⟨0,x5 S'.L2⟩ j).mp (by rw [S'.hb0];exact hBcl' _ hvB' _ hwB hwv.symm);dsimp only at ha;have:=S'.hL3
     exact t7 _ _ r5 (by rw [even_iff] at r5;omega) i9 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L3+1+S'.L2+1≤ S'.L1+S'.L3+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L3+1+S'.L2+1-(S'.L1+S'.L3+1)-1)=0 by omega,S'.hb0]) (by dsimp only;rw [dif_pos (by omega),dif_neg (by omega)];exact ca S'.s3 (fe (by dsimp only;omega)))
    ·have ha:=(S'.ha24 ⟨0,x5 S'.L2⟩ j).mp (by rw [S'.hb0];exact hBcl' _ hvB' _ hwB hwv.symm);dsimp only at ha;have:=S'.hL4
     have qh:=c2 S'.hs1 S'.hs4 S'.hd14 S'.ha14
     have i4:=c2 qh (b6 S'.hs2)
      (fun i j'=>by split_ifs;exact S'.hd12 _ _;exact fun he=>S'.hd24 _ _ he.symm)
      (fun i j'=>by split_ifs;exact ⟨fun ha'=>absurd ha' (S'.ha12 _ _),fun h=>by omega⟩;rw [G.adj_comm,S'.ha24];dsimp only;have:=i.isLt;have:=j'.isLt;have:=S'.hL4;omega)
     have a7:=hev'.2.2 _ _ i4 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L4+1+S'.L2+1≤ S'.L1+S'.L4+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L4+1+S'.L2+1-(S'.L1+S'.L4+1)-1)=0 by omega,S'.hb0])
     exact t7 _ _ a7 (by rw [even_iff] at a7;omega) i4 (by simp only [zero_le,↓reduceDIte,S'.ha0]) (by simp only [show ¬(S'.L1+S'.L4+1+S'.L2+1≤ S'.L1+S'.L4+1) by omega,↓reduceDIte,show S'.L2-(S'.L1+S'.L4+1+S'.L2+1-(S'.L1+S'.L4+1)-1)=0 by omega,S'.hb0]) (by dsimp only;rw [dif_pos (by omega),dif_neg (by omega)];exact ca S'.s4 (fe (by dsimp only;omega)))
   ·exact l6 hCAB
  have e9:=y8 hA S' T hTne hTcc kh.1 kh.2.1 kh.2.2.1 kh.2.2.2 (u3 huA').2.1 (u3 hvB').2.1
  have o5:=y8 hA (w2 S') T hTne hTcc
   kh.2.1 kh.1 (fun i=>kh.2.2.1 _) (fun i=>kh.2.2.2 _) (u3 hvB').2.1 (u3 huA').2.1
  dsimp only at e9 o5
  have l7:a'≠u:=by rw [←S'.ha0];exact fun he=>by have:=z9 (S'.hs1.1 he);dsimp only at this;omega
  have l4:a'≠v:=by rw [←S'.hb0];exact S'.hd12 _ _
  have m9:c≠u:=by rw [←S'.ha0];exact (S'.hd13 _ _).symm
  have n0:c≠v:=by rw [←S'.hb0];exact (S'.hd23 _ _).symm
  have n9:d≠u:=by rw [←S'.ha0];exact (S'.hd14 _ _).symm
  have n2:d≠v:=by rw [←S'.hb0];exact (S'.hd24 _ _).symm
  have vj:∀ i:Fin n,G.Adj a' (Z' i)→(¬G.Adj c (Z' i)∧IC G T c)∧(¬G.Adj d (Z' i)∧IC G T d):=fun i h=>by
   have o6:¬IC G T a':=fun hC=>kg a' l7 l4 (Ol ⟨⟨S'.L1,by omega⟩,rfl⟩) hC i h
   have hcC:IC G T c:=by rcases e9 with ⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩;exact absurd h1 o6;exact absurd h1 o6;exact h1
   have hdC:IC G T d:=by rcases e9 with ⟨h1,_⟩|⟨h1,_⟩|⟨_,h2⟩;exact absurd h1 o6;exact absurd h1 o6;exact h2
   exact ⟨⟨fun hcz=>kg c m9 n0 (u9 (u9 (Ol ⟨⟨0,by omega⟩,rfl⟩))) hcC _ hcz,hcC⟩,
    ⟨fun hdz=>kg d n9 n2 (u9 (u9 (u9 ⟨⟨0,by omega⟩,rfl⟩))) hdC _ hdz,hdC⟩⟩
  have g9:∀ i:Fin n,a'≠Z' i:=fun i he=>by
   have o3:IC G T c∨IC G T d:=by rcases e9 with ⟨_,h2⟩|⟨_,h2⟩|⟨h1,_⟩;exact Or.inl h2;exact Or.inr h2;exact Or.inl h1
   rcases o3 with hcC|hdC
   ·exact kg c m9 n0 (Or.inr (Or.inr (Or.inl ⟨⟨0,by omega⟩,rfl⟩))) hcC i (by rw [←he];exact ((S'.ha13 ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩).symm)
   ·exact kg d n9 n2 (Or.inr (Or.inr (Or.inr ⟨⟨0,by omega⟩,rfl⟩))) hdC i (by rw [←he];exact ((S'.ha14 ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩).symm)
  let m1:V→Prop:=fun w=>(∃ i:Fin n,Z' i=w)∨(∃ i:Fin n,G.Adj w (Z' i))
  obtain ⟨ia'',hia'',l8⟩:=w6 m1
   (fun t:Fin (S'.L1-1+1)=>S'.s1 ⟨t.val,by omega⟩)
   ⟨⟨0,by omega⟩,Or.inr ⟨⟨0,by omega⟩,by dsimp only;rw [S'.ha0];exact (u3 huA').2.2.1⟩⟩
  obtain ⟨ib'',hib'',l2⟩:=w6 m1 S'.s2
   ⟨⟨0,by omega⟩,Or.inr ⟨⟨n-1,by omega⟩,by rw [S'.hb0];exact (u3 hvB').2.2.1⟩⟩
  let Zset:Set V:={z|∃ i:Fin n,Z' i=z}
  let A_Z:Set V:=if ∃ i:Fin n,Z' i=S'.s1 ⟨ia''.val,by omega⟩ then {S'.s1 ⟨ia''.val,by omega⟩}
   else {z|z∈Zset∧G.Adj (S'.s1 ⟨ia''.val,by omega⟩) z}
  let B_Z:Set V:=if ∃ i:Fin n,Z' i=S'.s2 ib'' then {S'.s2 ib''}
   else {z|z∈Zset∧G.Adj (S'.s2 ib'') z}
  have kk:A_Z⊆Zset:=fun z hz=>by
   dsimp only [A_Z] at hz;split_ifs at hz with h;exact (Set.mem_singleton_iff.mp hz) ▸ h;exact hz.1
  have kx:B_Z⊆Zset:=fun z hz=>by
   dsimp only [B_Z] at hz;split_ifs at hz with h;exact (Set.mem_singleton_iff.mp hz) ▸ h;exact hz.1
  have m3:∀ (a b:V) (ha:a∈Zset) (hb:b∈Zset),(G.induce Zset).Reachable ⟨a,ha⟩ ⟨b,hb⟩:=by
   rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
   by_cases hle:i.val≤ j.val
   ·have hr':=c6 (G:=G) (D:=Zset)
     (q:=fun t:Fin (j.val-i.val+1)=>Z' ⟨i.val+t.val,by omega⟩)
     (fun t=>⟨⟨i.val+t.val,by omega⟩,rfl⟩)
     ⟨fun p q h=>fe (by have:=ca Fin.val (hZi h);dsimp only at this;omega),fun p q=>by rw [hZa];dsimp only;omega⟩
    have h0':(⟨Z' ⟨i.val+0,by omega⟩,⟨⟨i.val+0,by omega⟩,rfl⟩⟩:↥Zset)=⟨Z' i,⟨i,rfl⟩⟩:=Subtype.ext (ca Z' (fe (by dsimp only;omega)))
    have h1':(⟨Z' ⟨i.val+(j.val-i.val),by omega⟩,⟨⟨i.val+(j.val-i.val),by omega⟩,rfl⟩⟩:↥Zset)=⟨Z' j,⟨j,rfl⟩⟩:=Subtype.ext (ca Z' (fe (by dsimp only;omega)))
    exact h0' ▸ h1' ▸ hr'
   ·have hr':=c6 (G:=G) (D:=Zset)
     (q:=fun t:Fin (i.val-j.val+1)=>Z' ⟨i.val-t.val,by omega⟩)
     (fun t=>⟨⟨i.val-t.val,by omega⟩,rfl⟩)
     ⟨fun p q h=>fe (by have:=ca Fin.val (hZi h);dsimp only at this;omega),fun p q=>by rw [hZa];dsimp only;omega⟩
    have h0':(⟨Z' ⟨i.val-0,by omega⟩,⟨⟨i.val-0,by omega⟩,rfl⟩⟩:↥Zset)=⟨Z' i,⟨i,rfl⟩⟩:=Subtype.ext (ca Z' (fe (by dsimp only;omega)))
    have h1':(⟨Z' ⟨i.val-(i.val-j.val),by omega⟩,⟨⟨i.val-(i.val-j.val),by omega⟩,rfl⟩⟩:↥Zset)=⟨Z' j,⟨j,rfl⟩⟩:=Subtype.ext (ca Z' (fe (by dsimp only;omega)))
    exact h0' ▸ h1' ▸ hr'
  obtain ⟨lenZ,Zp,hZpm,hZpi,hZp_0,hZpL,hzna,jn⟩:=q3
   (G:=G) (D:=Zset) (A:=A_Z) (B:=B_Z) kk kx (by
    have e5:∃ z,z∈A_Z:=by
     dsimp only [A_Z];split_ifs with h
     ·exact ⟨_,rfl⟩
     ·obtain ⟨i,hi⟩:=hia''.resolve_left (fun ⟨i,he⟩=>h ⟨i,he⟩);exact ⟨Z' i,⟨i,rfl⟩,hi⟩
    have o8:∃ z,z∈B_Z:=by
     dsimp only [B_Z];split_ifs with h
     ·exact ⟨_,rfl⟩
     ·obtain ⟨i,hi⟩:=hib''.resolve_left (fun ⟨i,he⟩=>h ⟨i,he⟩);exact ⟨Z' i,⟨i,rfl⟩,hi⟩
    obtain ⟨za,yv⟩:=e5;obtain ⟨zb,ym⟩:=o8
    exact ⟨za,yv,zb,ym,m3 za zb (kk yv) (kx ym)⟩)
  let zq:=S'.L1-1-ia''.val
  let pA:Fin (zq+1)→V:=fun t=>S'.s1 ⟨S'.L1-1-t.val,by omega⟩
  have hpA:IP G zq pA:=⟨fun x y h=>fe (by have:=ca Fin.val (S'.hs1.1 h);dsimp only at this;omega),fun x y=>by rw [S'.hs1.2];dsimp only;omega⟩
  have vh:∀ t:Fin (zq+1),t.val < zq→∀ z∈Zset,pA t≠z∧¬G.Adj (pA t) z:=by
   rintro t ht _ ⟨i,rfl⟩
   have hno:=l8 ⟨S'.L1-1-t.val,by omega⟩ (by dsimp only;omega)
   exact ⟨fun he=>hno (Ol ⟨i,he.symm⟩),fun ha=>hno (u9 ⟨i,ha⟩)⟩
  have t6:ia''.val≤ S'.L1-1:=by have:=ia''.isLt;omega
  have r9:ib''.val≤ S'.L2:=by have:=ib''.isLt;omega
  have jl:∃ (M1:ℕ) (P1:Fin (M1+1)→V) (z0:ℕ),
   z0≤ M1∧IP G M1 P1∧P1 ⟨0,by omega⟩=a1∧
   P1 ⟨M1,by omega⟩=Zp ⟨lenZ,by omega⟩∧
   (∀ t:Fin (M1+1),t.val < z0→∃ j:Fin (S'.L1+1),j.val < S'.L1∧P1 t=S'.s1 j)∧
   (∀ t:Fin (M1+1),z0≤ t.val→P1 t∈Zset)∧
   (∀ t:Fin (M1+1),t.val < M1→P1 t∉B_Z):=by
   by_cases e7:∃ i:Fin n,Z' i=S'.s1 ⟨ia''.val,by omega⟩
   ·have qk:Zp ⟨0,by omega⟩=S'.s1 ⟨ia''.val,by omega⟩:=by
     have:=hZp_0;dsimp only [A_Z] at this;rwa [if_pos e7,Set.mem_singleton_iff] at this
    have qw:=c3 hpA hZpi
     ((ca S'.s1 (fe (by dsimp only [zq];omega))).trans qk.symm)
     (fun i j hi _=>(vh i hi _ (hZpm j)).1)
     (fun i j hi _=>(vh i hi _ (hZpm j)).2)
    refine ⟨zq+lenZ,_,zq,by omega,qw,by simp [pA,a1],
     by
      dsimp only
      split_ifs with h0
      ·exact (ca S'.s1 (fe (by dsimp only [zq];omega))).trans (qk.symm.trans (ca Zp (fe (by dsimp only;omega))))
      ·exact ca Zp (fe (by dsimp only;omega)),
     fun t ht=>⟨⟨S'.L1-1-t.val,by omega⟩,by dsimp only [zq] at ht;dsimp only;omega,by rw [dif_pos (by omega)]⟩,
     fun t ht=>by
      split_ifs with hle
      ·have heq:S'.s1 ⟨ia''.val,by omega⟩=pA ⟨t.val,by omega⟩:=ca S'.s1 (fe (by dsimp only [zq];omega))
       exact heq ▸ e7
      ·exact hZpm _,
     fun t ht hm=>by
      split_ifs at hm with hle
      ·by_cases hlt:t.val < zq
       ·exact (vh ⟨t.val,by omega⟩ hlt _ (kx hm)).1 rfl
       ·have heq:pA ⟨t.val,by omega⟩=Zp ⟨0,by omega⟩:=(ca S'.s1 (fe (by dsimp only [zq];omega))).trans qk.symm
        exact jn ⟨0,by omega⟩ (by dsimp only;omega) (heq ▸ hm)
      ·exact jn ⟨t.val-zq,by omega⟩ (by dsimp only;omega) hm⟩
   ·have a6:G.Adj (S'.s1 ⟨ia''.val,by omega⟩) (Zp ⟨0,by omega⟩):=by
     have:=hZp_0;dsimp only [A_Z] at this;rw [if_neg e7] at this;exact this.2
    have ji:=c2 hpA hZpi
     (fun i j=>by
      by_cases hi:i.val=zq
      ·have kp:pA i=S'.s1 ⟨ia''.val,by omega⟩:=ca S'.s1 (fe (by dsimp only [zq];omega))
       obtain ⟨k,hk⟩:=hZpm j;exact fun he=>e7 ⟨k,hk.trans (he.symm.trans kp)⟩
      ·exact (vh i (by omega) _ (hZpm j)).1)
     (fun i j=>by
      by_cases hi:i.val=zq
      ·have kp:pA i=S'.s1 ⟨ia''.val,by omega⟩:=ca S'.s1 (fe (by dsimp only [zq];omega))
       rw [kp]
       exact ⟨fun ha=>⟨hi,by by_contra hj;exact hzna j (by omega) (by dsimp only [A_Z];rw [if_neg e7];exact ⟨hZpm j,ha⟩)⟩,
        fun ⟨_,hj⟩=>by rw [show j=⟨0,by omega⟩ from fe hj];exact a6⟩
      ·exact ⟨fun ha=>absurd ha (vh i (by omega) _ (hZpm j)).2,fun h=>by omega⟩)
    refine ⟨zq+lenZ+1,_,zq+1,by omega,ji,by simp [pA,a1],
     by dsimp only;rw [dif_neg (by omega)];exact ca Zp (fe (by dsimp only;omega)),
     fun t ht=>⟨⟨S'.L1-1-t.val,by omega⟩,by dsimp only [zq] at ht;dsimp only;omega,by rw [dif_pos (by omega)]⟩,
     fun t ht=>by simp only [show ¬(t.val≤ zq) by omega,↓reduceDIte];exact hZpm _,
     fun t ht hm=>by
      split_ifs at hm with hle
      ·by_cases hlt:t.val < zq
       ·exact (vh ⟨t.val,by omega⟩ hlt _ (kx hm)).1 rfl
       ·obtain ⟨k,hk⟩:=kx hm;exact e7 ⟨k,hk.trans (ca S'.s1 (fe (by dsimp only [zq];omega)))⟩
      ·exact jn ⟨t.val-zq-1,by omega⟩ (by dsimp only;omega) hm⟩
  obtain ⟨M1,P1,z0,hz0_le,hP1_ind,hP1_0,hP1_end,hP1_S1,hP1_Z,n7⟩:=jl
  let zv:=S'.L2-ib''.val
  let pB:Fin (zv+1)→V:=fun t=>S'.s2 ⟨ib''.val+t.val,by omega⟩
  have hpB:IP G zv pB:=b7 S'.hs2 (by omega:ib''.val≤ S'.L2) le_rfl
  have qd:∀ t:Fin (zv+1), 0 < t.val→∀ z∈Zset,pB t≠z∧¬G.Adj (pB t) z:=by
   rintro t ht _ ⟨i,rfl⟩
   have hno:=l2 ⟨ib''.val+t.val,by omega⟩ (by dsimp only;omega)
   exact ⟨fun he=>hno (Ol ⟨i,he.symm⟩),fun ha=>hno (u9 ⟨i,ha⟩)⟩
  have kn:∃ (Lp:ℕ) (P_ab:Fin (Lp+1)→V) (z1:ℕ),
   z0≤ z1∧z1≤ Lp∧IP G Lp P_ab∧
   P_ab ⟨0,by omega⟩=a1∧P_ab ⟨Lp,by omega⟩=b'∧
   (∀ t:Fin (Lp+1),t.val < z0→∃ j:Fin (S'.L1+1),j.val < S'.L1∧P_ab t=S'.s1 j)∧
   (∀ t:Fin (Lp+1),z0≤ t.val→t.val≤ z1→P_ab t∈Zset)∧
   (∀ t:Fin (Lp+1),z1 < t.val→∃ j:Fin (S'.L2+1),P_ab t=S'.s2 j):=by
   by_cases e8:∃ i:Fin n,Z' i=S'.s2 ib''
   ·have i3:Zp ⟨lenZ,by omega⟩=S'.s2 ib'':=by
     have:=hZpL;dsimp only [B_Z] at this;rwa [if_pos e8,Set.mem_singleton_iff] at this
    have qw:=c3 hP1_ind hpB (hP1_end.trans (by simpa [pB] using i3))
     (fun i j hi hj=>by
      by_cases hiz:i.val < z0
      ·obtain ⟨j1,_,hj1⟩:=hP1_S1 i hiz;rw [hj1];exact S'.hd12 _ _
      ·exact (qd j hj _ (hP1_Z i (by omega))).1.symm)
     (fun i j hi hj=>by
      by_cases hiz:i.val < z0
      ·obtain ⟨j1,_,hj1⟩:=hP1_S1 i hiz;rw [hj1];exact S'.ha12 _ _
      ·exact fun ha=>(qd j hj _ (hP1_Z i (by omega))).2 ha.symm)
    refine ⟨M1+zv,_,M1,hz0_le,by omega,qw,by dsimp only;rw [dif_pos (zero_le _)];exact hP1_0,
     by
      dsimp only
      split_ifs with h0
      ·exact (ca P1 (fe (by dsimp only;omega))).trans (hP1_end.trans (i3.trans (ca S'.s2 (fe (by dsimp only [zv];omega)))))
      ·exact ca S'.s2 (fe (by dsimp only [zv];omega)),
     fun t ht=>by simp only [show t.val≤ M1 by omega,↓reduceDIte];exact hP1_S1 _ ht,
     fun t h1 h2=>by simp only [show t.val≤ M1 by omega,↓reduceDIte];exact hP1_Z _ h1,
     fun t ht=>by simp only [show ¬(t.val≤ M1) by omega,↓reduceDIte];exact ⟨_,rfl⟩⟩
   ·have a5:G.Adj (S'.s2 ib'') (Zp ⟨lenZ,by omega⟩):=by
     have:=hZpL;dsimp only [B_Z] at this;rw [if_neg e8] at this;exact this.2
    have ji:=c2 hP1_ind hpB
     (fun i j=>by
      by_cases hiz:i.val < z0
      ·obtain ⟨j1,_,hj1⟩:=hP1_S1 i hiz;rw [hj1];exact S'.hd12 _ _
      ·by_cases hj0:j.val=0
       ·have vd:pB j=S'.s2 ib'':=ca S'.s2 (fe (by dsimp only;omega))
        obtain ⟨k,hk⟩:=hP1_Z i (by omega);exact fun he=>e8 ⟨k,hk.trans (he.trans vd)⟩
       ·exact (qd j (by omega) _ (hP1_Z i (by omega))).1.symm)
     (fun i j=>by
      by_cases hiz:i.val < z0
      ·obtain ⟨j1,_,hj1⟩:=hP1_S1 i hiz;rw [hj1];exact ⟨fun ha=>absurd ha (S'.ha12 _ _),fun h=>by omega⟩
      ·by_cases hj0:j.val=0
       ·have vd:pB j=S'.s2 ib'':=ca S'.s2 (fe (by dsimp only;omega))
        rw [vd]
        constructor
        ·intro ha;refine ⟨by
          by_contra hlt;exact n7 i (by omega) (by dsimp only [B_Z];rw [if_neg e8];exact ⟨hP1_Z i (by omega),ha.symm⟩),hj0⟩
        ·rintro ⟨hiM,_⟩;rw [show i=⟨M1,by omega⟩ from fe hiM,hP1_end];exact a5.symm
       ·exact ⟨fun ha=>False.elim ((qd j (by omega) _ (hP1_Z i (by omega))).2 ha.symm),fun h=>by omega⟩)
    refine ⟨M1+zv+1,_,M1,hz0_le,by omega,ji,by dsimp only;rw [dif_pos (zero_le _)];exact hP1_0,
     by dsimp only;rw [dif_neg (by omega)];exact ca S'.s2 (fe (by dsimp only [zv];omega)),
     fun t ht=>by simp only [show t.val≤ M1 by omega,↓reduceDIte];exact hP1_S1 _ ht,
     fun t h1 h2=>by simp only [show t.val≤ M1 by omega,↓reduceDIte];exact hP1_Z _ h1,
     fun t ht=>by simp only [show ¬(t.val≤ M1) by omega,↓reduceDIte];exact ⟨_,rfl⟩⟩
  obtain ⟨Lp,P_ab,z1,hz0_le_z1,hz1_le_Lp,hPi,hPab_0,hPab_L,hPS1,hPZ,vk⟩:=kn
  have jd:∀ t:Fin (Lp+1),P_ab t≠a':=fun t he=>by
   by_cases h1:t.val < z0
   ·obtain ⟨j,hj,hje⟩:=hPS1 t h1;have:=z9 (S'.hs1.1 (hje.symm.trans he));dsimp only at this;omega
   ·by_cases h2:t.val≤ z1
    ·obtain ⟨i,hi⟩:=hPZ t (by omega) h2;exact g9 i (he.symm.trans hi.symm)
    ·obtain ⟨j,hje⟩:=vk t (by omega);exact S'.hd12 _ j (he.symm.trans hje)
  let Hm:=S'.L3+S'.L4+2
  let Hf:Fin Hm→V:=fun i=>if h:i.val≤ S'.L3 then S'.s3 ⟨i.val,by omega⟩ else S'.s4 ⟨Hm-1-i.val,by omega⟩
  let H:IH G:={
   len:=Hm,hlen:=by omega,f:=Hf,
   hinj:=fun i j hij=>by
    dsimp only [Hf] at hij;split_ifs at hij with h1 h2
    ·exact fe (by have hv:=ca Fin.val (S'.hs3.1 hij);dsimp only at hv;exact hv)
    ·exact absurd hij (S'.hd34 _ _)
    ·exact absurd hij.symm (S'.hd34 _ _)
    ·have:=z9 (S'.hs4.1 hij);dsimp only at this;exact fe (by omega),
   hadj:=fun i j hij=>by
    have kb:∀ x y:Fin Hm,x.val < y.val→(G.Adj (Hf x) (Hf y)↔CA Hm x y):=by
     intro x y hlt;dsimp only [Hf,CA]
     by_cases hx:x.val≤ S'.L3
     ·simp only [hx,↓reduceDIte]
      by_cases hy:y.val≤ S'.L3
      ·simp only [hy,↓reduceDIte];rw [S'.hs3.2];dsimp only;omega
      ·simp only [hy,↓reduceDIte];rw [S'.ha34];dsimp only;omega
     ·simp only [hx,↓reduceDIte,show ¬(y.val≤ S'.L3) by omega];rw [S'.hs4.2];dsimp only;omega
    rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
    ·exact kb i j h
    ·rw [G.adj_comm,kb j i h];unfold CA;omega}
  have yw:H.f ⟨0,by dsimp only [H,Hm];omega⟩=c:=by simp [H,Hf,c]
  have vq:H.f ⟨S'.L3,by dsimp only [H,Hm];omega⟩=c':=by simp [H,Hf,c']
  have kw:H.f ⟨S'.L3+1,by dsimp only [H,Hm];omega⟩=d':=by simp [H,Hf,d',show ¬(S'.L3+1≤ S'.L3) by omega];congr 1;exact fe (by dsimp only [Hm];omega)
  have yh:H.f ⟨Hm-1,by dsimp only [H,Hm];omega⟩=d:=by simp [H,Hf,d,show ¬(Hm-1≤ S'.L3) by dsimp only [Hm];omega]
  have m2:∀ i:Fin Hm,H.f i≠a':=fun i=>by dsimp only [H,Hf];split_ifs;exact (S'.hd13 _ _).symm;exact (S'.hd14 _ _).symm
  have f8:∀ t:Fin (Lp+1),(t.val < z0∨z1 < t.val)→∀ i:Fin Hm,P_ab t≠H.f i∧(i=⟨0,by omega⟩∨i=⟨Hm-1,by omega⟩→¬G.Adj (P_ab t) (H.f i)):=by
   intro t ht i
   rcases ht with h1|h2
   ·obtain ⟨j,hj,hje⟩:=hPS1 t h1;rw [hje]
    refine ⟨by dsimp only [H,Hf];split_ifs;exact S'.hd13 _ _;exact S'.hd14 _ _,fun hor=>?_⟩
    rcases hor with rfl|rfl<;>[rw [yw,S'.ha13];rw [yh,S'.ha14]]<;>omega
   ·obtain ⟨j,hje⟩:=vk t h2;rw [hje]
    refine ⟨by dsimp only [H,Hf];split_ifs;exact S'.hd23 _ _;exact S'.hd24 _ _,fun hor=>?_⟩
    rcases hor with rfl|rfl<;>[rw [yw,S'.ha23];rw [yh,S'.ha24]]<;>(dsimp only;have:=S'.hL3;have:=S'.hL4;omega)
  have qz:∃ t:Fin (Lp+1),G.Adj (P_ab t) c∨G.Adj (P_ab t) d:=by
   have s9:IC G {a'} (P_ab ⟨0,by omega⟩):=fun w hw=>by
    rw [ms hw,hPab_0];exact (S'.hs1.2 ⟨S'.L1-1,by omega⟩ ⟨S'.L1,by omega⟩).mpr (Or.inl (by dsimp only;omega))
   have kj:=z2 hA _ H P_ab {a'} rfl hPi (u2 a') (c7 G a')
    (fun i hm=>m2 i (ms hm))
    (fun t hm=>jd t (ms hm))
    (fun a=>by
     have hr1:=c6 (G:=G) (D:=((Finset.univ.image H.f∪Finset.univ.image P_ab:Finset V):Set V))
      (q:=P_ab) (fun t=>z8 (u7 _ (mem_univ _))) hPi
     have hadj:G.Adj (P_ab ⟨Lp,by omega⟩) (H.f ⟨S'.L3,by dsimp only [H,Hm];omega⟩):=by
      rw [hPab_L,vq];exact (S'.ha23 ⟨S'.L2,by omega⟩ ⟨S'.L3,by omega⟩).mpr ⟨rfl,rfl⟩
     exact hr1.trans ((SimpleGraph.Adj.reachable (G:=G.induce ((Finset.univ.image H.f∪Finset.univ.image P_ab:Finset V):Set V)) (u:=⟨P_ab ⟨Lp,by omega⟩,z8 (u7 _ (mem_univ _))⟩) (v:=⟨H.f ⟨S'.L3,by dsimp only [H,Hm];omega⟩,z7 (u7 _ (mem_univ _))⟩) hadj).trans (w9 H (fun i=>z7 (u7 _ (mem_univ _))) ⟨S'.L3,by dsimp only [H,Hm];omega⟩ a)))
    ⟨0,by dsimp only [H,Hm];omega⟩ ⟨Hm-1,by dsimp only [H,Hm];omega⟩
    (by rw [yw,yh];exact (S'.ha34 ⟨0,by omega⟩ ⟨0,by omega⟩).mpr (Or.inl ⟨rfl,rfl⟩))
    (by rw [yw,hPab_0];exact (S'.hd13 _ _)) (by rw [yh,hPab_0];exact (S'.hd14 _ _))
    (fun w hw=>by rw [ms hw,yw];exact ((S'.ha13 ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩).symm)
    (fun w hw=>by rw [ms hw,yh];exact ((S'.ha14 ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩).symm)
    s9
   rcases kj with ⟨t,ht⟩|⟨i,h1,h2,_,hiC⟩
   ·exact ⟨t,by rwa [yw,yh] at ht⟩
   ·exfalso;have ha:=(hiC a' (u1 a')).symm
    dsimp only [H,Hf] at ha;split_ifs at ha with hle
    ·rw [S'.ha13] at ha;exact h1 (fe ha.2)
    ·rw [S'.ha14] at ha;exact h2 (fe (by dsimp only at ha;have:=ha.2;have:=i.isLt;dsimp only [Hm] at *;omega))
  obtain ⟨jz,hjz_hit,p5⟩:=w5 (fun w=>G.Adj w c∨G.Adj w d) P_ab qz
  have l5:z0≤ jz.val∧jz.val≤ z1:=by
   by_contra hno';push Not at hno'
   have hor:jz.val < z0∨z1 < jz.val:=by omega
   exact hjz_hit.elim
    (fun ha=>(f8 jz hor ⟨0,by omega⟩).2 (Ol rfl) (yw ▸ ha))
    (fun ha=>(f8 jz hor ⟨Hm-1,by omega⟩).2 (u9 rfl) (yh ▸ ha))
  have hfinish (L3_ L4_:ℕ) (s3_:Fin (L3_+1)→V) (s4_:Fin (L4_+1)→V) (hL3_:1≤ L3_) (hL4_:1≤ L4_)
   (hs3_:IP G L3_ s3_) (hs4_:IP G L4_ s4_)
   (hd13_:∀ i j,S'.s1 i≠s3_ j) (hd14_:∀ i j,S'.s1 i≠s4_ j)
   (hd23_:∀ i j,S'.s2 i≠s3_ j) (hd24_:∀ i j,S'.s2 i≠s4_ j)
   (hd34_:∀ i j,s3_ i≠s4_ j)
   (ha13_:∀ i j,G.Adj (S'.s1 i) (s3_ j)↔i.val=S'.L1∧j.val=0)
   (ha14_:∀ i j,G.Adj (S'.s1 i) (s4_ j)↔i.val=S'.L1∧j.val=0)
   (ha23_:∀ i j,G.Adj (S'.s2 i) (s3_ j)↔i.val=S'.L2∧j.val=L3_)
   (ha24_:∀ i j,G.Adj (S'.s2 i) (s4_ j)↔i.val=S'.L2∧j.val=L4_)
   (ha34_:∀ i j,G.Adj (s3_ i) (s4_ j)↔(i.val=0∧j.val=0)∨(i.val=L3_∧j.val=L4_))
   (hnoT3:∀ j,s3_ j∉T) (hnoT4:∀ j,s4_ j∉T)
   (hc_hit_jz:G.Adj (P_ab jz) (s3_ ⟨0,by omega⟩))
   (hjm':∀ t:Fin (Lp+1),t.val < jz.val→¬(G.Adj (P_ab t) (s3_ ⟨0,by omega⟩)∨G.Adj (P_ab t) (s4_ ⟨0,by omega⟩)))
   (hsgp1':(IC G T a'∧IC G T (s3_ ⟨0,by omega⟩))∨
    (IC G T a'∧IC G T (s4_ ⟨0,by omega⟩))∨
    (IC G T (s3_ ⟨0,by omega⟩)∧IC G T (s4_ ⟨0,by omega⟩)))
   (hsgp2':(IC G T b'∧IC G T (s3_ ⟨L3_,by omega⟩))∨
    (IC G T b'∧IC G T (s4_ ⟨L4_,by omega⟩))∨
    (IC G T (s3_ ⟨L3_,by omega⟩)∧IC G T (s4_ ⟨L4_,by omega⟩)))
   (hno_c3:∀ j:Fin (L3_+1),IC G T (s3_ j)→∀ i:Fin n,¬G.Adj (s3_ j) (Z' i))
   (hno_c4:∀ j:Fin (L4_+1),IC G T (s4_ j)→∀ i:Fin n,¬G.Adj (s4_ j) (Z' i))
   (hno_a':IC G T a'→∀ i:Fin n,¬G.Adj a' (Z' i)):False:=by
   let c_:=s3_ ⟨0,by omega⟩;let ya:=s3_ ⟨L3_,by omega⟩
   let d_:=s4_ ⟨0,by omega⟩;let yn:=s4_ ⟨L4_,by omega⟩
   have h9:∀ i:Fin n,c_≠Z' i:=fun i he=>by
    have h1:¬IC G T c_:=fun hC=>(hZo i).2 (he ▸ hC)
    have h2:¬IC G T d_:=fun hC=>hno_c4 ⟨0,by omega⟩ hC i (by rw [←he];exact ((ha34_ ⟨0,by omega⟩ ⟨0,by omega⟩).mpr (Or.inl ⟨rfl,rfl⟩)).symm)
    rcases hsgp1' with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩;exact h1 h;exact h2 h;exact h1 h
   have g7:∀ i:Fin n,ya≠Z' i:=fun i he=>by
    have h1:¬IC G T ya:=fun hC=>(hZo i).2 (he ▸ hC)
    have h2:¬IC G T yn:=fun hC=>hno_c4 ⟨L4_,by omega⟩ hC i (by rw [←he];exact ((ha34_ ⟨L3_,by omega⟩ ⟨L4_,by omega⟩).mpr (Or.inr ⟨rfl,rfl⟩)).symm)
    rcases hsgp2' with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩;exact h1 h;exact h2 h;exact h1 h
   have g3:∀ i:Fin n,yn≠Z' i:=fun i he=>by
    have h1:¬IC G T yn:=fun hC=>(hZo i).2 (he ▸ hC)
    have h2:¬IC G T ya:=fun hC=>hno_c3 ⟨L3_,by omega⟩ hC i (by rw [←he];exact (ha34_ ⟨L3_,by omega⟩ ⟨L4_,by omega⟩).mpr (Or.inr ⟨rfl,rfl⟩))
    rcases hsgp2' with ⟨_,h⟩|⟨_,h⟩|⟨h,_⟩;exact h2 h;exact h1 h;exact h2 h
   have g8:∀ t:Fin (Lp+1),P_ab t≠c_:=fun t he=>by
    by_cases h1:t.val < z0
    ·obtain ⟨j,_,hj⟩:=hPS1 t h1;exact hd13_ j _ (hj.symm.trans he)
    ·by_cases h2:t.val≤ z1
     ·obtain ⟨i,hi⟩:=hPZ t (by omega) h2;exact h9 i (he.symm.trans hi.symm)
     ·obtain ⟨j,hj⟩:=vk t (by omega);exact hd23_ j _ (hj.symm.trans he)
   have g1:∀ t:Fin (Lp+1),P_ab t≠ya:=fun t he=>by
    by_cases h1:t.val < z0
    ·obtain ⟨j,_,hj⟩:=hPS1 t h1;exact hd13_ j _ (hj.symm.trans he)
    ·by_cases h2:t.val≤ z1
     ·obtain ⟨i,hi⟩:=hPZ t (by omega) h2;exact g7 i (he.symm.trans hi.symm)
     ·obtain ⟨j,hj⟩:=vk t (by omega);exact hd23_ j _ (hj.symm.trans he)
   have f9:∀ t:Fin (Lp+1),P_ab t≠yn:=fun t he=>by
    by_cases h1:t.val < z0
    ·obtain ⟨j,_,hj⟩:=hPS1 t h1;exact hd14_ j _ (hj.symm.trans he)
    ·by_cases h2:t.val≤ z1
     ·obtain ⟨i,hi⟩:=hPZ t (by omega) h2;exact g3 i (he.symm.trans hi.symm)
     ·obtain ⟨j,hj⟩:=vk t (by omega);exact hd24_ j _ (hj.symm.trans he)
   obtain ⟨iz,hiz⟩:=hPZ jz l5.1 l5.2
   have p7:¬IC G T c_:=fun hC=>hno_c3 ⟨0,by omega⟩ hC iz (hiz ▸ hc_hit_jz).symm
   have i5:IC G T a':=by rcases hsgp1' with ⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩;exact h1;exact h1;exact absurd h1 p7
   have ke:IC G T d_:=by rcases hsgp1' with ⟨_,h2⟩|⟨_,h2⟩|⟨_,h2⟩;exact absurd h2 p7;exact h2;exact h2
   have m4:∀ i:Fin n,¬G.Adj a' (Z' i):=hno_a' i5
   have t9:∀ i:Fin n,¬G.Adj d_ (Z' i):=hno_c4 ⟨0,by omega⟩ ke
   have vv:∀ t:Fin (Lp+1),G.Adj a' (P_ab t)↔t.val=0:=fun t=>by
    constructor
    ·intro ha
     by_cases h1:t.val < z0
     ·obtain ⟨j,hj,hje⟩:=hPS1 t h1;rw [hje,S'.hs1.2] at ha;dsimp only [a'] at ha
      have:j.val=S'.L1-1:=by omega
      have heq:P_ab t=P_ab ⟨0,by omega⟩:=by rw [hje,hPab_0];congr 1;exact fe this
      exact z9 (hPi.1 heq)
     ·by_cases h2:t.val≤ z1
      ·obtain ⟨i,hi⟩:=hPZ t (by omega) h2;exact absurd (hi.symm ▸ ha) (m4 i)
      ·obtain ⟨j,hje⟩:=vk t (by omega);exact absurd (hje ▸ ha) (S'.ha12 _ j)
    ·intro h0;rw [show t=⟨0,by omega⟩ from fe h0,hPab_0]
     exact (S'.hs1.2 ⟨S'.L1,by omega⟩ ⟨S'.L1-1,by omega⟩).mpr (Or.inr (by dsimp only;omega))
   let Hm_:=L3_+L4_+2
   let Hf_:Fin Hm_→V:=fun i=>if h:i.val≤ L3_ then s3_ ⟨i.val,by omega⟩ else s4_ ⟨Hm_-1-i.val,by omega⟩
   let H_:IH G:={
    len:=Hm_,hlen:=by omega,f:=Hf_,
    hinj:=fun i j hij=>by
     dsimp only [Hf_] at hij;split_ifs at hij with h1 h2
     ·exact fe (by have hv:=ca Fin.val (hs3_.1 hij);dsimp only at hv;exact hv)
     ·exact absurd hij (hd34_ _ _)
     ·exact absurd hij.symm (hd34_ _ _)
     ·have:=z9 (hs4_.1 hij);dsimp only at this;exact fe (by omega),
    hadj:=fun i j hij=>by
     have kb:∀ x y:Fin Hm_,x.val < y.val→(G.Adj (Hf_ x) (Hf_ y)↔CA Hm_ x y):=by
      intro x y hlt;dsimp only [Hf_,CA]
      by_cases hx:x.val≤ L3_
      ·simp only [hx,↓reduceDIte]
       by_cases hy:y.val≤ L3_
       ·simp only [hy,↓reduceDIte];rw [hs3_.2];dsimp only;omega
       ·simp only [hy,↓reduceDIte];rw [ha34_];dsimp only;omega
      ·simp only [hx,↓reduceDIte,show ¬(y.val≤ L3_) by omega];rw [hs4_.2];dsimp only;omega
     rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
     ·exact kb i j h
     ·rw [G.adj_comm,kb j i h];unfold CA;omega}
   have o7:H_.f ⟨L3_,by dsimp only [H_,Hm_];omega⟩=ya:=by simp [H_,Hf_,ya]
   have qv:H_.f ⟨L3_+1,by dsimp only [H_,Hm_];omega⟩=yn:=by simp [H_,Hf_,yn,show ¬(L3_+1≤ L3_) by omega];congr 1;exact fe (by dsimp only [Hm_];omega)
   have jr:H_.f ⟨0,by dsimp only [H_,Hm_];omega⟩=c_:=by simp [H_,Hf_,c_]
   have ko:H_.f ⟨Hm_-1,by dsimp only [H_,Hm_];omega⟩=d_:=by simp [H_,Hf_,d_,show ¬(Hm_-1≤ L3_) by dsimp only [Hm_];omega]
   have p8:1≤ Lp:=by
    by_contra h0;exact S'.hd12 ⟨S'.L1-1,by omega⟩ ⟨S'.L2,by omega⟩ (by have h1:a1=P_ab ⟨0,by omega⟩:=hPab_0.symm;have h2:P_ab ⟨Lp,by omega⟩=b':=hPab_L;exact h1.trans ((ca P_ab (fe (by dsimp only;omega))).trans h2))
   have g2:jz.val < Lp:=by
    by_contra hge
    have:P_ab jz=b':=(ca P_ab (fe (by have:=jz.isLt;dsimp only;omega))).trans hPab_L
    rw [this,ha23_] at hc_hit_jz;dsimp only at hc_hit_jz;omega
   let Q_y:Fin (Lp-1-jz.val+1)→V:=fun t=>P_ab ⟨Lp-1-t.val,by omega⟩
   have kd:IP G (Lp-1-jz.val) Q_y:=⟨fun x y h=>fe (by have:=ca Fin.val (hPi.1 h);dsimp only at this;omega),fun x y=>by rw [hPi.2];dsimp only;omega⟩
   have e6:∃ t:Fin (Lp-1-jz.val+1),G.Adj (Q_y t) ya∨G.Adj (Q_y t) yn:=by
    have kj:=z2 hA _ H_ Q_y {b'} rfl kd (u2 b') (c7 G b')
     (fun i hm=>by have he:=ms hm;dsimp only [H_,Hf_] at he;split_ifs at he;exact (hd23_ _ _).symm he;exact (hd24_ _ _).symm he)
     (fun t hm=>by have he:=ms hm;rw [←hPab_L] at he;have:=z9 (hPi.1 he);dsimp only [Q_y] at this;omega)
     (fun a=>by
      have hr1:=c6 (G:=G) (D:=((Finset.univ.image H_.f∪Finset.univ.image Q_y:Finset V):Set V))
       (q:=Q_y) (fun t=>z8 (u7 _ (mem_univ _))) kd
      have hadj:G.Adj (Q_y ⟨Lp-1-jz.val,by omega⟩) (H_.f ⟨0,by dsimp only [H_,Hm_];omega⟩):=by
       rw [jr];dsimp only [Q_y];exact (ca P_ab (fe (by dsimp only;omega)):P_ab jz=P_ab ⟨Lp-1-(Lp-1-jz.val),by omega⟩) ▸ hc_hit_jz
      exact hr1.trans ((SimpleGraph.Adj.reachable (G:=G.induce ((Finset.univ.image H_.f∪Finset.univ.image Q_y:Finset V):Set V)) (u:=⟨Q_y ⟨Lp-1-jz.val,by omega⟩,z8 (u7 _ (mem_univ _))⟩) (v:=⟨H_.f ⟨0,by dsimp only [H_,Hm_];omega⟩,z7 (u7 _ (mem_univ _))⟩) hadj).trans (w9 H_ (fun i=>z7 (u7 _ (mem_univ _))) ⟨0,by dsimp only [H_,Hm_];omega⟩ a)))
     ⟨L3_,by dsimp only [H_,Hm_];omega⟩ ⟨L3_+1,by dsimp only [H_,Hm_];omega⟩
     (by rw [o7,qv];exact (ha34_ ⟨L3_,by omega⟩ ⟨L4_,by omega⟩).mpr (Or.inr ⟨rfl,rfl⟩))
     (by rw [o7];exact g1 _)
     (by rw [qv];exact f9 _)
     (fun w hw=>by rw [ms hw,o7];exact ((ha23_ ⟨S'.L2,by omega⟩ ⟨L3_,by omega⟩).mpr ⟨rfl,rfl⟩).symm)
     (fun w hw=>by rw [ms hw,qv];exact ((ha24_ ⟨S'.L2,by omega⟩ ⟨L4_,by omega⟩).mpr ⟨rfl,rfl⟩).symm)
     (fun w hw=>by rw [ms hw];dsimp only [Q_y];rw [←hPab_L,hPi.2];dsimp only;omega)
    rcases kj with ⟨t,ht⟩|⟨i,h1,h2,_,hiC⟩
    ·exact ⟨t,by rwa [o7,qv] at ht⟩
    ·exfalso;have ha:=(hiC b' (u1 b')).symm
     dsimp only [H_,Hf_] at ha;split_ifs at ha with hle
     ·rw [ha23_] at ha;exact h1 (fe ha.2)
     ·rw [ha24_] at ha;exact h2 (fe (by dsimp only at ha;have:=ha.2;have:=i.isLt;dsimp only [Hm_] at *;omega))
   obtain ⟨ty,yz⟩:=e6
   let jy:Fin (Lp+1):=⟨Lp-1-ty.val,by omega⟩
   have n8:G.Adj (P_ab jy) ya∨G.Adj (P_ab jy) yn:=yz
   have l9:z0≤ jy.val∧jy.val≤ z1:=by
    by_contra hno';push Not at hno'
    rcases (by omega:jy.val < z0∨z1 < jy.val) with h1|h2
    ·obtain ⟨j,hj,hje⟩:=hPS1 jy h1;rw [hje] at n8
     rcases n8 with ha|ha<;>[rw [ha13_] at ha;rw [ha14_] at ha]<;>omega
    ·obtain ⟨j,hje⟩:=vk jy h2;rw [hje] at n8
     have o9:j.val < S'.L2:=by
      by_contra hge
      have heq:P_ab jy=P_ab ⟨Lp,by omega⟩:=by rw [hje,hPab_L];congr 1;exact fe (by dsimp only;omega)
      have:=z9 (hPi.1 heq);dsimp only [jy] at this;omega
     rcases n8 with ha|ha<;>[rw [ha23_] at ha;rw [ha24_] at ha]<;>omega
   obtain ⟨iy,yg⟩:=hPZ jy l9.1 l9.2
   have r6:IC G T b'∧
    ((IC G T ya∧(∀ i:Fin n,¬G.Adj ya (Z' i))∧¬IC G T yn)∨
     (IC G T yn∧(∀ i:Fin n,¬G.Adj yn (Z' i))∧¬IC G T ya)):=by
    rcases n8 with hc'h|hd'h
    ·have ql:¬IC G T ya:=fun hC=>hno_c3 ⟨L3_,by omega⟩ hC iy (yg ▸ hc'h).symm
     rcases hsgp2' with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,_⟩
     ·exact absurd h2 ql
     ·exact ⟨h1,u9 ⟨h2,hno_c4 ⟨L4_,by omega⟩ h2,ql⟩⟩
     ·exact absurd h1 ql
    ·have vo:¬IC G T yn:=fun hC=>hno_c4 ⟨L4_,by omega⟩ hC iy (yg ▸ hd'h).symm
     rcases hsgp2' with ⟨h1,h2⟩|⟨h1,h2⟩|⟨_,h2⟩
     ·exact ⟨h1,Ol ⟨h2,hno_c3 ⟨L3_,by omega⟩ h2,vo⟩⟩
     ·exact absurd h2 vo
     ·exact absurd h2 vo
   have i6:IC G T b':=r6.1
   have m5:¬G.Adj c_ ya:=fun hcc'=>by
    by_cases qs:IC G T ya
    ·have m6:a'≠ya:=hd13_ ⟨S'.L1,by omega⟩ ⟨L3_,by omega⟩
     have r2:a'≠c_:=hd13_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩
     have n1:c_≠ya:=fun h=>by have:=ca Fin.val (hs3_.1 h);dsimp only at this;omega
     have hac:G.Adj a' c_:=(ha13_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩
     have i7:¬G.Adj a' ya:=by rw [ha13_];dsimp only;omega
     have hle:=hmou 2 ![a',c_,ya]
      (by simp [m6])
      ⟨⟨fun i j hij=>by fin_cases i<;>fin_cases j<;>first|rfl|exact absurd hij r2|exact absurd hij.symm r2|exact absurd hij m6|exact absurd hij.symm m6|exact absurd hij n1|exact absurd hij.symm n1,
       fun i j=>by fin_cases i<;>fin_cases j<;>simp [hac,hac.symm,hcc',hcc'.symm,i7,show ¬G.Adj ya a' from fun h=>i7 h.symm]⟩,
       by simp [i7],by simp [i5],by simp [qs],
       fun i h1 h2=>by fin_cases i;simp at h1;exact ⟨hnoT3 _,p7⟩;simp at h2⟩
     omega
    ·have p9:¬G.Adj a' b':=S'.ha12 _ _
     have n6:a'≠b':=S'.hd12 _ _
     have h3:IP G 3 ![a',c_,ya,b']:=c4 a' c_ ya b' n6 ((hd23_ ⟨S'.L2,by omega⟩ ⟨0,by omega⟩).symm) (hd13_ ⟨S'.L1,by omega⟩ ⟨L3_,by omega⟩)
      ((ha13_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩) hcc'
      ((ha23_ ⟨S'.L2,by omega⟩ ⟨L3_,by omega⟩).mpr ⟨rfl,rfl⟩).symm
      (by rw [ha13_];dsimp only;omega) p9 (by rw [G.adj_comm,ha23_];dsimp only;omega)
     have ⟨h3e,_⟩:=x3 hA hTne hTcc hmax
      ⟨h3,by simp [p9],by simp [i5],by simp [i6],
       fun i h1 h2=>by fin_cases i;simp at h1;exact ⟨hnoT3 _,p7⟩;exact ⟨hnoT3 _,qs⟩;simp at h2⟩
      (by simp [n6])
     rw [even_iff] at h3e;omega
   have p0:1≤ jz.val:=by
    by_contra h0;have:P_ab jz=a1:=(ca P_ab (fe (by dsimp only;omega))).trans hPab_0
    rw [this,ha13_] at hc_hit_jz;dsimp only at hc_hit_jz;omega
   have qg:∀ t:Fin (Lp+1),t.val≤ jz.val→P_ab t≠c_:=fun t ht he=>by
    have ht1:1≤ t.val:=by by_contra h0;exact hd13_ ⟨S'.L1-1,by omega⟩ ⟨0,by omega⟩ (hPab_0.symm.trans ((ca P_ab (fe (by dsimp only;omega))).trans he))
    exact hjm' ⟨t.val-1,by omega⟩ (by dsimp only;omega) (Or.inl (by rw [show s3_ ⟨0,by omega⟩=P_ab t from he.symm];exact (hPi.2 ⟨t.val-1,by omega⟩ t).mpr (Or.inl (by dsimp only;omega))))
   have jw:∀ t:Fin (Lp+1),t.val≤ jz.val→P_ab t≠d_:=fun t ht he=>by
    have ht1:1≤ t.val:=by by_contra h0;exact hd14_ ⟨S'.L1-1,by omega⟩ ⟨0,by omega⟩ (hPab_0.symm.trans ((ca P_ab (fe (by dsimp only;omega))).trans he))
    exact hjm' ⟨t.val-1,by omega⟩ (by dsimp only;omega) (Or.inr (by rw [show s4_ ⟨0,by omega⟩=P_ab t from he.symm];exact (hPi.2 ⟨t.val-1,by omega⟩ t).mpr (Or.inl (by dsimp only;omega))))
   let L1h:=jz.val+3
   let H1f:Fin L1h→V:=fun i=>
    if h1:i.val=0 then a'
    else if h2:i.val=L1h-1 then c_
    else P_ab ⟨i.val-1,by omega⟩
   let H1:IH G:={
    len:=L1h,hlen:=by omega,f:=H1f,
    hinj:=fun i j hij=>by
     dsimp only [H1f] at hij;split_ifs at hij with h1 h2 h3 h4
     ·exact fe (by omega)
     ·exact absurd hij (hd13_ _ _)
     ·exact absurd hij.symm (jd _)
     ·exact absurd hij.symm (hd13_ _ _)
     ·exact fe (by omega)
     ·exact absurd hij.symm (qg _ (by have:=j.isLt;dsimp only [L1h] at *;omega))
     ·exact absurd hij (jd _)
     ·exact absurd hij (qg _ (by have:=i.isLt;dsimp only [L1h] at *;omega))
     ·have:=z9 (hPi.1 hij);dsimp only at this;exact fe (by omega),
    hadj:=fun i j hij=>by
     have kb:∀ x y:Fin L1h,x.val < y.val→(G.Adj (H1f x) (H1f y)↔CA L1h x y):=by
      intro x y hlt;dsimp only [H1f,CA]
      by_cases hx0:x.val=0
      ·simp only [hx0,↓reduceDIte,show y.val≠0 by omega]
       by_cases hyL:y.val=L1h-1
       ·simp only [hyL,↓reduceDIte];exact ⟨fun _=>Or.inr (Or.inr (Or.inl ⟨trivial,by dsimp only [L1h] at *;omega⟩)),fun _=>(ha13_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩⟩
       ·simp only [hyL,↓reduceDIte];rw [vv];dsimp only;omega
      ·simp only [hx0,show x.val≠L1h-1 by omega,show y.val≠0 by omega,↓reduceDIte]
       by_cases hyL:y.val=L1h-1
       ·simp only [hyL,↓reduceDIte]
        by_cases hxj:x.val=jz.val+1
        ·exact ⟨fun _=>by dsimp only [L1h] at *;omega,fun _=>(ca P_ab (fe (by dsimp only;omega)):P_ab jz=P_ab ⟨x.val-1,by omega⟩) ▸ hc_hit_jz⟩
        ·exact ⟨fun ha=>absurd (Or.inl ha) (hjm' ⟨x.val-1,by have:=x.isLt;dsimp only [L1h] at *;omega⟩ (by dsimp only;omega)),fun h=>by dsimp only [L1h] at *;simp only [false_and,or_false] at h;rcases h with h|h<;>omega⟩
       ·simp only [hyL,↓reduceDIte];rw [hPi.2];dsimp only;omega
     rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
     ·exact kb i j h
     ·rw [G.adj_comm,kb j i h];unfold CA;omega}
   have t5:Even L1h:=d8 qt H1
   have n3:Odd jz.val:=by rw [even_iff] at t5;rw [odd_iff];omega
   let S4':Fin (L4_+1+1)→V:=fun i=>if h:i.val=L4_+1 then ya else s4_ ⟨i.val,by omega⟩
   have zw:IP G (L4_+1) S4':=b9 hs4_ ya (hd34_ _)
    ((ha34_ ⟨L3_,by omega⟩ ⟨L4_,by omega⟩).mpr (u9 ⟨rfl,rfl⟩)).symm
    (fun i hi=>by rw [G.adj_comm,ha34_];dsimp only;omega)
   have vz:∀ (t:Fin (Lp+1)),t.val≤ jz.val→∀ (k:Fin (L4_+1+1)),¬G.Adj (P_ab t) (S4' k):=by
    intro t ht k htk
    have r3:1≤ k.val:=by
     by_contra h0;exact (by
      have qb:G.Adj (P_ab t) d_:=by simpa [S4',d_,show k.val=0 by omega] using htk
      by_cases hlt:t.val < jz.val
      ·exact hjm' t hlt (u9 qb)
      ·have:P_ab jz=P_ab t:=by congr 1;exact fe (by omega)
       rw [←this] at qb;exact absurd (hiz ▸ qb).symm (t9 iz))
    let S4t:Fin (L4_+1)→V:=fun i=>S4' ⟨i.val+1,by omega⟩
    have jt:IP G L4_ S4t:=⟨fun x y h=>fe (by have:=ca Fin.val (zw.1 h);dsimp only at this;omega),fun x y=>by rw [zw.2];dsimp only;omega⟩
    have qp:∀ i:Fin (L4_+1),¬(G.Adj (S4t i) a'∨G.Adj (S4t i) c_):=fun i hor=>by
     dsimp only [S4t,S4'] at hor;split_ifs at hor with hL
     ·rcases hor with h|h;rw [G.adj_comm,ha13_] at h;dsimp only at h;omega;exact m5 h.symm
     ·rcases hor with h|h;rw [G.adj_comm,ha14_] at h;dsimp only at h;omega;rw [G.adj_comm,ha34_] at h;dsimp only at h;omega
    have kl:∀ i:Fin (L4_+1),S4t i≠d_:=fun i he=>by
     dsimp only [S4t,S4',d_] at he;split_ifs at he
     ·exact hd34_ _ _ he
     ·have:=z9 (hs4_.1 he);dsimp only at this;omega
    have m0:∀ i:Fin L1h,H1.f i≠d_:=fun i he=>by
     dsimp only [H1,H1f] at he;split_ifs at he
     ·exact hd14_ _ _ he
     ·exact hd34_ _ _ he
     ·exact jw _ (by have:=i.isLt;dsimp only [L1h] at *;omega) he
    have kj:=z2 hA _ H1 S4t {d_} rfl jt (u2 d_) (c7 G d_)
     (fun i hm=>m0 i (ms hm))
     (fun i hm=>kl i (ms hm))
     (fun a=>by
      have n5:=c6 (G:=G) (D:=((Finset.univ.image H1.f∪Finset.univ.image S4t:Finset V):Set V))
       (q:=fun i:Fin (k.val-1+1)=>S4t ⟨i.val,by omega⟩)
       (fun i=>z8 (u7 _ (mem_univ _)))
       ⟨fun x y h=>fe (by have:=ca Fin.val (jt.1 h);dsimp only at this;exact this),fun x y=>jt.2 _ _⟩
      have hadj:G.Adj (S4t ⟨k.val-1,by omega⟩) (H1.f ⟨t.val+1,by dsimp only [H1,L1h];omega⟩):=by
       dsimp only [S4t,H1,H1f];simp [show k.val-1+1=k.val by omega,show t.val+1≠L1h-1 by dsimp only [L1h];omega]
       exact htk.symm
      exact n5.trans ((SimpleGraph.Adj.reachable (G:=G.induce ((Finset.univ.image H1.f∪Finset.univ.image S4t:Finset V):Set V)) (u:=⟨S4t ⟨k.val-1,by omega⟩,z8 (u7 _ (mem_univ _))⟩) (v:=⟨H1.f ⟨t.val+1,by dsimp only [H1,L1h];omega⟩,z7 (u7 _ (mem_univ _))⟩) hadj).trans (w9 H1 (fun i=>z7 (u7 _ (mem_univ _))) ⟨t.val+1,by dsimp only [H1,L1h];omega⟩ a)))
     ⟨0,by dsimp only [H1,L1h];omega⟩ ⟨L1h-1,by dsimp only [H1,L1h];omega⟩
     (by dsimp only [H1,H1f];simp;exact (ha13_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩)
     (by dsimp only [S4t,S4',H1,H1f];simp;split_ifs;exact (hd13_ _ _).symm;exact (hd14_ _ _).symm)
     (by dsimp only [S4t,S4',H1,H1f];rw [dif_neg (by have:L1h=jz.val+3:=rfl;omega),dif_pos rfl,dif_neg (by omega)];exact (hd34_ ⟨0,by omega⟩ ⟨1,by omega⟩).symm)
     (fun w hw=>by rw [ms hw];dsimp only [H1,H1f];simp;exact (ha14_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩)
     (fun w hw=>by rw [ms hw];dsimp only [H1,H1f];simp;exact (ha34_ ⟨0,by omega⟩ ⟨0,by omega⟩).mpr (Or.inl ⟨rfl,rfl⟩))
     (fun w hw=>by rw [ms hw];dsimp only [S4t,S4',d_];rw [dif_neg (by omega)];exact ((hs4_.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl)).symm)
    rcases kj with ⟨i,hi⟩|⟨i,h1,h2,_,hiC⟩
    ·exact qp i (by dsimp only [H1,H1f] at hi;simp only [↓reduceDIte,show L1h-1≠0 by dsimp only [L1h];omega] at hi;exact hi)
    ·have h1':i.val≠0:=fun h=>h1 (fe h)
     have h2':i.val≠L1h-1:=fun h=>h2 (fe h)
     have zk:G.Adj (P_ab ⟨i.val-1,by have:=i.isLt;dsimp only [H1,L1h] at *;omega⟩) d_:=by
      have:=hiC d_ (u1 d_);dsimp only [H1,H1f] at this;simpa [h1',h2'] using this
     by_cases hlt:i.val-1 < jz.val
     ·exact hjm' ⟨i.val-1,by have:=i.isLt;dsimp only [H1,L1h] at *;omega⟩ hlt (Or.inr zk)
     ·have:P_ab jz=P_ab ⟨i.val-1,by have:=i.isLt;dsimp only [H1,L1h] at *;omega⟩:=by congr 1;exact fe (by have:=i.isLt;dsimp only [H1,L1h] at *;omega)
      rw [←this] at zk;exact t9 iz (hiz ▸ zk).symm
   obtain ⟨tz',ht'h,kq⟩:=w5 (fun w=>∃ k:Fin (L4_+1+1),G.Adj w (S4' k))
    (fun t:Fin (Lp-1-jz.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩)
    ⟨⟨jy.val-jz.val,by have:=ty.isLt;dsimp only [jy];omega⟩,by
     have g4:jz.val≤ jy.val:=by dsimp only [jy];have:=ty.isLt;omega
     rcases n8 with hc'h|hd'h
     ·exact ⟨⟨L4_+1,by omega⟩,by simpa [S4',ya,show jz.val+(jy.val-jz.val)=jy.val by omega] using hc'h⟩
     ·exact ⟨⟨L4_,by omega⟩,by simpa [S4',yn,show jz.val+(jy.val-jz.val)=jy.val by omega] using hd'h⟩⟩
   let yk:Fin (Lp+1):=⟨jz.val+tz'.val,by omega⟩
   have vn:jz.val < yk.val:=by
    by_contra hge;obtain ⟨k,hk⟩:=ht'h
    exact vz jz le_rfl k ((ca P_ab (fe (by dsimp only [yk] at *;omega)):P_ab ⟨jz.val+tz'.val,by have:=tz'.isLt;dsimp only at *;omega⟩=P_ab jz) ▸ hk)
   have kt:yk.val < Lp:=by have:=tz'.isLt;dsimp only [yk];omega
   have g5:z0≤ yk.val∧yk.val≤ z1:=by
    by_contra hno';push Not at hno'
    have e0:z1 < yk.val:=by omega
    obtain ⟨j,hje⟩:=vk yk e0
    have o9:j.val < S'.L2:=by
     by_contra hge;have heq:P_ab yk=P_ab ⟨Lp,by omega⟩:=by rw [hje,hPab_L];congr 1;exact fe (by dsimp only;omega)
     have:=z9 (hPi.1 heq);dsimp only at this;omega
    obtain ⟨k,hk⟩:=ht'h;rw [hje] at hk
    dsimp only [S4'] at hk;split_ifs at hk;rw [ha23_] at hk;omega;rw [ha24_] at hk;omega
   obtain ⟨iz',kc⟩:=hPZ yk g5.1 g5.2
   obtain ⟨iδ,hiδ_adj,hiδ_min⟩:=w5 (fun w=>G.Adj (P_ab yk) w) S4' ht'h
   have hiδ_pos:1≤ iδ.val:=by
    by_contra h0;exact t9 iz' (by simpa [S4',d_,show iδ.val=0 by omega,←kc] using hiδ_adj.symm)
   have km:∀ t:Fin (Lp+1),t.val < yk.val→∀ k:Fin (L4_+1+1),P_ab t≠S4' k∧¬G.Adj (P_ab t) (S4' k):=by
    intro t ht k
    have hna:¬G.Adj (P_ab t) (S4' k):=fun ha=>by
     by_cases hle:t.val≤ jz.val
     ·exact vz t hle k ha
     ·exact kq ⟨t.val-jz.val,by omega⟩ (by dsimp only [yk] at ht;dsimp only;omega) ⟨k,by simpa [show jz.val+(t.val-jz.val)=t.val by omega] using ha⟩
    refine ⟨fun he=>?_,hna⟩
    have t1:1≤ t.val:=by
     by_contra h0;have:a1=S4' k:=hPab_0.symm.trans ((ca P_ab (fe (by dsimp only;omega))).trans he)
     dsimp only [S4'] at this;split_ifs at this;exact hd13_ _ _ this;exact hd14_ _ _ this
    have ha:G.Adj (P_ab ⟨t.val-1,by omega⟩) (S4' k):=by rw [←he];exact (hPi.2 ⟨t.val-1,by omega⟩ t).mpr (Or.inl (by dsimp only;omega))
    by_cases hle:t.val-1≤ jz.val
    ·exact vz ⟨t.val-1,by omega⟩ hle k ha
    ·exact kq ⟨t.val-1-jz.val,by omega⟩ (by dsimp only [yk] at *;omega) ⟨k,by simpa [show jz.val+(t.val-1-jz.val)=t.val-1 by omega] using ha⟩
   have jh:∀ t:Fin (Lp+1),t.val≤ yk.val→∀ k:Fin (L4_+1+1),P_ab t≠S4' k:=by
    intro t ht k he
    have t1:1≤ t.val:=by
     by_contra h0;have:a1=S4' k:=hPab_0.symm.trans ((ca P_ab (fe (by dsimp only;omega))).trans he)
     dsimp only [S4'] at this;split_ifs at this;exact hd13_ _ _ this;exact hd14_ _ _ this
    have ha:G.Adj (P_ab ⟨t.val-1,by omega⟩) (S4' k):=by rw [←he];exact (hPi.2 ⟨t.val-1,by omega⟩ t).mpr (Or.inl (by dsimp only;omega))
    by_cases hle:t.val-1≤ jz.val
    ·exact vz ⟨t.val-1,by omega⟩ hle k ha
    ·exact kq ⟨t.val-1-jz.val,by omega⟩ (by dsimp only [yk] at *;omega) ⟨k,by simpa [show jz.val+(t.val-1-jz.val)=t.val-1 by omega] using ha⟩
   let L2h:=yk.val+iδ.val+3
   let H2f:Fin L2h→V:=fun i=>
    if h1:i.val=0 then a'
    else if h2:i.val≤ yk.val+1 then P_ab ⟨i.val-1,by omega⟩
    else S4' ⟨iδ.val-(i.val-yk.val-2),by omega⟩
   let H2:IH G:={
    len:=L2h,hlen:=by omega,f:=H2f,
    hinj:=fun i j hij=>by
     dsimp only [H2f] at hij;split_ifs at hij with h1 h2 h3 h4 h5
     ·exact fe (by omega)
     ·exact absurd hij.symm (jd _)
     ·dsimp only [S4'] at hij;split_ifs at hij;exact absurd hij (hd13_ _ _);exact absurd hij (hd14_ _ _)
     ·exact absurd hij (jd _)
     ·have:=z9 (hPi.1 hij);dsimp only at this;exact fe (by omega)
     ·exact absurd hij (jh _ (by dsimp only;omega) _)
     ·dsimp only [S4'] at hij;split_ifs at hij;exact absurd hij.symm (hd13_ _ _);exact absurd hij.symm (hd14_ _ _)
     ·exact absurd hij.symm (jh _ (by dsimp only;omega) _)
     ·have:=z9 (zw.1 hij);dsimp only at this;exact fe (by omega),
    hadj:=fun i j hij=>by
     have kb:∀ x y:Fin L2h,x.val < y.val→(G.Adj (H2f x) (H2f y)↔CA L2h x y):=by
      intro x y hlt;dsimp only [H2f,CA]
      by_cases hx0:x.val=0
      ·simp only [hx0,↓reduceDIte,show y.val≠0 by omega]
       by_cases hy1:y.val≤ yk.val+1
       ·simp only [hy1,↓reduceDIte];rw [vv];dsimp only;omega
       ·simp only [hy1,↓reduceDIte]
        dsimp only [S4'];split_ifs with hL
        ·rw [ha13_];dsimp only [L2h] at *
         refine ⟨fun h=>absurd h.2 (by omega),fun h=>False.elim ?_⟩
         rcases h with h|h|⟨_,h⟩|⟨h,_⟩
         ·omega
         ·omega
         ·have h0:iδ.val-(y.val-yk.val-2)=0:=by omega
          rw [h0] at hL;omega
         ·exact h
        ·rw [ha14_];dsimp only [L2h] at *
         refine ⟨fun h=>u9 (u9 (Ol ⟨trivial,by have:=h.2;omega⟩)),fun h=>⟨rfl,?_⟩⟩
         rcases h with h|h|⟨_,h⟩|⟨h,_⟩
         ·omega
         ·exact False.elim (by omega)
         ·omega
         ·exact False.elim h
      ·simp only [hx0,show y.val≠0 by omega,↓reduceDIte]
       by_cases hx1:x.val≤ yk.val+1
       ·simp only [hx1,↓reduceDIte]
        by_cases hy1:y.val≤ yk.val+1
        ·simp only [hy1,↓reduceDIte];rw [hPi.2];dsimp only;omega
        ·simp only [hy1,↓reduceDIte]
         by_cases yp:x.val=yk.val+1
         ·constructor
          ·intro ha;have:=hiδ_min ⟨iδ.val-(y.val-yk.val-2),by omega⟩;by_contra hno';exact this (by dsimp only [L2h] at *;omega) (by simpa [show x.val-1=yk.val by omega] using ha)
          ·intro hcy
           have yy:y.val=yk.val+2:=by have:=y.isLt;dsimp only [L2h] at *;simp only [false_and,or_false] at hcy;rcases hcy with h1|h2<;>omega
           have yt:P_ab yk=P_ab ⟨x.val-1,by omega⟩:=ca P_ab (fe (by dsimp only;omega))
           have yb:S4' iδ=S4' ⟨iδ.val-(y.val-yk.val-2),by omega⟩:=ca S4' (fe (by dsimp only;omega))
           rwa [←yt,←yb]
         ·exact ⟨fun ha=>absurd ha (km ⟨x.val-1,by omega⟩ (by dsimp only;omega) _).2,fun hcy=>by have:=y.isLt;dsimp only [L2h] at *;simp only [false_and,or_false] at hcy;rcases hcy with h1|h2<;>omega⟩
       ·simp only [hx1,show ¬(y.val≤ yk.val+1) by omega,↓reduceDIte];rw [zw.2];dsimp only [L2h] at *;have:=y.isLt;simp only [false_and,or_false];omega
     rcases lt_or_gt_of_ne (fun h=>hij (fe h)) with h|h
     ·exact kb i j h
     ·rw [G.adj_comm,kb j i h];unfold CA;omega}
   have qi:∀ i:Fin L2h,H2.f i≠c_:=fun i he=>by
    dsimp only [H2,H2f] at he;split_ifs at he
    ·exact hd13_ _ _ he
    ·exact g8 _ he
    ·dsimp only [S4'] at he;split_ifs at he;exact absurd he.symm (fun h=>by have:=ca Fin.val (hs3_.1 h);dsimp only at this;omega);exact hd34_ _ _ he.symm
   have ve:=z5 hA H2 {c_} (u2 c_) (c7 G c_)
    (fun i hm=>qi i (ms hm))
    (a:=⟨0,by dsimp only [H2,L2h];omega⟩) (b:=⟨jz.val+1,by dsimp only [H2,L2h];omega⟩)
    (by dsimp only [H2,H2f];rw [dif_pos rfl,dif_neg (by omega),dif_pos (by omega),vv];dsimp only;omega)
    (by intro h;have:=z9 h;dsimp only at this;omega)
    (fun w hw=>by rw [ms hw];dsimp only [H2,H2f];simp;exact (ha13_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩)
    (fun w hw=>by rw [ms hw];dsimp only [H2,H2f];simp [show jz.val+1≤ yk.val+1 by omega];exact hc_hit_jz)
   have vc:∀ k:Fin (L4_+1+1), 1≤ k.val→¬G.Adj c_ (S4' k):=fun k hk ha=>by
    dsimp only [S4'] at ha;split_ifs at ha;exact m5 ha;rw [ha34_] at ha;dsimp only at ha;omega
   have m8:w8 G {c_} H2 =
    1+tc G {c_} (fun t:Fin (yk.val-jz.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩):=by
    rw [x2,d6 (G:=G) (T:={c_}) (by omega:jz.val+1≤ L2h)]
    have hz1:tc G {c_} (fun i:Fin (jz.val+1+1)=>H2.f ⟨i.val,by dsimp only [H2,L2h];omega⟩)=0:=
     d4 fun j ⟨h1,h2⟩=>by
      by_cases hj0:j.val=0
      ·have:=h2 c_ (u1 c_);dsimp only [H2,H2f] at this;simp [hj0,show 1≤ yk.val+1 by omega] at this
       exact hjm' ⟨0,by omega⟩ (by dsimp only;omega) (Or.inl this)
      ·have:=h1 c_ (u1 c_);dsimp only [H2,H2f] at this;simp [hj0,show j.val≤ yk.val+1 by omega] at this
       exact hjm' ⟨j.val-1,by omega⟩ (by dsimp only;omega) (Or.inl this)
    have qa:tc G {c_} (fun i:Fin (jz.val+1+1)=>H2.f ⟨i.val % H2.len,mod_lt _ (by dsimp only [H2,L2h];omega)⟩)=0:=by
     rw [d2 (L2:=jz.val+1) (p2:=fun i=>H2.f ⟨i.val,by dsimp only [H2,L2h];omega⟩) rfl fun i=>
      ca H2.f (fe (x4 (by dsimp only [H2,L2h];omega)))]
     exact hz1
    rw [qa,zero_add,d6 (G:=G) (T:={c_}) (by dsimp only [L2h];omega:yk.val-jz.val≤ L2h-(jz.val+1))]
    have qy:tc G {c_} (fun i:Fin (L2h-(jz.val+1)-(yk.val-jz.val)+1)=>
     H2.f ⟨(jz.val+1+(yk.val-jz.val+i.val)) % L2h,mod_lt _ (by omega)⟩)=1:=by
     have a8:L2h-(jz.val+1)-(yk.val-jz.val)=iδ.val+2:=by omega
     have jf:tc G {c_} (fun i:Fin (L2h-(jz.val+1)-(yk.val-jz.val)+1)=>
      H2.f ⟨(jz.val+1+(yk.val-jz.val+i.val)) % L2h,mod_lt _ (by omega)⟩) =
      tc G {c_} (fun i:Fin (iδ.val+2+1)=>
       H2.f ⟨(yk.val+1+i.val) % L2h,mod_lt _ (by omega)⟩):=
      d2 a8 fun i=>by congr 1;exact fe (by simp [show jz.val+1+(yk.val-jz.val+i.val)=yk.val+1+i.val by omega])
     rw [jf]
     classical
     unfold tc
     have jb:(Finset.univ.filter fun j:Fin (iδ.val+2)=>
      IC G {c_} (H2.f ⟨(yk.val+1+j.val) % L2h,mod_lt _ (by omega)⟩)∧
      IC G {c_} (H2.f ⟨(yk.val+1+(j.val+1)) % L2h,mod_lt _ (by omega)⟩))={⟨iδ.val+1,by omega⟩}:=by
      ext j;simp only [mem_filter,mem_univ,true_and,Finset.mem_singleton]
      constructor
      ·rintro ⟨h1,h2⟩
       by_contra hne
       have o9:j.val < iδ.val+1:=by have:=j.isLt;have:j.val≠iδ.val+1:=fun he=>hne (fe he);omega
       by_cases zy:j.val=iδ.val
       ·have h1':=h1 c_ (u1 c_)
        have qm:H2.f ⟨(yk.val+1+j.val) % L2h,mod_lt _ (by omega)⟩=H2.f ⟨yk.val+1+j.val,by dsimp only [H2,L2h];omega⟩:=ca H2.f (fe (x4 (by dsimp only [L2h];omega)))
        rw [qm] at h1';dsimp only [H2,H2f] at h1'
        rw [dif_neg (by omega),dif_neg (by omega)] at h1'
        exact vc ⟨1,by omega⟩ (by dsimp only;omega) ((ca S4' (fe (by dsimp only;omega)):S4' ⟨iδ.val-(yk.val+1+j.val-yk.val-2),by omega⟩=S4' ⟨1,by omega⟩) ▸ h1').symm
       ·have h2':=h2 c_ (u1 c_)
        have qm:H2.f ⟨(yk.val+1+(j.val+1)) % L2h,mod_lt _ (by omega)⟩=H2.f ⟨yk.val+1+(j.val+1),by dsimp only [H2,L2h];omega⟩:=ca H2.f (fe (x4 (by dsimp only [L2h];omega)))
        rw [qm] at h2';dsimp only [H2,H2f] at h2'
        rw [dif_neg (by omega),dif_neg (by omega)] at h2'
        exact vc ⟨iδ.val-j.val,by omega⟩ (by dsimp only;omega) ((ca S4' (fe (by dsimp only;omega)):S4' ⟨iδ.val-(yk.val+1+(j.val+1)-yk.val-2),by omega⟩=S4' ⟨iδ.val-j.val,by omega⟩) ▸ h2'.symm)
      ·rintro rfl
       constructor
       ·intro w hw;rw [ms hw]
        have qm:H2.f ⟨(yk.val+1+(iδ.val+1)) % L2h,mod_lt _ (by omega)⟩=H2.f ⟨yk.val+1+(iδ.val+1),by dsimp only [H2,L2h];omega⟩:=ca H2.f (fe (x4 (by dsimp only [L2h];omega)))
        rw [qm];dsimp only [H2,H2f];rw [dif_neg (by omega),dif_neg (by omega)]
        have:iδ.val-(yk.val+1+(iδ.val+1)-yk.val-2)=0:=by omega
        have yd:S4' ⟨iδ.val-(yk.val+1+(iδ.val+1)-yk.val-2),by omega⟩=d_:=by dsimp only [S4',d_];rw [dif_neg (by omega)];exact ca s4_ (fe (by dsimp only;omega))
        rw [yd];exact ((ha34_ ⟨0,by omega⟩ ⟨0,by omega⟩).mpr (Or.inl ⟨rfl,rfl⟩)).symm
       ·intro w hw;rw [ms hw]
        have qm:H2.f ⟨(yk.val+1+(iδ.val+1+1)) % L2h,mod_lt _ (by omega)⟩=H2.f ⟨0,by dsimp only [H2,L2h];omega⟩:=ca H2.f (fe (by dsimp only;rw [show yk.val+1+(iδ.val+1+1)=L2h by omega,mod_self]))
        rw [qm];dsimp only [H2,H2f];rw [dif_pos rfl]
        exact (ha13_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩
     rw [jb];simp
    rw [qy,add_comm];congr 1
    refine d2 rfl fun i=>by
     have qm:H2.f ⟨(jz.val+1+i.val) % L2h,mod_lt _ (by omega)⟩=H2.f ⟨jz.val+1+i.val,by dsimp only [H2,L2h];omega⟩:=ca H2.f (fe (x4 (by dsimp only [L2h];omega)))
     rw [qm];dsimp only [H2,H2f];rw [dif_neg (by omega),dif_pos (by omega)]
     exact ca P_ab (fe (by dsimp only;omega))
   have jm:Odd (tc G {c_} (fun t:Fin (yk.val-jz.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩)):=by
    rw [m8] at ve;rw [even_iff] at ve;rw [odd_iff];omega
   obtain ⟨tz'',htz''_adj,g6⟩:=w6 (fun w=>G.Adj w c_)
    (fun t:Fin (yk.val-jz.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩) ⟨⟨0,by omega⟩,hc_hit_jz⟩
   let vp:Fin (Lp+1):=⟨jz.val+tz''.val,by omega⟩
   have qc:Odd (tc G {c_} (fun t:Fin (vp.val-jz.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩)):=by
    have hsp:=d6 (G:=G) (T:={c_}) (by omega:tz''.val≤ yk.val-jz.val)
     (fun t:Fin (yk.val-jz.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩)
    have hz:tc G {c_} (fun i:Fin (yk.val-jz.val-tz''.val+1)=>
     P_ab ⟨jz.val+(tz''.val+i.val),by omega⟩)=0:=
     d4 fun j ⟨_,h2⟩=>g6 ⟨tz''.val+(j.val+1),by omega⟩ (by dsimp only;omega) (h2 c_ (u1 c_))
    rw [hsp,hz,add_zero] at jm
    have s6:vp.val-jz.val=tz''.val:=by dsimp only [vp];omega
    have n4:tc G {c_} (fun t:Fin (vp.val-jz.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩) =
     tc G {c_} (fun t:Fin (tz''.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩):=
     d2 s6 fun t=>ca P_ab (fe rfl)
    exact n4 ▸ jm
   have vi:Odd (vp.val-jz.val):=by
    rcases z4 hA (fun t:Fin (vp.val-jz.val+1)=>P_ab ⟨jz.val+t.val,by omega⟩) {c_}
     (b7 hPi (a:=jz.val) (b:=vp.val) (by dsimp only [vp];omega) (by omega)) (u2 c_) (c7 G c_)
     (fun t hm=>by
      have he:=ms hm
      have o0:t.val≤ vp.val-jz.val:=by have:=t.isLt;omega
      have o4:vp.val≤ yk.val:=by have:=tz''.isLt;dsimp only [vp];omega
      exact absurd (qi ⟨jz.val+t.val+1,by dsimp only [H2,L2h];omega⟩ (by dsimp only [H2,H2f];rw [dif_neg (by omega),dif_pos (by omega)];exact (ca P_ab (fe (by dsimp only;omega))).trans he)) id)
     (fun w hw=>by rw [ms hw];exact (ca P_ab (fe (by dsimp only;omega)):P_ab jz=P_ab ⟨jz.val+0,by omega⟩) ▸ hc_hit_jz)
     (fun w hw=>by rw [ms hw];exact (ca P_ab (fe (by dsimp only [vp];omega)):P_ab ⟨jz.val+tz''.val,by omega⟩=P_ab ⟨jz.val+(vp.val-jz.val),by omega⟩) ▸ htz''_adj) with ⟨_,ec⟩|⟨oo,_⟩
    ·exact False.elim ((x7.mpr qc) ec)
    ·exact oo
   have g0:Even vp.val:=by rw [odd_iff] at n3 vi;rw [even_iff];omega
   have m7:∀ i:Fin L1h,H1.f i∉T:=fun i=>by
    dsimp only [H1,H1f];split_ifs
    ·exact kh.1 _
    ·exact hnoT3 _
    ·by_cases h1:i.val-1 < z0
     ·obtain ⟨j,_,hje⟩:=hPS1 ⟨i.val-1,by omega⟩ h1;exact hje ▸ kh.1 j
     ·by_cases h2:i.val-1≤ z1
      ·obtain ⟨k,hk⟩:=hPZ ⟨i.val-1,by omega⟩ (by dsimp only;omega) h2;exact hk.symm ▸ (hZo k).1
      ·obtain ⟨j,hje⟩:=vk ⟨i.val-1,by omega⟩ (by dsimp only;omega);exact hje ▸ kh.2.1 j
   have js:Even (w8 G T H1):=by
    by_contra hne;have s5:Odd (w8 G T H1):=x7.mp hne
    have jj:∀ i:Fin L1h,i.val≠0→i.val≠1→¬IC G T (H1.f i):=by
     intro i h0 h1 hiC
     by_cases h2:i.val=2
     ·
      exact (x7.mpr s5) (z5 hA H1 T hTne hTcc m7
       (a:=⟨0,by dsimp only [H1,L1h];omega⟩) (b:=i)
       (by dsimp only [H1,H1f];rw [dif_pos rfl,dif_neg h0,dif_neg (show i.val≠L1h-1 by dsimp only [L1h];omega),vv];dsimp only;omega)
       (fun he=>h0 (z9 he).symm)
       (by dsimp only [H1,H1f];rw [dif_pos rfl];exact i5) hiC)
     ·by_cases hL:i.val=L1h-1
      ·exact p7 (by dsimp only [H1,H1f] at hiC;rw [dif_neg (by dsimp only [L1h] at *;omega),dif_pos hL] at hiC;exact hiC)
      ·exact (x7.mpr s5) (z5 hA H1 T hTne hTcc m7
        (a:=⟨0,by dsimp only [H1,L1h];omega⟩) (b:=i)
        (by dsimp only [H1,H1f];rw [dif_pos rfl,dif_neg h0,dif_neg hL,vv];dsimp only;omega)
        (fun he=>h0 (z9 he).symm)
        (by dsimp only [H1,H1f];rw [dif_pos rfl];exact i5) hiC)
    have qj:IC G T a1:=by
     by_contra ky
     have ks:w8 G T H1=0:=by
      rw [x2]
      refine d4 fun i=>by
       rintro ⟨h1,h2⟩
       have jo:i.val=0∨i.val=1:=by
        by_contra hno';push Not at hno'
        exact jj ⟨i.val,i.isLt⟩ hno'.1 hno'.2 ((ca H1.f (fe (x4 i.isLt)):H1.f ⟨i.val % H1.len,mod_lt _ (by dsimp only [H1,L1h];omega)⟩=H1.f ⟨i.val,i.isLt⟩) ▸ h1)
       have jq:(i.val+1) % L1h=0∨(i.val+1) % L1h=1:=by
        by_contra hno';push Not at hno'
        exact jj ⟨(i.val+1) % L1h,mod_lt _ (by dsimp only [L1h];omega)⟩ hno'.1 hno'.2 h2
       rcases jo with hi0|hi1
       ·have hm1:(i.val+1) % L1h=1:=by rw [hi0,x4 (by dsimp only [L1h];omega)]
        exact ky (by dsimp only [H1,H1f] at h2;rw [dif_neg (by rw [hm1];omega),dif_neg (by rw [hm1];dsimp only [L1h];omega)] at h2;exact ((ca P_ab (fe (by dsimp only;rw [hm1]):(⟨(i.val+1) % L1h-1,by omega⟩:Fin (Lp+1))=⟨0,by omega⟩)).trans hPab_0) ▸ h2)
       ·have h1':IC G T (H1.f ⟨i.val,i.isLt⟩):=(ca H1.f (fe (x4 i.isLt)):H1.f ⟨i.val % H1.len,mod_lt _ (by dsimp only [H1,L1h];omega)⟩=H1.f ⟨i.val,i.isLt⟩) ▸ h1
        exact ky (by dsimp only [H1,H1f] at h1';rw [dif_neg (by omega),dif_neg (by dsimp only [L1h];omega)] at h1';exact ((ca P_ab (fe (by dsimp only;rw [hi1]):(⟨i.val-1,by omega⟩:Fin (Lp+1))=⟨0,by omega⟩)).trans hPab_0) ▸ h1')
     rw [ks] at s5;exact x9 s5
    let Qt:Fin (Lp-(jz.val+1)+1)→V:=fun t=>P_ab ⟨Lp-t.val,by omega⟩
    have qf:IP G (Lp-(jz.val+1)) Qt:=⟨fun x y h=>fe (by have:=ca Fin.val (hPi.1 h);dsimp only at this;omega),fun x y=>by rw [hPi.2];dsimp only;omega⟩
    have kj:=z2 hA _ H1 Qt T rfl qf hTne hTcc m7
     (fun t=>by
      dsimp only [Qt]
      by_cases h1:Lp-t.val < z0
      ·obtain ⟨j,_,hje⟩:=hPS1 ⟨Lp-t.val,by omega⟩ h1;rw [hje];exact kh.1 j
      ·by_cases h2:Lp-t.val≤ z1
       ·obtain ⟨k,hk⟩:=hPZ ⟨Lp-t.val,by omega⟩ (by dsimp only;omega) h2;rw [←hk];exact (hZo k).1
       ·obtain ⟨j,hje⟩:=vk ⟨Lp-t.val,by omega⟩ (by dsimp only;omega);rw [hje];exact kh.2.1 j)
     (fun a=>by
      have hr1:=c6 (G:=G) (D:=((Finset.univ.image H1.f∪Finset.univ.image Qt:Finset V):Set V))
       (q:=Qt) (fun t=>z8 (u7 _ (mem_univ _))) qf
      have hadj:G.Adj (Qt ⟨Lp-(jz.val+1),by omega⟩) (H1.f ⟨jz.val+1,by dsimp only [H1,L1h];omega⟩):=by
       dsimp only [Qt,H1,H1f];simp [show Lp-(Lp-(jz.val+1))=jz.val+1 by omega,show jz.val+1≠L1h-1 by dsimp only [L1h];omega]
       exact (hPi.2 ⟨jz.val+1,by omega⟩ jz).mpr (u9 rfl)
      exact hr1.trans ((SimpleGraph.Adj.reachable (G:=G.induce ((Finset.univ.image H1.f∪Finset.univ.image Qt:Finset V):Set V)) (u:=⟨Qt ⟨Lp-(jz.val+1),by omega⟩,z8 (u7 _ (mem_univ _))⟩) (v:=⟨H1.f ⟨jz.val+1,by dsimp only [H1,L1h];omega⟩,z7 (u7 _ (mem_univ _))⟩) hadj).trans (w9 H1 (fun i=>z7 (u7 _ (mem_univ _))) ⟨jz.val+1,by dsimp only [H1,L1h];omega⟩ a)))
     ⟨0,by dsimp only [H1,L1h];omega⟩ ⟨1,by dsimp only [H1,L1h];omega⟩
     (by dsimp only [H1,H1f];rw [dif_pos rfl,dif_neg (by omega),dif_neg (by dsimp only [L1h];omega),show P_ab ⟨1-1,by omega⟩=a1 from hPab_0];exact (S'.hs1.2 ⟨S'.L1,by omega⟩ ⟨S'.L1-1,by omega⟩).mpr (Or.inr (by dsimp only;omega)))
     (by dsimp only [Qt,H1,H1f];rw [dif_pos rfl,show P_ab ⟨Lp-0,by omega⟩=b' from hPab_L];exact (S'.hd12 ⟨S'.L1,by omega⟩ ⟨S'.L2,by omega⟩).symm)
     (by dsimp only [Qt,H1,H1f];rw [dif_neg (by omega),dif_neg (by dsimp only [L1h];omega),show P_ab ⟨1-1,by omega⟩=a1 from hPab_0,show P_ab ⟨Lp-0,by omega⟩=b' from hPab_L];exact fun he=>by have:=ca Fin.val (hPi.1 (hPab_L.trans (he.trans hPab_0.symm)));dsimp only at this;omega)
     (by dsimp only [H1,H1f];rw [dif_pos rfl];exact i5)
     (by dsimp only [H1,H1f];rw [dif_neg (by omega),dif_neg (by dsimp only [L1h];omega),show P_ab ⟨1-1,by omega⟩=a1 from hPab_0];exact qj)
     (by dsimp only [Qt];rw [show P_ab ⟨Lp-0,by omega⟩=b' from hPab_L];exact i6)
    rcases kj with ⟨t,ht⟩|⟨i,h1,h2,_,hiC⟩
    ·dsimp only [Qt,H1,H1f] at ht;rw [dif_pos rfl,dif_neg (by omega),dif_neg (by dsimp only [L1h];omega),show P_ab ⟨1-1,by omega⟩=a1 from hPab_0] at ht
     rcases ht with ha|ha
     ·rw [G.adj_comm,vv] at ha;dsimp only at ha;omega
     ·rw [←hPab_0,hPi.2] at ha;dsimp only at ha;omega
    ·exact jj i (fun h=>h1 (fe h)) (fun h=>h2 (fe h)) hiC
   have yf:∃ (s4l:ℕ) (S4'':Fin (s4l+1)→V),
    IP G s4l S4''∧
    G.Adj (P_ab yk) (S4'' ⟨0,by omega⟩)∧
    (∀ i:Fin (s4l+1), 0 < i.val→¬G.Adj (P_ab yk) (S4'' i))∧
    IC G T (S4'' ⟨s4l,by omega⟩)∧
    (∀ i:Fin (s4l+1),S4'' i∉T)∧
    (∀ i:Fin (s4l+1),∃ k:Fin (L4_+1+1), 1≤ k.val∧S4'' i=S4' k):=by
    by_cases va:G.Adj (P_ab yk) (S4' ⟨L4_+1,by omega⟩)
    ·have e4:¬IC G T ya:=fun hC=>hno_c3 ⟨L3_,by omega⟩ hC iz' (by simpa [S4',ya,←kc] using va.symm)
     have i8:IC G T yn:=by rcases r6.2 with ⟨h1,_,_⟩|⟨h1,_,_⟩;exact absurd h1 e4;exact h1
     have p6:∀ i:Fin n,¬G.Adj yn (Z' i):=by rcases r6.2 with ⟨h1,_,_⟩|⟨_,h2,_⟩;exact absurd h1 e4;exact h2
     refine ⟨1,![ya,yn],
      ⟨fun p q h=>by fin_cases p<;>fin_cases q<;>first|rfl|exact absurd h (hd34_ _ _)|exact absurd h.symm (hd34_ _ _),
       fun p q=>by have qn:=(ha34_ ⟨L3_,by omega⟩ ⟨L4_,by omega⟩).mpr (Or.inr ⟨rfl,rfl⟩);fin_cases p<;>fin_cases q<;>first|exact ⟨fun _=>Or.inl rfl,fun _=>qn⟩|exact ⟨fun _=>Or.inr rfl,fun _=>qn.symm⟩|simp⟩,
      by simpa [S4',ya] using va,
      fun i hi=>by fin_cases i;exact absurd hi (by decide);exact fun ha=>p6 iz' (kc ▸ ha).symm,
      by simpa using i8,
      fun i=>by fin_cases i;exact hnoT3 _;exact hnoT4 _,
      fun i=>by fin_cases i;exact ⟨⟨L4_+1,by omega⟩,by dsimp only;omega,by simp [S4']⟩;exact ⟨⟨L4_,by omega⟩,by dsimp only;omega,by simp [S4',yn]⟩⟩
    ·have r7:∃ k:Fin (L4_+1),G.Adj (P_ab yk) (s4_ k):=by
      have hne:iδ.val≠L4_+1:=fun he=>va (by rwa [show iδ=⟨L4_+1,by omega⟩ from fe he] at hiδ_adj)
      exact ⟨⟨iδ.val,by omega⟩,by simpa [S4',hne] using hiδ_adj⟩
     obtain ⟨iδ',hiδ'_adj,hiδ'_max⟩:=w6 (fun w=>G.Adj (P_ab yk) w) s4_ r7
     have hiδ'_pos:1≤ iδ'.val:=by by_contra h0;exact t9 iz' (by rw [show d_=s4_ iδ' from ca s4_ (fe (by dsimp only;omega)),kc];exact hiδ'_adj.symm)
     rcases r6.2 with ⟨hc'_C,hc'_noZ,_⟩|⟨i8,p6,_⟩
     ·
      refine ⟨L4_+1-iδ'.val,fun t=>S4' ⟨iδ'.val+t.val,by omega⟩,
       b7 zw (by omega) le_rfl,
       by simpa [S4',show iδ'.val≠L4_+1 by omega] using hiδ'_adj,
       fun t ht ha=>by
        by_cases hL:iδ'.val+t.val=L4_+1
        ·exact va (by simpa [hL] using ha)
        ·exact hiδ'_max ⟨iδ'.val+t.val,by omega⟩ (by dsimp only;omega) (by simpa [S4',hL] using ha),
       by simpa [S4',show iδ'.val+(L4_+1-iδ'.val)=L4_+1 by omega] using hc'_C,
       fun t=>by dsimp only [S4'];split_ifs;exact hnoT3 _;exact hnoT4 _,
       fun t=>⟨⟨iδ'.val+t.val,by omega⟩,by dsimp only;omega,rfl⟩⟩
     ·refine ⟨L4_-iδ'.val,fun t=>s4_ ⟨iδ'.val+t.val,by omega⟩,
       b7 hs4_ (by omega) le_rfl,
       by simpa using hiδ'_adj,
       fun t ht ha=>hiδ'_max ⟨iδ'.val+t.val,by omega⟩ (by dsimp only;omega) ha,
       by simpa [show iδ'.val+(L4_-iδ'.val)=L4_ by omega] using i8,
       fun t=>hnoT4 _,
       fun t=>⟨⟨iδ'.val+t.val,by omega⟩,by dsimp only;omega,by simp [S4',show iδ'.val+t.val≠L4_+1 by omega]⟩⟩
   obtain ⟨s4l,S4'',h4j,hS4''_0,h4o,h4C,h4T,ye⟩:=yf
   have yl:∀ i:Fin (s4l+1),¬G.Adj a' (S4'' i)∧¬G.Adj c_ (S4'' i):=fun i=>by
    obtain ⟨k,hk,he⟩:=ye i;rw [he];dsimp only [S4'];split_ifs with hL
    ·exact ⟨by rw [ha13_];dsimp only;omega,m5⟩
    ·exact ⟨by rw [ha14_];dsimp only;omega,by rw [ha34_];dsimp only;omega⟩
   have yc:∀ (t:Fin (Lp+1)),t.val≤ yk.val→∀ i:Fin (s4l+1),P_ab t≠S4'' i:=fun t ht i=>by
    obtain ⟨k,_,he⟩:=ye i;rw [he];exact jh t ht k
   have yo:∀ (t:Fin (Lp+1)),t.val < yk.val→∀ i:Fin (s4l+1),¬G.Adj (P_ab t) (S4'' i):=fun t ht i=>by
    obtain ⟨k,_,he⟩:=ye i;rw [he];exact (km t ht k).2
   have yx:∀ i:Fin (s4l+1),a'≠S4'' i∧c_≠S4'' i:=fun i=>by
    obtain ⟨k,hk,he⟩:=ye i;rw [he];dsimp only [S4'];split_ifs with hL
    ·exact ⟨hd13_ _ _,fun he'=>by have:=ca Fin.val (hs3_.1 he');dsimp only at this;omega⟩
    ·exact ⟨hd14_ _ _,hd34_ _ _⟩
   have vf:vp.val≤ yk.val:=by have:=tz''.isLt;dsimp only [vp];omega
   have vr:=c2 (b7 hPi vf (by omega)) h4j
    (fun i j=>yc _ (by dsimp only;omega) j)
    (fun i j=>by
     by_cases hi:i.val=yk.val-vp.val
     ·constructor
      ·intro ha;exact ⟨hi,by by_contra hj;exact h4o j (by omega) (by rw [show P_ab yk=P_ab ⟨vp.val+i.val,by omega⟩ from ca P_ab (fe (by dsimp only;omega))];exact ha)⟩
      ·rintro ⟨_,hj⟩;rw [show P_ab ⟨vp.val+i.val,by omega⟩=P_ab yk from ca P_ab (fe (by dsimp only;omega)),show S4'' j=S4'' ⟨0,by omega⟩ from ca S4'' (fe hj)];exact hS4''_0
     ·exact ⟨fun ha=>absurd ha (yo _ (by dsimp only;omega) j),fun h=>by omega⟩)
   have jk:=b8 vr c_
    (fun i=>by
     dsimp only;split_ifs with hle
     ·exact (g8 ⟨vp.val+i.val,by omega⟩).symm
     ·exact (yx _).2)
    (by simp;exact htz''_adj.symm)
    (fun i hi=>by
     dsimp only;split_ifs with hle
     ·have l0:vp.val=jz.val+tz''.val:=rfl
      exact fun ha=>g6 ⟨vp.val+i.val-jz.val,by have:=tz''.isLt;have:=vf;have:=vn;omega⟩ (by dsimp only;omega) (by simpa [show jz.val+(vp.val+i.val-jz.val)=vp.val+i.val by omega] using ha.symm)
     ·exact (yl _).2)
   have zz:=b8 jk a'
    (fun i=>by dsimp only;split_ifs;exact hd13_ _ _;exact (jd _).symm;exact (yx _).1)
    (by simp;exact (ha13_ ⟨S'.L1,by omega⟩ ⟨0,by omega⟩).mpr ⟨rfl,rfl⟩)
    (fun i hi=>by
     dsimp only;split_ifs with h1 h2
     ·omega
     ·rw [vv];have:=p0;dsimp only [vp] at *;omega
     ·exact (yl _).1)
   have qe:IP G yk.val (fun i:Fin (yk.val+1)=>P_ab ⟨i.val,by omega⟩):=
    ⟨fun i j hij=>fe (by have:=z9 (hPi.1 hij);dsimp only at this;exact this),fun i j=>hPi.2 _ _⟩
   have ki:=c2 qe h4j
    (fun i j=>yc _ (by dsimp only;omega) j)
    (fun i j=>by
     by_cases hi:i.val=yk.val
     ·constructor
      ·intro ha;exact ⟨hi,by by_contra hj;exact h4o j (by omega) (by simpa [hi] using ha)⟩
      ·rintro ⟨_,hj⟩;rw [show P_ab ⟨i.val,by omega⟩=P_ab yk from ca P_ab (fe (by dsimp only;omega)),show S4'' j=S4'' ⟨0,by omega⟩ from ca S4'' (fe hj)];exact hS4''_0
     ·exact ⟨fun ha=>absurd ha (yo _ (by dsimp only;omega) j),fun h=>by omega⟩)
   have yi:=b8 ki a'
    (fun i=>by dsimp only;split_ifs;exact (jd _).symm;exact (yx _).1)
    (by simp;exact (vv ⟨0,by omega⟩).mpr rfl)
    (fun i hi=>by dsimp only;split_ifs with h1;rw [vv];dsimp only;omega;exact (yl _).1)
   let Q1p:Fin (yk.val-vp.val+s4l+1+1+1+1)→V:=fun i=>
    if h:i.val=0 then a' else if h':i.val-1=0 then c_ else if h'':i.val-2≤ yk.val-vp.val then P_ab ⟨vp.val+(i.val-2),by omega⟩ else S4'' ⟨i.val-2-(yk.val-vp.val)-1,by omega⟩
   let Q2p:Fin (yk.val+s4l+1+1+1)→V:=fun i=>
    if h:i.val=0 then a' else if h'':i.val-1≤ yk.val then P_ab ⟨i.val-1,by omega⟩ else S4'' ⟨i.val-1-yk.val-1,by omega⟩
   have jc:(fun i:Fin (yk.val-vp.val+s4l+1+1+1+1)=>
    if h:i.val=0 then a' else if h':i.val-1=0 then c_ else if h'':i.val-1-1≤ yk.val-vp.val then P_ab ⟨vp.val+(i.val-1-1),by omega⟩ else S4'' ⟨i.val-1-1-(yk.val-vp.val)-1,by omega⟩)=Q1p:=by
    funext i;dsimp only [Q1p]
    by_cases h0:i.val=0;·simp [h0]
    by_cases h1:i.val-1=0;·simp [h0,h1]
    have hs:i.val-1-1=i.val-2:=by omega
    simp only [h0,h1,↓reduceDIte,hs]
   have yq:IP G (yk.val-vp.val+s4l+1+1+1) Q1p:=jc ▸ zz
   have vm:∀ i,Q1p i∉T:=fun i=>by
    dsimp only [Q1p];split_ifs;exact kh.1 _;exact hnoT3 _;by_cases h1:vp.val+(i.val-2) < z0;obtain ⟨j,_,hj⟩:=hPS1 ⟨vp.val+(i.val-2),by omega⟩ h1;exact hj ▸ kh.1 j;by_cases h2:vp.val+(i.val-2)≤ z1;obtain ⟨k,hk⟩:=hPZ ⟨vp.val+(i.val-2),by omega⟩ (by dsimp only;omega) h2;exact hk.symm ▸ (hZo k).1;obtain ⟨j,hj⟩:=vk ⟨vp.val+(i.val-2),by omega⟩ (by dsimp only;omega);exact hj ▸ kh.2.1 j;exact h4T _
   have qo:∀ i,Q2p i∉T:=fun i=>by
    dsimp only [Q2p];split_ifs;exact kh.1 _;by_cases h1:i.val-1 < z0;obtain ⟨j,_,hj⟩:=hPS1 ⟨i.val-1,by omega⟩ h1;exact hj ▸ kh.1 j;by_cases h2:i.val-1≤ z1;obtain ⟨k,hk⟩:=hPZ ⟨i.val-1,by omega⟩ (by dsimp only;omega) h2;exact hk.symm ▸ (hZo k).1;obtain ⟨j,hj⟩:=vk ⟨i.val-1,by omega⟩ (by dsimp only;omega);exact hj ▸ kh.2.1 j;exact h4T _
   have vs:tc G T Q1p =
    tc G T (fun i:Fin (yk.val-vp.val+s4l+1+1)=>
     if h:i.val≤ yk.val-vp.val then P_ab ⟨vp.val+i.val,by omega⟩ else S4'' ⟨i.val-(yk.val-vp.val)-1,by omega⟩):=by
    rw [d6 (G:=G) (T:=T) (by omega:2≤ yk.val-vp.val+s4l+1+1+1)]
    have hz:tc G T (fun i:Fin 3=>Q1p ⟨i.val,by omega⟩)=0:=d4 fun j=>by
     rintro ⟨h1,h2⟩;fin_cases j
     ·exact p7 (by dsimp only [Q1p] at h2;simpa using h2)
     ·exact p7 (by dsimp only [Q1p] at h1;simpa using h1)
    rw [hz,zero_add]
    exact d2 (by omega) fun i=>by dsimp only [Q1p];simp
   have vg:tc G T Q2p =
    w8 G T H1 +
    tc G T (fun i:Fin (yk.val-vp.val+s4l+1+1)=>
     if h:i.val≤ yk.val-vp.val then P_ab ⟨vp.val+i.val,by omega⟩ else S4'' ⟨i.val-(yk.val-vp.val)-1,by omega⟩):=by
    rw [d6 (G:=G) (T:=T) (by omega:jz.val+1≤ yk.val+s4l+1+1)]
    have e3:tc G T (fun i:Fin (jz.val+1+1)=>Q2p ⟨i.val,by omega⟩)=w8 G T H1:=by
     rw [x2,d6 (G:=G) (T:=T) (by omega:jz.val+1≤ L1h)]
     have hz:tc G T (fun i:Fin (L1h-(jz.val+1)+1)=>H1.f ⟨(jz.val+1+i.val) % L1h,mod_lt _ (by omega)⟩)=0:=
      d4 fun j=>by
       rintro ⟨h1,h2⟩
       have vt:j.val=0∨j.val=1:=by have:=j.isLt;dsimp only [L1h] at *;omega
       rcases vt with hj0|hj1
       ·exact p7 (by dsimp only [H1,H1f] at h2;rw [dif_neg (by dsimp only [L1h] at *;rw [x4 (by omega)];omega),dif_pos (by dsimp only [L1h] at *;rw [x4 (by omega)];omega)] at h2;exact h2)
       ·exact p7 (by dsimp only [H1,H1f] at h1;rw [dif_neg (by dsimp only [L1h] at *;rw [x4 (by omega)];omega),dif_pos (by dsimp only [L1h] at *;rw [x4 (by omega)];omega)] at h1;exact h1)
     rw [hz,add_zero]
     exact d2 rfl fun i=>by
      have qm:H1.f ⟨i.val % H1.len,mod_lt _ (by dsimp only [H1,L1h];omega)⟩=H1.f ⟨i.val,by dsimp only [H1,L1h];omega⟩:=ca H1.f (fe (x4 (by dsimp only [H1,L1h];omega)))
      rw [qm];dsimp only [Q2p,H1,H1f]
      by_cases h0:i.val=0
      ·simp [h0]
      ·rw [dif_neg h0,dif_neg h0,dif_pos (by have:=i.isLt;have:=vn;omega),dif_neg (by have:=i.isLt;omega)]
    rw [e3,d6 (G:=G) (T:=T) (by omega:vp.val-jz.val≤ yk.val+s4l+1+1-(jz.val+1))]
    have qq:tc G T (fun i:Fin (vp.val-jz.val+1)=>Q2p ⟨jz.val+1+i.val,by omega⟩)=0:=
     d4 fun j=>by
      rintro ⟨h1,_⟩
      have l0:vp.val=jz.val+tz''.val:=rfl
      obtain ⟨k,hk⟩:=hPZ ⟨jz.val+j.val,by omega⟩ (by dsimp only;omega) (by dsimp only;omega)
      exact (hZo k).2 (by rw [hk];dsimp only [Q2p] at h1;rw [dif_neg (by omega),dif_pos (by omega)] at h1;exact (ca P_ab (fe (by dsimp only;omega)):P_ab ⟨jz.val+1+j.val-1,by omega⟩=P_ab ⟨jz.val+j.val,by omega⟩) ▸ h1)
    rw [qq,zero_add];congr 1
    have l0:vp.val=jz.val+tz''.val:=rfl
    exact d2 (by omega) fun i=>by
     dsimp only [Q2p]
     simp only [show jz.val+1+(vp.val-jz.val+i.val)≠0 by omega,↓reduceDIte]
     by_cases hle:i.val≤ yk.val-vp.val
     ·rw [dif_pos (by omega),dif_pos hle];exact ca P_ab (fe (by dsimp only;omega))
     ·rw [dif_neg (by omega),dif_neg hle];exact ca S4'' (fe (by dsimp only;omega))
   have kz:=z4 hA Q1p T yq hTne hTcc vm
    (by dsimp only [Q1p];rw [dif_pos rfl];exact i5)
    (by dsimp only [Q1p];rw [dif_neg (by omega),dif_neg (by omega),dif_neg (by omega)];exact (ca S4'' (fe (by dsimp only;omega)):S4'' ⟨s4l,x6 s4l⟩=S4'' ⟨(yk.val-vp.val+s4l+1+1+1)-2-(yk.val-vp.val)-1,by omega⟩) ▸ h4C)
   have vx:=z4 hA Q2p T yi hTne hTcc qo
    (by dsimp only [Q2p];rw [dif_pos rfl];exact i5)
    (by dsimp only [Q2p];rw [dif_neg (by omega),dif_neg (by omega)];exact (ca S4'' (fe (by dsimp only;omega)):S4'' ⟨s4l,x6 s4l⟩=S4'' ⟨(yk.val+s4l+1+1)-1-yk.val-1,by omega⟩) ▸ h4C)
   rw [vs] at kz;rw [vg] at vx
   rw [even_iff] at js g0
   rcases kz with ⟨e1,ec1⟩|⟨o1,oc1⟩<;>rcases vx with ⟨e2,ec2⟩|⟨o2,oc2⟩
   ·rw [even_iff] at e1 e2;omega
   ·rw [even_iff] at ec1;rw [odd_iff] at oc2;omega
   ·rw [odd_iff] at oc1;rw [even_iff] at ec2;omega
   ·rw [odd_iff] at o1 o2;omega
  have hno_c3:∀ j:Fin (S'.L3+1),IC G T (S'.s3 j)→∀ i:Fin n,¬G.Adj (S'.s3 j) (Z' i):=
   fun j hC=>kg _ (fun he=>S'.hd13 ⟨0,x5 S'.L1⟩ j (S'.ha0.trans he.symm)) (fun he=>S'.hd23 ⟨0,x5 S'.L2⟩ j (S'.hb0.trans he.symm)) (u9 (u9 (Ol ⟨j,rfl⟩))) hC
  have hno_c4:∀ j:Fin (S'.L4+1),IC G T (S'.s4 j)→∀ i:Fin n,¬G.Adj (S'.s4 j) (Z' i):=
   fun j hC=>kg _ (fun he=>S'.hd14 ⟨0,x5 S'.L1⟩ j (S'.ha0.trans he.symm)) (fun he=>S'.hd24 ⟨0,x5 S'.L2⟩ j (S'.hb0.trans he.symm)) (u9 (u9 (u9 ⟨j,rfl⟩))) hC
  have hno_a':IC G T a'→∀ i:Fin n,¬G.Adj a' (Z' i):=
   fun hC=>kg a' l7 l4 (Ol ⟨⟨S'.L1,by omega⟩,rfl⟩) hC
  rcases hjz_hit with hc_hit|hd_hit
  ·exact hfinish S'.L3 S'.L4 S'.s3 S'.s4 hL3 hL4 S'.hs3 S'.hs4 S'.hd13 S'.hd14 S'.hd23 S'.hd24 S'.hd34
    S'.ha13 S'.ha14 S'.ha23 S'.ha24 S'.ha34 kh.2.2.1 kh.2.2.2 hc_hit p5 e9 o5 hno_c3 hno_c4 hno_a'
  ·exact hfinish S'.L4 S'.L3 S'.s4 S'.s3 hL4 hL3 S'.hs4 S'.hs3 S'.hd14 S'.hd13 S'.hd24 S'.hd23
    (fun i j=>(S'.hd34 j i).symm) S'.ha14 S'.ha13 S'.ha24 S'.ha23
    (fun i j=>by rw [G.adj_comm,S'.ha34];omega) kh.2.2.2 kh.2.2.1 hd_hit
    (fun t ht hor=>p5 t ht hor.symm)
    (by rcases e9 with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩;exact Or.inr (Or.inl ⟨h1,h2⟩);exact Or.inl ⟨h1,h2⟩;exact Or.inr (Or.inr ⟨h2,h1⟩))
    (by rcases o5 with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩;exact Or.inr (Or.inl ⟨h1,h2⟩);exact Or.inl ⟨h1,h2⟩;exact Or.inr (Or.inr ⟨h2,h1⟩))
    hno_c4 hno_c3 hno_a'
 by_cases hL1:1≤ S.L1
 ·exact vy Z a b S r4 s8 t8 haA yj
   (fun a' ha' hlt=>t4 a' ha' hlt)
   (fun b' hb' ⟨L,P,hLo,hL3,hP,h0,h1,hL⟩=>hb_max b'
    (by
     simp only [jg,mem_filter,mem_univ,true_and] at hb' ⊢
     exact ⟨hb'.1,by simpa using hb'.2.1,fun i hi=>by simpa [show n-1-(n-1-i.val)=i.val by omega] using hb'.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega)⟩)
    ⟨L,P,hLo,hL3,hP,h0,h1,by
     simp only [jg,mem_filter,mem_univ,true_and] at hL ⊢
     exact ⟨hL.1,by simpa using hL.2.1,fun i hi=>by simpa [show n-1-(n-1-i.val)=i.val by omega] using hL.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega)⟩⟩)
   h_abi hAcl hBcl h_pq a9 hL1
 ·have hL2:1≤ S.L2:=hprop.resolve_left hL1
  obtain ⟨_,_,_,_,hAcl',hBcl',_,h_abi',h_pq',_,_,_⟩:=qx
  exact vy (fun i=>Z ⟨n-1-i.val,by omega⟩) b a (w2 S)
   (fun p q h=>fe (by have:=ca Fin.val (r4 h);dsimp only at this;omega))
   (fun p q=>by rw [s8];dsimp only;omega)
   (fun i=>t8 _) hbB_raw
   (by
    simp only [jg,mem_filter,mem_univ,true_and] at haA ⊢
    exact ⟨haA.1,by simpa using haA.2.1,fun i hi=>by simpa [show n-1-(n-1-i.val)=i.val by omega] using haA.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega)⟩)
   (fun b' hb' hlt=>hb_max b' hb' hlt)
   (fun a' ha' ⟨L,P,hLo,hL3,hP,h0,h1,hL⟩=>t4 a'
    (by
     simp only [jg,mem_filter,mem_univ,true_and] at ha' ⊢
     exact ⟨ha'.1,by simpa using ha'.2.1,fun i hi=>by simpa [show n-1-(n-1-i.val)=i.val by omega] using ha'.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega)⟩)
    ⟨L,P,hLo,hL3,hP,h0,h1,by
     simp only [jg,mem_filter,mem_univ,true_and] at hL ⊢
     exact ⟨hL.1,by simpa using hL.2.1,fun i hi=>by simpa [show n-1-(n-1-i.val)=i.val by omega] using hL.2.2 ⟨n-1-i.val,by omega⟩ (by dsimp only;omega)⟩⟩)
   h_abi' hAcl' hBcl' h_pq' (w1 a9) hL2
theorem exists_specialEvenPair_inA :
 ∀ (sz:ℕ) {V:Type} [Fintype V] [DecidableEq V] (G:SimpleGraph V),
  Fintype.card V=sz→IsInA G →
  ∀ (T0:Finset V),T0.Nonempty→y7 G T0 →
  (∃ x y:V,IC G T0 x∧IC G T0 y∧x≠y∧¬ G.Adj x y) →
  ∃ a b:V,IC G T0 a∧IC G T0 b∧IsSpecialEvenPair G a b:=by
 intro sz
 induction sz using Nat.strong_induction_on with
 | h sz ih=>
  intro V _ _ G hsz hA T0 hT0ne hT0cc hC0_nc
  classical
  let GoodT:Finset (Finset V):=Finset.univ.filter fun T=>
   T0⊆T∧y7 G T∧∃ x y:V,IC G T x∧IC G T y∧x≠y∧¬G.Adj x y
  have m3:GoodT.Nonempty:=⟨T0,u4 ⟨mem_univ _,le_rfl,hT0cc,hC0_nc⟩⟩
  obtain ⟨T,hTG,l1⟩:=exists_max_image GoodT Finset.card m3
  obtain ⟨hT0sub,hTcc,g3⟩:=(u3 hTG).2
  have l9:T.Nonempty:=hT0ne.mono hT0sub
  have l5:∀ z:V,z∉T→¬IC G T z→
   ∀ x y:V,IC G T x→IC G T y→G.Adj z x→G.Adj z y→x≠y→G.Adj x y:=by
   intro z hzT hzC x y hxC hyC hzx hzy hxy
   by_contra hna
   have l8:insert z T∈GoodT:=u4 ⟨mem_univ _,
    hT0sub.trans (Finset.subset_insert z T),by convert k6 hTcc hzC hzT,
    x,y,
    fun t ht=>by rcases Finset.mem_insert.mp ht with rfl|ht';exact hzx.symm;exact hxC t ht',
    fun t ht=>by rcases Finset.mem_insert.mp ht with rfl|ht';exact hzy.symm;exact hyC t ht',
    hxy,hna⟩
   have:=l1 (insert z T) l8;rw [Finset.card_insert_of_notMem hzT] at this;omega
  by_cases g0:∃ (L:ℕ) (p:Fin (L+1)→V),
   p ⟨0,x5 L⟩≠p ⟨L,x6 L⟩∧f2 G T L p
  ·
   let OutL:ℕ→Prop:=fun L=>∃ p:Fin (L+1)→V,
    p ⟨0,x5 L⟩≠p ⟨L,x6 L⟩∧f2 G T L p
   let Lmin:=Nat.find g0
   obtain ⟨out,hout_ne,m0⟩:=Nat.find_spec g0
   have l6:∀ (L:ℕ) (p:Fin (L+1)→V),p ⟨0,x5 L⟩≠p ⟨L,x6 L⟩→
    f2 G T L p→Lmin≤ L:=fun L p hne ho=>Nat.find_min' g0 ⟨p,hne,ho⟩
   have ⟨hLmin_e,hLmin_4⟩:=x3 hA l9 hTcc l5 m0 hout_ne
   obtain ⟨a,b,haC,hbC,hsp⟩:=f7 hA l9 hTcc l5 hLmin_e hLmin_4 l6 out hout_ne m0
   exact ⟨a,b,c9 hT0sub haC,c9 hT0sub hbC,hsp⟩
  ·
   push Not at g0
   let CT:Finset V:=Finset.univ.filter fun x=>IC G T x
   let Gc:SimpleGraph {x:V // x∈(CT:Set V)}:=G.induce (CT:Set V)
   have g2:Fintype.card {x:V // x∈(CT:Set V)} < sz:=by
    rw [show Fintype.card {x:V // x∈(CT:Set V)}=CT.card from Fintype.card_coe CT,←hsz]
    obtain ⟨t0,ht0⟩:=l9
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun he=>by
     have:t0∈CT:=he ▸ mem_univ t0
     exact c8 (u3 this).2 ht0⟩)
   have g4:∃ a b:{x:V // x∈(CT:Set V)},IsSpecialEvenPair Gc a b:=by
    by_cases hns:∃ w x y:{x:V // x∈(CT:Set V)},Gc.Adj w x∧Gc.Adj w y∧x≠y∧¬Gc.Adj x y
    ·obtain ⟨w,x,y,hwx,hwy,hxy,hna⟩:=hns
     obtain ⟨a,b,_,_,hsp⟩:=ih _ g2 Gc rfl (y2 hA _) {w} (u2 w) (c7 Gc w)
      ⟨x,y,fun t ht=>by rw [ms ht];exact hwx.symm,
       fun t ht=>by rw [ms ht];exact hwy.symm,hxy,hna⟩
     exact ⟨a,b,hsp⟩
    ·push Not at hns
     obtain ⟨x,y,hxC,hyC,hxy,hna⟩:=g3
     let xs:{z:V // z∈(CT:Set V)}:=⟨x,u4 ⟨mem_univ _,hxC⟩⟩
     let ys:{z:V // z∈(CT:Set V)}:=⟨y,u4 ⟨mem_univ _,hyC⟩⟩
     have f9:¬Gc.Reachable xs ys:=fun hr=>by
      obtain ⟨wk⟩:=hr
      obtain ⟨L,q,_,hq,hq0,m8⟩:=c5 (G:=Gc) (D:=Set.univ) (Set.mem_univ xs) (Set.mem_univ ys)
       ⟨wk.map (⟨fun z=>⟨z,Set.mem_univ z⟩,fun h=>h⟩:Gc→g Gc.induce Set.univ)⟩
      have hL2:2≤ L:=by
       by_contra hlt
       rcases (by omega:L=0∨L=1) with h0|h1
       ·subst h0;exact hxy (ca Subtype.val (hq0.symm.trans m8))
       ·subst h1;exact hna (by change G.Adj xs.1 ys.1;have hadj:=(hq.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl);rw [hq0,m8] at hadj;exact hadj)
      have h02:=hns (q (mk 1)) (q (mk 0)) (q (mk 2))
       ((hq.2 ⟨1,by omega⟩ ⟨0,by omega⟩).mpr (u9 rfl))
       ((hq.2 ⟨1,by omega⟩ ⟨2,by omega⟩).mpr (Ol rfl))
       (fun he=>by have:=z9 (hq.1 he);dsimp only at this;omega)
      rw [hq.2 ⟨0,by omega⟩ ⟨2,by omega⟩] at h02;dsimp only at h02;omega
     refine ⟨xs,ys,⟨fun h=>hxy (ca Subtype.val h),hna,fun L q hq h0 hL=>
      False.elim (f9 (by
       obtain ⟨wk⟩:=c6 (G:=Gc) (D:=Set.univ) (fun _=>Set.mem_univ _) hq
       have hr:Gc.Reachable (q ⟨0,x5 L⟩) (q ⟨L,x6 L⟩):=⟨wk.map (⟨Subtype.val,fun h=>h⟩:Gc.induce Set.univ→g Gc)⟩
       rwa [h0,hL] at hr))⟩,
      fun ⟨S,_⟩=>f9 (by
       have h13:=c2 S.hs1 S.hs3 S.hd13 S.ha13
       have m2:=c2 h13 (b6 S.hs2)
        (fun i j=>by split_ifs;exact S.hd12 _ _;exact fun he=>S.hd23 _ _ he.symm)
        (fun i j=>by split_ifs;exact ⟨fun ha=>absurd ha (S.ha12 _ _),fun h=>by omega⟩;rw [Gc.adj_comm,S.ha23];dsimp only;have:=i.isLt;have:=j.isLt;have:=S.hL3;omega)
       obtain ⟨wk⟩:=c6 (G:=Gc) (D:=Set.univ) (fun _=>Set.mem_univ _) m2
       have hr:Gc.Reachable _ _:=⟨wk.map (⟨Subtype.val,fun h=>h⟩:Gc.induce Set.univ→g Gc)⟩
       have hr':Gc.Reachable (S.s1 ⟨0,x5 S.L1⟩) (S.s2 ⟨0,x5 S.L2⟩):=by
        have m7:(mk (0):Fin (S.L1+S.L3+1+S.L2+1+1)).val≤ S.L1+S.L3+1:=zero_le _
        have hLe:¬((⟨S.L1+S.L3+1+S.L2+1,by omega⟩:Fin (S.L1+S.L3+1+S.L2+1+1)).val≤ S.L1+S.L3+1):=by dsimp only;omega
        refine hr.elim fun w=>⟨w.copy ?_ ?_⟩
        ·dsimp only;rw [dif_pos m7,dif_pos (zero_le _)];rfl
        ·dsimp only;rw [dif_neg hLe];exact ca S.s2 (fe (by dsimp only;omega))
       rwa [S.ha0,S.hb0] at hr')⟩
   obtain ⟨as,bs,g7⟩:=g4
   have haC:IC G T as.1:=(u3 as.2).2
   have hbC:IC G T bs.1:=(u3 bs.2).2
   have f8:∀ (L:ℕ) (p:Fin (L+1)→V),IP G L p→
    p (mk 0)=as.1→p (mk L)=bs.1→
    (∀ i,p i∉T)→(∀ i,IC G T (p i)):=by
    intro L p hp h0 hL hnoT i
    by_contra l2
    obtain ⟨l,hlC,l3⟩:=w6 (IC G T) (fun t:Fin (i.val+1)=>p (mk t.val))
     ⟨⟨0,by omega⟩,by dsimp only;exact h0.symm ▸ haC⟩
    obtain ⟨r,hrC,l4⟩:=w5 (IC G T) (fun t:Fin (L-i.val+1)=>p (mk (i.val+t.val)))
     ⟨⟨L-i.val,by omega⟩,by simpa [show i.val+(L-i.val)=L by omega,hL] using hbC⟩
    have g8:l.val < i.val:=by by_contra hge;exact l2 (by simpa [show l.val=i.val by omega] using hlC)
    have g1:0 < r.val:=by by_contra h0';exact l2 (by simpa [show r.val=0 by omega] using hrC)
    have g9:2≤(i.val+r.val)-l.val:=by omega
    exact g0 ((i.val+r.val)-l.val) (fun t=>p (mk (l.val+t.val)))
     (fun he=>by have:=z9 (hp.1 he);dsimp only at this;omega)
     ⟨b7 hp (by omega) (by omega),
      by rw [hp.2];dsimp only;omega,
      by simpa using hlC,
      by simpa [show l.val+(i.val+r.val-l.val)=i.val+r.val by omega] using hrC,
      fun t ht1 ht2=>⟨hnoT _,fun hC=>by
       by_cases hle:l.val+t.val≤ i.val
       ·exact l3 ⟨l.val+t.val,by omega⟩ (by dsimp only;omega) hC
       ·exact l4 ⟨l.val+t.val-i.val,by omega⟩ (by dsimp only;omega) (by simpa [show i.val+(l.val+t.val-i.val)=l.val+t.val by omega] using hC)⟩⟩
   have g5:EvenPair G as.1 bs.1:=⟨fun h=>g7.1.1 (Subtype.ext h),g7.1.2.1,fun L p hp h0 hL=>by
    by_cases g6:∃ i:Fin (L+1),p i∈T
    ·obtain ⟨i,m9⟩:=g6
     have ha:=(haC _ m9).symm;have hb:=(hbC _ m9).symm
     rw [←h0,hp.2] at ha;rw [←hL,hp.2] at hb;dsimp only at ha hb
     have hL2:L=2:=by omega
     rw [hL2];exact ⟨1,rfl⟩
    ·push Not at g6
     have n0:=f8 L p hp h0 hL g6
     exact g7.1.2.2 L (fun i=>⟨p i,u4 ⟨mem_univ _,n0 i⟩⟩)
      ⟨fun i j h=>hp.1 (ca Subtype.val h),fun i j=>hp.2 i j⟩
      (Subtype.ext h0) (Subtype.ext hL)⟩
   refine ⟨as.1,bs.1,c9 hT0sub haC,c9 hT0sub hbC,g5,?_⟩
   rintro ⟨S,hprop⟩
   have hnoT:(∀ i,S.s1 i∉T)∧(∀ i,S.s2 i∉T)∧(∀ i,S.s3 i∉T)∧(∀ i,S.s4 i∉T):=
    ⟨fun i hm=>S.ha12 i ⟨0,x5 S.L2⟩ (by rw [S.hb0];exact (hbC _ hm).symm),
     fun i hm=>S.ha12 ⟨0,x5 S.L1⟩ i (by rw [S.ha0];exact hbC _ hm |> fun _=>(haC _ hm)),
     fun i hm=>by
      have h1:=(S.ha13 ⟨0,x5 S.L1⟩ i).mp (by rw [S.ha0];exact haC _ hm)
      have h2:=(S.ha23 ⟨0,x5 S.L2⟩ i).mp (by rw [S.hb0];exact hbC _ hm)
      have:=S.hL3;omega,
     fun i hm=>by
      have h1:=(S.ha14 ⟨0,x5 S.L1⟩ i).mp (by rw [S.ha0];exact haC _ hm)
      have h2:=(S.ha24 ⟨0,x5 S.L2⟩ i).mp (by rw [S.hb0];exact hbC _ hm)
      have:=S.hL4;omega⟩
   have h13:=c2 S.hs1 S.hs3 S.hd13 S.ha13
   have m2:=c2 h13 (b6 S.hs2)
    (fun i j=>by split_ifs;exact S.hd12 _ _;exact fun he=>S.hd23 _ _ he.symm)
    (fun i j=>by split_ifs;exact ⟨fun ha=>absurd ha (S.ha12 _ _),fun h=>by omega⟩;rw [G.adj_comm,S.ha23];dsimp only;have:=i.isLt;have:=j.isLt;have:=S.hL3;omega)
   have h14:=c2 S.hs1 S.hs4 S.hd14 S.ha14
   have m5:=c2 h14 (b6 S.hs2)
    (fun i j=>by split_ifs;exact S.hd12 _ _;exact fun he=>S.hd24 _ _ he.symm)
    (fun i j=>by split_ifs;exact ⟨fun ha=>absurd ha (S.ha12 _ _),fun h=>by omega⟩;rw [G.adj_comm,S.ha24];dsimp only;have:=i.isLt;have:=j.isLt;have:=S.hL4;omega)
   have l0:=f8 _ _ m2
    (by simp only [Nat.zero_le,↓reduceDIte,S.ha0])
    (by simp only [show ¬(S.L1+S.L3+1+S.L2+1≤ S.L1+S.L3+1) by omega,↓reduceDIte,show S.L2-(S.L1+S.L3+1+S.L2+1-(S.L1+S.L3+1)-1)=0 by omega,S.hb0])
    (fun i=>by dsimp only;split_ifs;exact hnoT.1 _;exact hnoT.2.2.1 _;exact hnoT.2.1 _)
   have h9:=f8 _ _ m5
    (by simp only [Nat.zero_le,↓reduceDIte,S.ha0])
    (by simp only [show ¬(S.L1+S.L4+1+S.L2+1≤ S.L1+S.L4+1) by omega,↓reduceDIte,show S.L2-(S.L1+S.L4+1+S.L2+1-(S.L1+S.L4+1)-1)=0 by omega,S.hb0])
    (fun i=>by dsimp only;split_ifs;exact hnoT.1 _;exact hnoT.2.2.2 _;exact hnoT.2.1 _)
   have m1:∀ i,S.s1 i∈(CT:Set V):=fun i=>u4 ⟨mem_univ _,by
    simpa [show i.val≤ S.L1+S.L3+1 by omega,show i.val≤ S.L1 by omega] using l0 ⟨i.val,by omega⟩⟩
   have m6:∀ i,S.s2 i∈(CT:Set V):=fun i=>u4 ⟨mem_univ _,by
    have:=l0 ⟨S.L1+S.L3+1+1+(S.L2-i.val),by omega⟩
    dsimp only at this;simp only [show ¬(S.L1+S.L3+1+1+(S.L2-i.val)≤ S.L1+S.L3+1) by omega,↓reduceDIte] at this
    simpa [show S.L2-(S.L1+S.L3+1+1+(S.L2-i.val)-(S.L1+S.L3+1)-1)=i.val by omega] using this⟩
   have l7:∀ i,S.s3 i∈(CT:Set V):=fun i=>u4 ⟨mem_univ _,by
    have:=l0 ⟨S.L1+1+i.val,by omega⟩
    dsimp only at this;simp only [show S.L1+1+i.val≤ S.L1+S.L3+1 by omega,show ¬(S.L1+1+i.val≤ S.L1) by omega,↓reduceDIte] at this
    simpa [show S.L1+1+i.val-S.L1-1=i.val by omega] using this⟩
   have m4:∀ i,S.s4 i∈(CT:Set V):=fun i=>u4 ⟨mem_univ _,by
    have:=h9 ⟨S.L1+1+i.val,by omega⟩
    dsimp only at this;simp only [show S.L1+1+i.val≤ S.L1+S.L4+1 by omega,show ¬(S.L1+1+i.val≤ S.L1) by omega,↓reduceDIte] at this
    simpa [show S.L1+1+i.val-S.L1-1=i.val by omega] using this⟩
   exact g7.2 ⟨{
    L1:=S.L1,L2:=S.L2,L3:=S.L3,L4:=S.L4,hL3:=S.hL3,hL4:=S.hL4,
    s1:=fun i=>⟨S.s1 i,m1 i⟩,s2:=fun i=>⟨S.s2 i,m6 i⟩,
    s3:=fun i=>⟨S.s3 i,l7 i⟩,s4:=fun i=>⟨S.s4 i,m4 i⟩,
    hs1:=⟨fun i j h=>S.hs1.1 (ca Subtype.val h),fun i j=>S.hs1.2 i j⟩,
    hs2:=⟨fun i j h=>S.hs2.1 (ca Subtype.val h),fun i j=>S.hs2.2 i j⟩,
    hs3:=⟨fun i j h=>S.hs3.1 (ca Subtype.val h),fun i j=>S.hs3.2 i j⟩,
    hs4:=⟨fun i j h=>S.hs4.1 (ca Subtype.val h),fun i j=>S.hs4.2 i j⟩,
    ha0:=Subtype.ext S.ha0,hb0:=Subtype.ext S.hb0,
    hd12:=fun i j h=>S.hd12 i j (ca Subtype.val h),
    hd13:=fun i j h=>S.hd13 i j (ca Subtype.val h),
    hd14:=fun i j h=>S.hd14 i j (ca Subtype.val h),
    hd23:=fun i j h=>S.hd23 i j (ca Subtype.val h),
    hd24:=fun i j h=>S.hd24 i j (ca Subtype.val h),
    hd34:=fun i j h=>S.hd34 i j (ca Subtype.val h),
    ha12:=S.ha12,ha13:=S.ha13,ha14:=S.ha14,ha23:=S.ha23,ha24:=S.ha24,ha34:=S.ha34},hprop⟩
theorem prismFree_inA_even_contractile :
 ∀ {V:Type} [Fintype V] (G:SimpleGraph V),IsInA G→IsEvenContractile G:=by
 have hgo:∀ (n:ℕ) {V:Type} [Fintype V] (G:SimpleGraph V),Fintype.card V=n→IsInA G→IsEvenContractile G:=by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih=>
   intro V _ G hn hA
   classical
   by_cases hcl:∀ u v:V,u≠v→G.Adj u v
   ·exact IsEvenContractile.clique G hcl
   ·push Not at hcl
    obtain ⟨u,v,huv,hna⟩:=hcl
    have g0:∃ a b:V,IsSpecialEvenPair G a b:=by
     by_cases hns:∃ w x y:V,G.Adj w x∧G.Adj w y∧x≠y∧¬G.Adj x y
     ·obtain ⟨w,x,y,hwx,hwy,hxy,g2⟩:=hns
      obtain ⟨a,b,_,_,hsp⟩:=exists_specialEvenPair_inA (Fintype.card V) G rfl hA {w}
       (u2 w) (c7 G w)
       ⟨x,y,fun t ht=>by rw [ms ht];exact hwx.symm,
        fun t ht=>by rw [ms ht];exact hwy.symm,hxy,g2⟩
      exact ⟨a,b,hsp⟩
     ·push Not at hns
      have f8:∀ (L:ℕ) (p:Fin (L+1)→V),IP G L p→
       p ⟨0,x5 L⟩=u→p ⟨L,x6 L⟩=v→False:=fun L p hp h0 hL=>by
       have f9:∀ k:ℕ,(hk:k≤ L)→(k=0∨G.Adj u (p (mk k))):=by
        intro k;induction k with
        | zero=>intro _;exact Ol rfl
        | succ k ihk=>
         intro hk
         rcases ihk (by omega) with rfl|hprev
         ·exact Or.inr (by rw [←h0];exact (hp.2 ⟨0,by omega⟩ ⟨1,by omega⟩).mpr (Or.inl rfl))
         ·by_cases heq:u=p (mk (k+1))
          ·exact absurd (h0.trans heq) (fun h=>by have:=z9 (hp.1 h);dsimp only at this;omega)
          ·exact u9 (hns (p (mk k)) u (p (mk (k+1))) hprev.symm
            ((hp.2 ⟨k,by omega⟩ ⟨k+1,by omega⟩).mpr (Ol rfl)) heq)
       rcases f9 L le_rfl with h0'|hadj
       ·exact huv (h0.symm.trans ((ca p (fe (show (0:ℕ)=L from h0'.symm))).trans hL))
       ·exact hna (hL ▸ hadj)
      refine ⟨u,v,⟨huv,hna,fun L p hp h0 hL=>False.elim (f8 L p hp h0 hL)⟩,fun ⟨S,_⟩=>?_⟩
      have h13:=c2 S.hs1 S.hs3 S.hd13 S.ha13
      have g3:=c2 h13 (b6 S.hs2)
       (fun i j=>by split_ifs;exact S.hd12 _ _;exact fun he=>S.hd23 _ _ he.symm)
       (fun i j=>by split_ifs;exact ⟨fun ha=>absurd ha (S.ha12 _ _),fun h=>by omega⟩;rw [G.adj_comm,S.ha23];dsimp only;have:=i.isLt;have:=j.isLt;have:=S.hL3;omega)
      exact f8 _ _ g3
       (by simp only [Nat.zero_le,↓reduceDIte,S.ha0])
       (by simp only [show ¬(S.L1+S.L3+1+S.L2+1≤ S.L1+S.L3+1) by omega,↓reduceDIte,show S.L2-(S.L1+S.L3+1+S.L2+1-(S.L1+S.L3+1)-1)=0 by omega,S.hb0])
    obtain ⟨a,b,hsp⟩:=g0
    have hlt:Fintype.card {x:V // x≠b} < n:=by
     have g1:Fintype.card {x:V // x≠b}=Fintype.card V-1:=by
      simpa only [Fintype.card_unique] using Fintype.card_subtype_compl (fun x:V=>x=b)
     have:0 < Fintype.card V:=Fintype.card_pos_iff.mpr ⟨b⟩
     omega
    exact IsEvenContractile.step G a b hsp.1 (ih _ hlt (contractGraph G a b) rfl (contract_specialEvenPair_inA hA hsp))
 exact fun {V} _ G hA=>hgo (Fintype.card V) G rfl hA
end OMA.Draft_MT2006
open OMA.S_arxiv_1911_12345 in
theorem OMA.solution : OMA.R_arxiv_1911_12345_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro V _ G hoh hah hpr P hcl hstep
  have hA : OMA.Draft_MT2006.IsInA G := by
    refine ⟨fun k hk ho h => hoh ⟨k, hk, ho, h⟩, fun k hk h => hah ⟨k, hk, h⟩, ?_⟩
    rintro ⟨Q⟩
    exact hpr ⟨![Q.L1, Q.L2, Q.L3],
      fun p => by fin_cases p <;> [exact Q.hL1; exact Q.hL2; exact Q.hL3],
      ⟨{ toFun := fun x => (match x with | ⟨0, i⟩ => Q.p1 i | ⟨1, i⟩ => Q.p2 i | ⟨2, i⟩ => Q.p3 i),
          inj' := by
            intro a b hab
            rcases a with ⟨pa, ia⟩; rcases b with ⟨pb, ib⟩
            fin_cases pa <;> fin_cases pb <;> dsimp only at hab
            · exact Sigma.ext rfl (heq_of_eq (Q.hp1.1 hab))
            · exact absurd hab (Q.hd12 _ _)
            · exact absurd hab (Q.hd13 _ _)
            · exact absurd hab.symm (Q.hd12 _ _)
            · exact Sigma.ext rfl (heq_of_eq (Q.hp2.1 hab))
            · exact absurd hab (Q.hd23 _ _)
            · exact absurd hab.symm (Q.hd13 _ _)
            · exact absurd hab.symm (Q.hd23 _ _)
            · exact Sigma.ext rfl (heq_of_eq (Q.hp3.1 hab)),
          map_rel_iff' := by
            intro a b
            rcases a with ⟨pa, ia⟩; rcases b with ⟨pb, ib⟩
            fin_cases pa <;> fin_cases pb <;>
              simp only [SimpleGraph.fromRel_adj, Function.Embedding.coeFn_mk,
                Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
                ne_eq, Sigma.mk.injEq, Fin.ext_iff, false_and, true_and, not_true_eq_false, or_false]
            · exact (Q.hp1.2 ⟨ia.val, ia.isLt⟩ ⟨ib.val, ib.isLt⟩).trans ⟨fun h => ⟨fun he => by have := congrArg Fin.val (eq_of_heq he); dsimp only at this h; omega, h⟩, And.right⟩
            · exact (Q.ha12 ⟨ia.val, ia.isLt⟩ ⟨ib.val, ib.isLt⟩).trans (by dsimp only; tauto)
            · exact (Q.ha13 ⟨ia.val, ia.isLt⟩ ⟨ib.val, ib.isLt⟩).trans (by dsimp only; tauto)
            · exact ((G.adj_comm _ _).trans (Q.ha12 ⟨ib.val, ib.isLt⟩ ⟨ia.val, ia.isLt⟩)).trans (by dsimp only; tauto)
            · exact (Q.hp2.2 ⟨ia.val, ia.isLt⟩ ⟨ib.val, ib.isLt⟩).trans ⟨fun h => ⟨fun he => by have := congrArg Fin.val (eq_of_heq he); dsimp only at this h; omega, h⟩, And.right⟩
            · exact (Q.ha23 ⟨ia.val, ia.isLt⟩ ⟨ib.val, ib.isLt⟩).trans (by dsimp only; tauto)
            · exact ((G.adj_comm _ _).trans (Q.ha13 ⟨ib.val, ib.isLt⟩ ⟨ia.val, ia.isLt⟩)).trans (by dsimp only; tauto)
            · exact ((G.adj_comm _ _).trans (Q.ha23 ⟨ib.val, ib.isLt⟩ ⟨ia.val, ia.isLt⟩)).trans (by dsimp only; tauto)
            · exact (Q.hp3.2 ⟨ia.val, ia.isLt⟩ ⟨ib.val, ib.isLt⟩).trans ⟨fun h => ⟨fun he => by have := congrArg Fin.val (eq_of_heq he); dsimp only at this h; omega, h⟩, And.right⟩ }⟩⟩
  have hEC : OMA.Draft_MT2006.IsEvenContractile G := OMA.Draft_MT2006.prismFree_inA_even_contractile G hA
  refine OMA.Draft_MT2006.IsEvenContractile.rec (motive := fun {W} H _ => P H) ?_ ?_ hEC
  · intro W H hc; exact hcl H hc
  · intro W H x y hev _ ih
    refine hstep H x y hev.1 hev.2.1 (fun N q hinj hadj h0 hN => hev.2.2 N q ⟨hinj, hadj⟩ h0 hN) ?_
    have heq : OMA.Draft_MT2006.contractGraph H x y =
        SimpleGraph.fromRel fun a b : {z : W // z ≠ y} =>
          (a.1 = x ∧ b.1 ≠ x ∧ (H.Adj x b.1 ∨ H.Adj y b.1)) ∨
          (a.1 ≠ x ∧ b.1 ≠ x ∧ H.Adj a.1 b.1) := by
      ext a b
      simp only [OMA.Draft_MT2006.contractGraph, SimpleGraph.fromRel_adj, ne_eq]
      by_cases ha : a.1 = x <;> by_cases hb : b.1 = x <;> by_cases hne : a = b
      · simp [hb, hne]
      · exact absurd (Subtype.ext (ha.trans hb.symm)) hne
      · exact absurd (hne ▸ ha) hb
      · simp only [ha, hb, hne, ↓reduceIte, not_false_eq_true, not_true_eq_false,
          true_and, false_and, or_false]
      · exact absurd (hne.symm ▸ hb) ha
      · simp only [ha, hb, hne, ↓reduceIte, not_false_eq_true, not_true_eq_false,
          true_and, false_and, false_or, or_false, SimpleGraph.adj_comm (G := H) (u := a.1)]
      · simp [hb, hne]
      · simp only [ha, hb, hne, ↓reduceIte, not_false_eq_true, true_and, false_and, false_or,
          SimpleGraph.adj_comm (G := H) (u := a.1)]
        tauto
    rwa [← heq]
