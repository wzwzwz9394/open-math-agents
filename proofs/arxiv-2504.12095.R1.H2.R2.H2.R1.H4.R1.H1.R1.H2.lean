import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1

-- Credit: @ArneDeutsch
/-!
# Local matching at rank nine

Choose a seed minimizing the selected rank. Failure of the matching
would give a shore adjacent to the seed cycle. The estimates below
exclude this configuration in the indicated rank range.

Part of our proof of the cubic case of Conjecture 1.1 in
https://arxiv.org/abs/2504.12095. The local matching arguments use
adaptations of @bigdegenenergy's regular bipartite matching lemmas.
-/

-- CoreWalk
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} (G : SimpleGraph V) (S : Finset V)
def nbr (x : V) := S.filter (G.Adj x)
def edges (F : V → V → ℕ) := ∑ x ∈ S, ∑ y ∈ nbr G S x, F x y
def darts := ∑ x ∈ S, (nbr G S x).card
def core := ∀ x ∈ S, (nbr G S x).card = 2 ∨ (nbr G S x).card = 3
theorem flip (F : V → V → ℕ) :
    edges G S F = edges G S (fun x y => F y x) := by
  unfold edges nbr
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [adj_comm]
theorem constant (a : ℕ) :
    edges G S (fun _ _ => a) = darts G S * a := by
  simp [edges,darts,sum_mul]
theorem add (F H : V → V → ℕ) :
    edges G S (fun x y => F x y + H x y) = edges G S F + edges G S H := by
  simp [edges,sum_add_distrib]
theorem scale (a : ℕ) (F : V → V → ℕ) :
    edges G S (fun x y => a * F x y) = a * edges G S F := by
  simp [edges,mul_sum]
theorem mono {F H : V → V → ℕ} (h : ∀ x ∈ S, ∀ y ∈ nbr G S x, F x y ≤ H x y) :
    edges G S F ≤ edges G S H :=
  sum_le_sum fun x hx => sum_le_sum (h x hx)
def branch (y : V) := if (nbr G S y).card = 3 then 1 else 0
def mult (y : V) := if (nbr G S y).card = 3 then 1 else 2
def rich := edges G S (fun x _ => branch G S x)
variable {G S}
lemma choices (h : core G S) {x y : V} (hy : y ∈ S) (hx : x ∈ nbr G S y) :
    mult G S y * ((nbr G S y).erase x).card = 2 := by
  have := card_erase_add_one hx
  unfold mult
  rcases h y hy with d|d <;> split <;> omega
theorem stationary (h : core G S) (F : V → V → ℕ) :
    edges G S (fun x y => mult G S y * ∑ z ∈ (nbr G S y).erase x, F y z) =
    2 * edges G S F := by
  rw [flip]
  unfold edges
  rw [mul_sum]
  refine sum_congr rfl fun y hy => ?_
  let N := nbr G S y
  have switch : (∑ x ∈ N, ∑ z ∈ N.erase x, F y z) =
      ∑ z ∈ N, ∑ _x ∈ N.erase z, F y z := by
    have E (u : V) : N.erase u = N.filter (· ≠ u) := by ext; simp [and_comm]
    simp only [E,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by split <;> split <;> grind
  rw [← mul_sum, switch, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_const,smul_eq_mul,← mul_assoc,choices h hy hz]
variable (G S)
def routes : ℕ → V → V → Finset (List V)
  | 0, _, y => {[y]}
  | i+1, x, y => ((nbr G S y).erase x).biUnion fun z =>
      (routes i y z).image (List.cons y)
variable {G S} {i : ℕ} {x y : V} {p : List V}
lemma starts (hp : p ∈ routes G S i x y) : ∃ t, p = y :: t := by
  cases i with
  | zero => exact ⟨[],mem_singleton.mp hp⟩
  | succ i =>
    obtain ⟨_,_,a⟩ := mem_biUnion.mp hp
    obtain ⟨t,_,e⟩ := mem_image.mp a
    exact ⟨t,e.symm⟩
lemma sum_routes (F : List V → ℕ) :
    ∑ p ∈ routes G S (i+1) x y, F p =
      ∑ z ∈ (nbr G S y).erase x, ∑ p ∈ routes G S i y z, F (y::p) := by
  rw [routes,sum_biUnion]
  · exact sum_congr rfl fun _ _ => sum_image List.cons_injective.injOn
  intro z _ w _ ne
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,e⟩ := mem_image.mp hb
  obtain ⟨_,rfl⟩ := starts hp
  obtain ⟨_,rfl⟩ := starts hq
  simp at e
  exact ne e.1.symm
end Grove
end

-- Mean
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} (G : SimpleGraph V) (S : Finset V)
def score : List V → ℕ
  | y::z::p => branch G S y + score (z::p)
  | _ => 0
def wt : List V → ℕ
  | y::z::p => mult G S y * wt (z::p)
  | _ => 1
def mass (i : ℕ) (x y : V) := ∑ p ∈ routes G S i x y, wt G S p
def gain (i : ℕ) (x y : V) := ∑ p ∈ routes G S i x y, wt G S p * score G S p
variable {G S} {x y : V} {i : ℕ}
lemma back {x y : V} (hx : x ∈ S) (hy : y ∈ nbr G S x) :
    y ∈ S ∧ x ∈ nbr G S y := by
  obtain ⟨a,b⟩ := mem_filter.mp hy
  exact ⟨a,mem_filter.mpr ⟨hx,b.symm⟩⟩
lemma cancel {p : List V} (hp : p ∈ routes G S i x y) :
    wt G S p * 2^score G S p = 2^i := by
  induction i generalizing x y p with
  | zero => rw [show p = [y] from mem_singleton.mp hp]; rfl
  | succ i ih =>
    obtain ⟨z,_,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨p,rfl⟩ := starts hq
    rw [wt,score,pow_add,pow_succ,← ih hq]
    unfold mult branch
    split <;> ring
lemma unit (h : core G S) (hx : x ∈ S) (hy : y ∈ nbr G S x) :
    mass G S i x y = 2^i := by
  induction i generalizing x y with
  | zero => simp [mass,routes,wt]
  | succ i ih =>
    obtain ⟨ys,xy⟩ := back hx hy
    unfold mass
    rw [sum_routes]
    calc
      _ = ∑ _z ∈ (nbr G S y).erase x, mult G S y * 2^i := by
        refine sum_congr rfl fun z hz => ?_
        rw [← ih ys (mem_erase.mp hz).2, mass,mul_sum]
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨_,rfl⟩ := starts hp
        rw [wt]
      _ = _ := by
        rw [sum_const,smul_eq_mul,← mul_assoc,mul_comm _ (mult _ _ _),choices h ys xy,pow_succ,mul_comm]
lemma nextGain (h : core G S) (hx : x ∈ S) (hy : y ∈ nbr G S x) :
    gain G S (i+1) x y =
      2^(i+1) * branch G S y + mult G S y * ∑ z ∈ (nbr G S y).erase x, gain G S i y z := by
  rw [← unit h hx hy, gain,mass,sum_routes,sum_routes,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [gain,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,rfl⟩ := starts hp
  rw [score,wt]
  ring
theorem mean (h : core G S) (i : ℕ) :
    edges G S (gain G S i) = 2^i * (i * rich G S) := by
  induction i with
  | zero => simp [edges,gain,routes,score]
  | succ i ih =>
    have step : edges G S (gain G S (i+1)) =
        edges G S (fun x y => 2^(i+1) * branch G S y +
          mult G S y * ∑ z ∈ (nbr G S y).erase x, gain G S i y z) :=
      sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => nextGain h hx hy
    rw [step,add,scale,stationary h,ih,flip G S (fun _ y => branch G S y)]
    unfold rich
    ring
theorem tangent (j b : ℕ) : 2^j * (1+b) ≤ 2^b + 2^j*j := by
  rcases le_or_gt j b with hb|hb
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hb
    have H : 1+d ≤ 2^d := by
      induction d with
      | zero => decide
      | succ d ih => rw [pow_succ]; omega
    rw [pow_add]
    linarith only [Nat.mul_le_mul_left (2^j) H]
  · have := Nat.mul_le_mul_left (2^j) (show 1+b ≤ j by omega)
    exact this.trans (Nat.le_add_left _ _)
end Grove
end

-- Levels
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V}
def count (G : SimpleGraph V) (S : Finset V) (i : ℕ) (x y : V) :=
  (routes G S i x y).card
lemma lower (h : core G S) (i j : ℕ) :
    2^j * (darts G S + i * rich G S) ≤
      edges G S (count G S i) + (2^j*j) * darts G S := by
  have aux : edges G S (fun x y => 2^j * (2^i + gain G S i x y)) ≤
      edges G S (fun x y => 2^i * count G S i x y + 2^j*j*2^i) := by
    refine mono G S fun x hx y hy => ?_
    have a (p : List V) (hp : p ∈ routes G S i x y) :
        2^j * (wt G S p + wt G S p * score G S p) ≤ 2^i + 2^j*j*wt G S p := by
      have u := Nat.mul_le_mul_left (wt G S p) (tangent j (score G S p))
      rw [mul_add (wt G S p) (2^score G S p),cancel hp] at u
      linarith only [u]
    have b := sum_le_sum a
    rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,smul_eq_mul] at b
    change 2^j * (mass G S i x y + gain G S i x y) ≤
      count G S i x y * 2^i + 2^j*j*mass G S i x y at b
    rwa [unit h hx hy,mul_comm (count _ _ _ _ _)] at b
  rw [scale,add,constant,mean h,add,scale,constant] at aux
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2:ℕ)^i by positivity)
  linarith only [aux]
def term (a b i : ℕ) := 2^(i*a/b) * (b + i*a%b)
def total (a b k : ℕ) := 2 * ∑ i ∈ range (k+1), term a b i
theorem level (h : core G S) {a b : ℕ} (frac : a*darts G S ≤ b*rich G S) (i : ℕ) :
    term a b i * darts G S ≤ b * edges G S (count G S i) := by
  let j := i*a/b
  have u := Nat.mul_le_mul_left b (lower h i j)
  have f := Nat.mul_le_mul_left (2^j*i) frac
  have d := congrArg (fun x => 2^j*x*darts G S) (Nat.mod_add_div (i*a) b)
  change 2^j*(i*a%b+b*j)*darts G S = 2^j*(i*a)*darts G S at d
  change 2^j*(b+i*a%b)*darts G S ≤ _
  linarith only [d,f,u]
def spread (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) :=
  ∑ i ∈ range (k+1), count G S i x y
theorem both (h : core G S) {a b k : ℕ} (frac : a*darts G S ≤ b*rich G S)
    (pos : 0 < darts G S)
    (cap : ∀ x ∈ S, ∀ y ∈ nbr G S x, spread G S k x y + spread G S k y x ≤ S.card) :
    total a b k ≤ S.card * b := by
  have top : edges G S (fun x y => spread G S k x y + spread G S k y x) ≤
      edges G S (fun _ _ => S.card) := mono G S cap
  rw [add,← flip G S (spread G S k), constant] at top
  have E : edges G S (spread G S k) = ∑ i ∈ range (k+1), edges G S (count G S i) := by
    unfold edges spread
    rw [sum_comm (s := range (k+1))]
    exact sum_congr rfl fun _ _ => sum_comm
  have bot := sum_le_sum (s:=range (k+1)) (fun i _ => level h frac i)
  rw [← sum_mul,← mul_sum,← E] at bot
  apply Nat.le_of_mul_le_mul_left _ pos
  unfold total
  linarith only [bot,Nat.mul_le_mul_left b top]
end Grove
end

-- Forest
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S B : Finset V} {x y : V}
  {p q : List V} {i j k : ℕ}
def inside (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ B ∧ y ∈ B
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩
lemma shape (hp : p ∈ routes G S i x y) (hy : y ∈ S) :
    p.length = i+1 ∧ p.toFinset ⊆ S := by
  induction i generalizing x y p with
  | zero => rw [show p = [y] from mem_singleton.mp hp]; simp [hy]
  | succ i ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨l,s⟩ := ih hq (mem_filter.mp (mem_erase.mp hz).2).1
    rw [List.length_cons,List.toFinset_cons]
    exact ⟨by omega,insert_subset hy s⟩
lemma path (ac : (inside G B).IsAcyclic) (xy : G.Adj x y)
    (hp : p ∈ routes G S i x y) (sub : p.toFinset ⊆ B) :
    ∃ (v : V) (w : (inside G B).Walk y v), w.IsPath ∧ w.support = p ∧
      x ∉ w.support ∧ p.getLast? = some v := by
  induction i generalizing x y p with
  | zero =>
    rw [show p = [y] from mem_singleton.mp hp]
    exact ⟨y,.nil,.nil,rfl,by simp [xy.ne],rfl⟩
  | succ i ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨ne,hz⟩ := mem_erase.mp hz
    have yz := (mem_filter.mp hz).2
    rw [List.toFinset_cons,insert_subset_iff] at sub
    obtain ⟨v,w,hw,supp,absent,last⟩ := ih yz hq sub.2
    have zb : z ∈ B := sub.2 (List.mem_toFinset.mpr (supp ▸ w.start_mem_support))
    have edge : (inside G B).Adj y z := ⟨yz,sub.1,zb⟩
    refine ⟨v,.cons edge w,hw.cons absent,by rw [Walk.support_cons,supp],?_,?_⟩
    · intro present
      have xb : x ∈ B := (insert_subset sub.1 sub.2) (by
        rw [Walk.support_cons,supp] at present
        simpa using present)
      have e := ac.eq_snd_of_adj_start (hw.cons (h:=edge) absent) ⟨xy.symm,sub.1,xb⟩ present
      rw [Walk.snd_cons] at e
      exact ne e.symm
    · obtain ⟨_,rfl⟩ := starts hq
      exact last
def clear (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∀ B : Finset V, B ⊆ S → B.card ≤ 2*k+1 → (inside G B).IsAcyclic
lemma union_forest (h : clear G S k) (hx : x ∈ S) (hy : y ∈ S)
    {u w : V} (hp : p ∈ routes G S i u x) (hq : q ∈ routes G S j w y)
    (hi : i ≤ k) (hj : j ≤ k) (e : p.getLast? = q.getLast?) :
    (inside G (p.toFinset ∪ q.toFinset)).IsAcyclic := by
  obtain ⟨l,s⟩ := shape hp hx
  obtain ⟨r,t⟩ := shape hq hy
  apply h _ (union_subset s t)
  have common : (p.toFinset ∩ q.toFinset).Nonempty := by
    obtain ⟨a,rfl⟩ := starts hp
    obtain ⟨v,hv⟩ : ∃ v, (x::a).getLast? = some v :=
      ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    obtain ⟨_,eq⟩ := List.getLast?_eq_some_iff.mp hv
    obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp (e.symm.trans hv)
    exact ⟨v,mem_inter.mpr ⟨by rw [eq];simp,by simp⟩⟩
  have := card_union_add_card_inter p.toFinset q.toFinset
  have := card_pos.mpr common
  have := List.toFinset_card_le p
  have := List.toFinset_card_le q
  omega
end Grove
end

-- Endpoints
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {x y : V}
  {p q : List V} {k : ℕ}
def ball (G : SimpleGraph V) (S : Finset V) (k : ℕ) (x y : V) :=
  (range (k+1)).biUnion fun i => routes G S i x y
lemma ball_card (hy : y ∈ S) :
    (ball G S k x y).card = spread G S k x y := by
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun p hp hq => ne (by
    have := (shape hp hy).1
    have := (shape hq hy).1
    omega)
lemma extract (hp : p ∈ ball G S k x y) : ∃ i ≤ k, p ∈ routes G S i x y := by
  obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),hp⟩
lemma head_mem (hp : p ∈ ball G S k x y) : y ∈ p.toFinset := by
  obtain ⟨_,_,a⟩ := extract hp
  obtain ⟨_,rfl⟩ := starts a
  simp
lemma same (h : clear G S k) (hy : y ∈ S) (xy : G.Adj x y)
    (hp : p ∈ ball G S k x y) (hq : q ∈ ball G S k x y)
    (e : p.getLast? = q.getLast?) : p = q := by
  obtain ⟨_,hi,a⟩ := extract hp
  obtain ⟨_,hj,b⟩ := extract hq
  have ac := union_forest h hy hy a b hi hj e
  obtain ⟨u,w,hw,wp,_,lw⟩ := path ac xy a subset_union_left
  obtain ⟨v,t,ht,tq,_,lt⟩ := path ac xy b subset_union_right
  obtain rfl := Option.some.inj (lw.symm.trans (e.trans lt))
  refine wp.symm.trans (Eq.trans ?_ tq)
  rw [Subtype.mk.inj ((ac.subsingleton_path y u).elim ⟨w,hw⟩ ⟨t,ht⟩)]
lemma opposite (h : clear G S k) (hx : x ∈ S) (hy : y ∈ S) (xy : G.Adj x y)
    (hp : p ∈ ball G S k x y) (hq : q ∈ ball G S k y x)
    (e : p.getLast? = q.getLast?) : False := by
  obtain ⟨_,hi,a⟩ := extract hp
  obtain ⟨_,hj,b⟩ := extract hq
  have ac := union_forest h hy hx a b hi hj e
  have edge : (inside G (p.toFinset ∪ q.toFinset)).Adj x y :=
    ⟨xy,mem_union_right _ (head_mem hq),mem_union_left _ (head_mem hp)⟩
  obtain ⟨u,w,hw,_,absent,lw⟩ := path ac xy a subset_union_left
  obtain ⟨v,t,ht,_,avoid,lt⟩ := path ac xy.symm b subset_union_right
  obtain rfl := Option.some.inj (lw.symm.trans (e.trans lt))
  have eq := Subtype.mk.inj ((ac.subsingleton_path x u).elim
    ⟨t,ht⟩ ⟨.cons edge w,hw.cons absent⟩)
  apply avoid
  rw [eq,Walk.support_cons]
  exact List.mem_cons_of_mem _ w.start_mem_support
theorem capacity (h : clear G S k) (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ nbr G S x) :
    spread G S k x y + spread G S k y x ≤ S.card := by
  obtain ⟨ys,xy⟩ := mem_filter.mp hy
  have dis : Disjoint (ball G S k x y) (ball G S k y x) :=
    disjoint_left.mpr fun _ a b => opposite h hx ys xy a b rfl
  rw [← ball_card ys,← ball_card hx,← card_union_of_disjoint dis]
  have target : (S.image (@some V)).card = S.card := card_image_of_injective _ (Option.some_injective _)
  rw [← target]
  refine card_le_card_of_injOn List.getLast? ?_ ?_
  · have aux {p : List V} {u v : V} (hv : v ∈ S) (a : p ∈ ball G S k u v) :
        p.getLast? ∈ S.image (@some V) := by
      obtain ⟨_,_,b⟩ := extract a
      obtain ⟨l,s⟩ := shape b hv
      have ne : p ≠ [] := by intro e; simp [e] at l
      rw [List.getLast?_eq_getLast_of_ne_nil ne]
      exact mem_image.mpr ⟨_,s (List.mem_toFinset.mpr (List.getLast_mem ne)),rfl⟩
    exact fun _ a => (mem_union.mp a).elim (aux ys) (aux hx)
  · intro p hp q hq e
    rcases mem_union.mp hp with a|a <;> rcases mem_union.mp hq with b|b
    · exact same h ys xy a b e
    · exact (opposite h hx ys xy a b e).elim
    · exact (opposite h hx ys xy b a e.symm).elim
    · exact same h hx xy.symm a b e
end Grove
end

-- Prune
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {x : V}
  {v w k : ℕ}
def subcubic (G : SimpleGraph V) (S : Finset V) :=
  ∀ x ∈ S, (nbr G S x).card ≤ 3
theorem erase_darts (G : SimpleGraph V) (hx : x ∈ S) :
    darts G (S.erase x) + 2*(nbr G S x).card = darts G S := by
  have E : ∀ y, (nbr G (S.erase x) y).card + (if G.Adj x y then 1 else 0) =
      (nbr G S y).card := by
    intro y
    have e : nbr G (S.erase x) y = (nbr G S y).erase x := by
      ext; simp [nbr,and_assoc]
    rw [e]
    split
    · rename_i h
      exact card_erase_add_one (mem_filter.mpr ⟨hx,h.symm⟩)
    · rename_i h
      rw [erase_eq_of_notMem (by simp [nbr,adj_comm,h]),add_zero]
  have z := sum_congr (s₁:=S.erase x) rfl (fun y _ => E y)
  rw [sum_add_distrib,← card_filter] at z
  have n : (S.erase x).filter (G.Adj x) = nbr G S x := by
    ext y
    simp only [nbr,mem_filter,mem_erase]
    exact ⟨fun a => ⟨a.1.2,a.2⟩,fun a => ⟨⟨a.2.ne',a.1⟩,a.2⟩⟩
  rw [n] at z
  unfold darts
  rw [two_mul,← add_assoc,z,sum_erase_add _ _ hx]
lemma trim (sub : subcubic G S) (den : w < v) (non : 0 < S.card)
    (avg : (3*v-w)*S.card ≤ v*darts G S) :
    ∃ T ⊆ S, core G T ∧ 0 < T.card ∧ (3*v-w)*T.card ≤ v*darts G T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : core G S
    · exact ⟨S,Subset.rfl,h,non,avg⟩
    unfold core at h
    push Not at h
    obtain ⟨x,hx,a,b⟩ := h
    have d := sub x hx
    have low : (nbr G S x).card ≤ 1 := by omega
    have cnt := card_erase_add_one hx
    have del := erase_darts G hx
    have strict : 2*v < 3*v-w := by omega
    have bound : 2*v*(nbr G S x).card < 3*v-w :=
      lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left (2*v) low) strict
    have new : (3*v-w)*(S.erase x).card < v*darts G (S.erase x) := by
      linarith only [avg,bound,congrArg (fun t => (3*v-w)*t) cnt,congrArg (fun t => v*t) del]
    have nz : 0 < (S.erase x).card := by
      by_contra! h
      have empty := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      simp [empty,darts] at new
    have small : subcubic G (S.erase x) := by
      intro y hy
      exact (card_le_card (filter_subset_filter _ (erase_subset x S))).trans
        (sub y (mem_erase.mp hy).2)
    obtain ⟨T,ts,c,p,e⟩ := ih _ (erase_ssubset hx) small nz new.le
    exact ⟨T,ts.trans (erase_subset x S),c,p,e⟩
lemma rich_eq (h : core G S) : rich G S + 6*S.card = 3*darts G S := by
  have e := sum_congr (s₁:=S) rfl (fun x hx =>
    show (∑ _y ∈ nbr G S x, branch G S x) + 6 = 3*(nbr G S x).card from by
      rcases h x hx with a|a <;> simp [branch,a])
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm S.card,← mul_sum] at e
  exact e
theorem density (sub : subcubic G S) (den : w < v) (non : 0 < S.card)
    (avg : (3*v-w)*S.card ≤ v*darts G S) (h : clear G S k) :
    total (3*(v-w)) (3*v-w) k ≤ S.card * (3*v-w) := by
  obtain ⟨T,ts,c,p,e⟩ := trim sub den non avg
  have pos : 0 < darts G T := by
    have := lt_of_lt_of_le (Nat.mul_pos (show 0 < 3*v-w by omega) p) e
    exact Nat.pos_of_mul_pos_left this
  have frac : 3*(v-w)*darts G T ≤ (3*v-w)*rich G T := by
    have u : 3*(v-w)+6*v = 3*(3*v-w) := by omega
    linarith only [e,congrArg (fun a => a*darts G T) u,
      congrArg (fun a => (3*v-w)*a) (rich_eq c)]
  have ct : clear G T k := fun B bs => h B (bs.trans ts)
  exact (both c frac pos (capacity ct)).trans (Nat.mul_le_mul_right _ (card_le_card ts))
end Grove
end

-- Region
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {v w k : ℕ}
def ringIn (G : SimpleGraph V) (S : Finset V) (m : ℕ) :=
  3 ≤ m ∧ ∃ f : Fin m ↪ V, (∀ i, f i ∈ S) ∧ ∀ i j,
    (i.val + 1 = j.val ∨ i.val + 1 = m ∧ j.val = 0) → G.Adj (f i) (f j)
theorem cycle {B : Finset V} (c : G.Coloring (Fin 2)) (bad : ¬ (inside G B).IsAcyclic) :
    ∃ m ≤ B.card, Even m ∧ ringIn G B m := by
  unfold IsAcyclic at bad
  push Not at bad
  obtain ⟨x,p,h⟩ := bad
  have lo := h.isCircuit.three_le_length
  let f : Fin p.length ↪ V := ⟨fun i => p.getVert i.val,fun i j e =>
    Fin.ext (h.getVert_injOn' (show i.val ≤ p.length-1 by omega)
      (show j.val ≤ p.length-1 by omega) e)⟩
  have mem (i : Fin p.length) : f i ∈ B := (p.adj_getVert_succ i.isLt).2.1
  have card : p.length ≤ B.card := by
    simpa using card_le_card_of_injOn (s:=univ) (t:=B) f (fun i _ => mem i) f.injective.injOn
  have b : (inside G B).Coloring (Fin 2) := Coloring.mk c (fun e => c.valid e.1)
  let d : (inside G B).Coloring Bool := (inside G B).recolorOfCardLE (by simp) b
  refine ⟨p.length,card,(d.even_length_iff_congr p).mpr Iff.rfl,lo,f,mem,?_⟩
  intro i j ij
  change G.Adj (p.getVert i.val) (p.getVert j.val)
  have e := (p.adj_getVert_succ i.isLt).1
  rcases ij with ij|⟨u,t⟩
  · rwa [ij] at e
  · rw [u,p.getVert_length] at e
    simpa [t] using e
lemma forest_of_no_ring (c : G.Coloring (Fin 2))
    (no : ∀ m ≤ 2*k, ¬ ringIn G S m) : clear G S k := by
  intro B sub card
  by_contra bad
  obtain ⟨m,le,⟨r,eq⟩,lo,f,mem,adj⟩ := cycle c bad
  exact no m (by omega) ⟨lo,f,fun i => sub (mem i),adj⟩
variable [Fintype V]
def boundary (G : SimpleGraph V) (S : Finset V) :=
  ∑ x ∈ S, ((nbr G univ x) \ S).card
lemma degree (reg : ∀ x, (G.neighborSet x).ncard = 3) (x : V) :
    (nbr G univ x).card = 3 := by
  have eq : (↑(nbr G univ x) : Set V) = G.neighborSet x := by
    ext; simp [nbr]
  rw [← Set.ncard_coe_finset,eq,reg]
lemma boundary_eq (reg : ∀ x, (G.neighborSet x).ncard = 3) (S : Finset V) :
    boundary G S + darts G S = 3*S.card := by
  unfold boundary darts
  rw [← sum_add_distrib]
  have e (x : V) : (nbr G univ x ∩ S) = nbr G S x := by
    ext; simp [nbr,and_comm]
  simp_rw [← e,card_sdiff_add_card_inter,degree reg]
  simp [mul_comm]
theorem moore (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (pos : 0 < S.card) (den : w < v) (frac : boundary G S * v ≤ S.card * w)
    (no : ∀ m ≤ 2*k, ¬ ringIn G S m) :
    total (3*(v-w)) (3*v-w) k ≤ S.card * (3*v-w) := by
  have sub : subcubic G S := by
    intro x _
    rw [← degree reg x]
    exact card_le_card (filter_subset_filter _ (subset_univ _))
  apply density sub den pos _ (forest_of_no_ring c no)
  have diff : 3*v-w+w = 3*v := by omega
  linarith only [frac,congrArg (fun t => v*t) (boundary_eq reg S),
    congrArg (fun t => t*S.card) diff]
end Grove
end

-- Peel
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S L : Finset V} {x : V}
theorem delete (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hx : x ∈ S) (low : (nbr G S x).card ≤ 1) :
    boundary G (S.erase x) + 1 ≤ boundary G S := by
  have := erase_darts G hx
  have := card_erase_add_one hx
  have := boundary_eq reg S
  have := boundary_eq reg (S.erase x)
  omega
theorem peel (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : L ⊆ S) (low : ∀ x ∈ L, (nbr G S x).card ≤ 1) :
    boundary G (S \ L) + L.card ≤ boundary G S := by
  induction L using Finset.induction_on generalizing S with
  | empty => simp
  | @insert x L hx ih =>
    obtain ⟨xs,ls⟩ := insert_subset_iff.mp sub
    have la : L ⊆ S.erase x := fun y hy =>
      mem_erase.mpr ⟨by rintro rfl; contradiction, ls hy⟩
    have lb : ∀ y ∈ L, (nbr G (S.erase x) y).card ≤ 1 := fun y hy =>
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans
        (low y (mem_insert_of_mem hy))
    have step := delete reg xs (low x (mem_insert_self _ _))
    have eq : S \ insert x L = S.erase x \ L := by
      ext; simp [and_assoc,and_left_comm,and_comm]
    rw [eq,card_insert_of_notMem hx]
    have := ih la lb
    omega
lemma forest_cut (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (pos : 0 < S.card) (short : S.card ≤ 19) (ac : clear G S 10) :
    S.card + 2 ≤ boundary G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : core G S
    · have cap := ac
      have d : 0 < darts G S := by
        obtain ⟨x,hx⟩ := card_pos.mp pos
        exact lt_of_lt_of_le (show 0 < (nbr G S x).card by have := h x hx; omega)
          (single_le_sum (f:=fun y => (nbr G S y).card) (fun _ _ => Nat.zero_le _) hx)
      have b := both h (a:=0) (b:=1) (by simp) d (capacity cap)
      have eq : total 0 1 10 = 22 := by decide
      omega
    unfold core at h
    push Not at h
    obtain ⟨x,hx,u,v⟩ := h
    have le : (nbr G S x).card ≤ 3 := by
      rw [← degree reg x]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    have step := delete reg hx (by omega)
    have count := card_erase_add_one hx
    by_cases e : (S.erase x).card = 0
    · have empty := card_eq_zero.mp e
      have zero : (nbr G S x).card = 0 := by
        apply card_eq_zero.mpr
        exact subset_empty.mp (show nbr G S x ⊆ ∅ by
          rw [← empty]
          exact fun y hy => mem_erase.mpr
            ⟨(mem_filter.mp hy).2.ne',(mem_filter.mp hy).1⟩)
      have a := erase_darts G hx
      simp [zero,empty,darts] at a
      have := boundary_eq reg S
      unfold darts at *
      omega
    have ac' : clear G (S.erase x) 10 := fun B bs => ac B (bs.trans (erase_subset _ _))
    have := ih _ (erase_ssubset hx) (by omega) (by omega) ac'
    omega
end Grove
end

-- Shores
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V}
def long (G : SimpleGraph V) (k : ℕ) :=
  ∀ (T : Finset V), ∀ m ≤ 2*k, ¬ ringIn G T m
variable {M a k t u x r z c g C : ℕ}
end Grove
end

-- Cover12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical
variable {V : Type} {G : SimpleGraph V} {A : Finset V} {x : V} {N : ℕ}
def Two (G : SimpleGraph V) (A : Finset V) (x : V) :=
  ∃ y ∈ A, ∃ z ∈ A, G.Adj x y ∧ G.Adj x z ∧ y ≠ z
lemma two : Two G A x ↔ 2 ≤ (nbr G A x).card := by
  rw [show 2 = 1+1 by rfl,Nat.succ_le_iff,Finset.one_lt_card]
  simp only [Two,nbr,mem_filter]
  constructor
  · rintro ⟨y,h,z,l,u,v,w⟩;exact ⟨y,⟨h,u⟩,z,⟨l,v⟩,w⟩
  rintro ⟨y,⟨h,u⟩,z,⟨l,v⟩,w⟩;exact ⟨y,h,z,l,u,v,w⟩
def Cubic (G : SimpleGraph V) := ∀ x, (G.neighborSet x).ncard = 3
end Splice
end

-- Dense12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Sum
variable {V T : Type} {G : SimpleGraph V} {H : SimpleGraph T} {u v : V} {p q : T}
    {N : ℕ}
def Dense (G : SimpleGraph V) (A : Finset V) := ∀ x ∈ A, Two G A x
end Splice
end

-- Project12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Sum
variable {V T : Type} {G : SimpleGraph V} {H : SimpleGraph T} {u v : V} {p q : T}
structure Mate (G : SimpleGraph V) (m : V → V) : Prop where
  adj : ∀ x, G.Adj x (m x)
  rev : ∀ x, m (m x) = x
end Splice
end

-- Model12
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Sum
variable {V T L : Type} {G : SimpleGraph V} {H : SimpleGraph T} {K : SimpleGraph L}
  {W : Finset V} {e : V ↪ T} {N : ℕ}
def locked (H : SimpleGraph T) (B : Finset T) :=
  ∀ A : Finset T, A.card ≤ 2*B.card → Dense H A → A ⊆ B
end Splice
end

-- Weights
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} (G : SimpleGraph V) (S : Finset V)
def marked (y : V) := (nbr G S y).card ≠ 3
def marks (B : Finset V) := (B.filter (marked G S)).card
def kept (p : List V) := marks G S p.dropLast.toFinset ≤ 1
def good (i : ℕ) (x y : V) := ((routes G S i x y).filter (kept G S)).card
def fan (k : ℕ) (x y : V) := (ball G S k x y).filter (kept G S)
variable {G S} {x y : V} {i k : ℕ} {p : List V}
lemma fan_size (hy : y ∈ S) :
    (fan G S k x y).card = ∑ i ∈ range (k+1), good G S i x y := by
  unfold fan ball good
  rw [filter_biUnion]
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun p hp hq => ne (by
    have := (shape (mem_filter.mp hp).1 hy).1
    have := (shape (mem_filter.mp hq).1 hy).1
    omega)
lemma score_bounds (hp : p ∈ routes G S i x y) :
    score G S p + marks G S p.dropLast.toFinset ≤ i := by
  induction i generalizing x y p with
  | zero =>
    rw [show p = [y] from mem_singleton.mp hp]
    simp [score,marks]
  | succ i ih =>
    obtain ⟨z,_,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨p,rfl⟩ := starts hq
    have b := ih hq
    rw [score,List.dropLast_cons_cons,List.toFinset_cons]
    unfold marks at *
    rw [filter_insert]
    have up := card_insert_le y ((z::p).dropLast.toFinset.filter (marked G S))
    unfold branch marked at *
    split_ifs <;> omega
lemma perPath (hp : p ∈ routes G S i x y) :
    2*wt G S p + wt G S p * score G S p ≤
      2 * (if kept G S p then 1 else 0) + wt G S p*i := by
  have b := score_bounds hp
  have e := cancel hp
  by_cases h : score G S p + 2 ≤ i
  · have := Nat.mul_le_mul_left (wt G S p) h
    exact le_trans (by linarith only [this] : 2*wt G S p + wt G S p * score G S p ≤ wt G S p*i) (Nat.le_add_left _ _)
  rw [if_pos (show kept G S p by unfold kept; omega)]
  have pos : 0 < (2:ℕ)^score G S p := by positivity
  rcases show i = score G S p ∨ i = score G S p + 1 by omega with rfl|rfl
  · have w : wt G S p = 1 := Nat.eq_of_mul_eq_mul_right pos (by simpa using e)
    rw [w]
  · rw [pow_succ,mul_comm (2^score G S p)] at e
    have w := Nat.eq_of_mul_eq_mul_right pos e
    rw [w]; omega
lemma goodLevel (h : core G S) (i : ℕ) :
    (2*2^i)*darts G S + (i*2^i)*rich G S ≤
      2*edges G S (good G S i) + (i*2^i)*darts G S := by
  have a : edges G S (fun x y => 2*2^i + gain G S i x y) ≤
      edges G S (fun x y => 2*good G S i x y + 2^i*i) := by
    refine mono G S fun x hx y hy => ?_
    have b := sum_le_sum (s:=routes G S i x y) fun _ hp => perPath hp
    rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_mul,← card_filter] at b
    change 2*mass G S i x y + gain G S i x y ≤ 2*good G S i x y + mass G S i x y*i at b
    rwa [unit h hx hy] at b
  rw [add,constant,mean h,add,scale,constant] at a
  linarith only [a]
theorem markedCount (h : core G S) {cap : ℕ}
    (slots : ∀ x ∈ S, ∀ y ∈ nbr G S x, (fan G S k x y).card + (fan G S k y x).card ≤ cap) :
    (2 * ∑ i ∈ range (k+1), 2^i)*darts G S + (∑ i ∈ range (k+1), i*2^i)*rich G S ≤
      cap*darts G S + (∑ i ∈ range (k+1), i*2^i)*darts G S := by
  let F (x y : V) := ∑ i ∈ range (k+1), good G S i x y
  have top : edges G S (fun x y => F x y + F y x) ≤ edges G S (fun _ _ => cap) := by
    refine mono G S fun x hx y hy => ?_
    have a := slots x hx y hy
    rwa [fan_size (back hx hy).1,fan_size hx] at a
  rw [add,← flip G S F,constant] at top
  have E : edges G S F = ∑ i ∈ range (k+1), edges G S (good G S i) := by
    unfold F edges
    rw [sum_comm (s:=range (k+1))]
    exact sum_congr rfl fun _ _ => sum_comm
  have bot := sum_le_sum (s:=range (k+1)) (fun i _ => goodLevel h i)
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum,
    ← sum_mul,← E] at bot
  linarith only [bot,top]
end Grove
end

-- Layers
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D T S : Finset V}
def inner (G : SimpleGraph V) (D : Finset V) := D.filter (fun x => (nbr G D x).card = 3)
lemma smallNbr (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) (x : V) :
    (nbr G D x).card ≤ 3 := by
  rw [← degree reg x]
  exact card_le_card (filter_subset_filter _ (subset_univ _))
lemma outside_count (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) :
    marks G D D ≤ boundary G D := by
  have cmp : marks G D D + darts G D ≤ 3*D.card := by
    unfold marks darts
    rw [card_filter,← sum_add_distrib]
    apply le_trans (b:=∑ _x ∈ D, (3:ℕ))
    · apply sum_le_sum
      intro x _
      have := smallNbr reg D x
      unfold marked
      split <;> omega
    · simp [mul_comm]
  have := boundary_eq reg D
  omega
lemma strip (reg : ∀ x, (G.neighborSet x).ncard = 3) (ts : T ⊆ D)
    (low : ∀ x ∈ T, (nbr G D x).card ≤ 2) :
    boundary G (D \ T) + (D \ T).card ≤ boundary G D + D.card := by
  induction T using Finset.induction_on generalizing D with
  | empty => simp
  | @insert x T hx ih =>
    obtain ⟨xs,ls⟩ := insert_subset_iff.mp ts
    have la : T ⊆ D.erase x := fun y hy =>
      mem_erase.mpr ⟨by rintro rfl; contradiction, ls hy⟩
    have lb : ∀ y ∈ T, (nbr G (D.erase x) y).card ≤ 2 := fun y hy =>
      (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans
        (low y (mem_insert_of_mem hy))
    have eq : D \ insert x T = D.erase x \ T := by
      ext; simp [and_assoc,and_left_comm,and_comm]
    rw [eq]
    refine (ih la lb).trans ?_
    have := boundary_eq reg D
    have := boundary_eq reg (D.erase x)
    have := card_erase_add_one xs
    have := low x (mem_insert_self _ _)
    have := erase_darts G xs
    omega
theorem layer (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) :
    inner G D ⊆ D ∧ D.card ≤ (inner G D).card + boundary G D ∧
    boundary G (inner G D) ≤ 2*boundary G D ∧
    boundary G (inner G D) + (inner G D).card ≤ boundary G D + D.card := by
  let T := D.filter (marked G D)
  have sub : T ⊆ D := filter_subset _ _
  have eq : inner G D = D \ T := by ext; simp [inner,T,marked]; tauto
  have low : ∀ x ∈ T, (nbr G D x).card ≤ 2 := by
    intro x h
    have := (mem_filter.mp h).2
    have l := smallNbr reg D x
    unfold marked at *
    omega
  have le : T.card ≤ boundary G D := outside_count reg D
  have := card_sdiff_add_card_eq_card sub
  have := strip reg sub low
  rw [eq]
  exact ⟨sdiff_subset,by omega,by omega,by omega⟩
def depths (G : SimpleGraph V) (D : Finset V) : ℕ → Finset V
  | 0 => D
  | n+1 => inner G (depths G D n)
theorem depth_bounds (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) (n : ℕ) :
    depths G D n ⊆ D ∧ D.card ≤ (depths G D n).card + (2^n-1)*boundary G D ∧
    boundary G (depths G D n) ≤ 2^n*boundary G D ∧
    boundary G (depths G D n) + (depths G D n).card ≤ boundary G D + D.card := by
  induction n with
  | zero => simp [depths]
  | succ n ih =>
    obtain ⟨a,b,c,d⟩ := layer reg (depths G D n)
    obtain ⟨s,t,u,w⟩ := ih
    have e : 2^(n+1)-1 = 2^n-1+2^n := by
      have : 0 < (2:ℕ)^n := by positivity
      rw [pow_succ]; omega
    rw [depths,e,add_mul,pow_succ, mul_comm _ 2, mul_assoc 2 (2^n)]
    exact ⟨a.trans s,by omega,by omega,by omega⟩
theorem mark_sub (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : T ⊆ S) (B : Finset V) :
    marks G S B ≤ marks G T B := by
  apply card_le_card
  intro x h
  obtain ⟨mem,ne⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨mem,?_⟩
  have := smallNbr reg S x
  have l : (nbr G T x).card ≤ (nbr G S x).card := card_le_card (filter_subset_filter _ sub)
  unfold marked at *
  omega
end Grove
end

-- Prices
namespace Grove
def checkRange (l h d k b : ℕ) :=
  ∀ U C : ℕ, l ≤ U + (2^d-1)*b → U ≤ h → C ≤ 2^d*b → U+C ≤ h+b →
    ∃ v w : ℕ, 0 < U ∧ w < v ∧ v ≤ U ∧ C ≤ w ∧ U*(3*v-w) < total (3*(v-w)) (3*v-w) k
open SimpleGraph Finset
theorem interval {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V}
    (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {l h d k b : ℕ} (test : checkRange l h d k b)
    (lo : l ≤ D.card) (hi : D.card ≤ h) (cut : boundary G D ≤ b) :
    ∃ i ≤ 2*k, ringIn G (depths G D d) i := by
  obtain ⟨sub,low,c,s⟩ := depth_bounds reg D d
  obtain ⟨v,w,pos,den,vv,cc,strict⟩ := test _ _
    (lo.trans (low.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ cut) _)))
    ((card_le_card sub).trans hi) (c.trans (Nat.mul_le_mul_left _ cut)) (by omega)
  by_contra! no
  apply (not_le_of_gt strict)
  apply moore col reg pos den _ no
  rw [mul_comm _ v]
  exact Nat.mul_le_mul vv cc
end Grove

-- Distant
namespace Grove
open SimpleGraph Finset
variable {p m R : ℕ}
private theorem exactTerm_Distant {a d i j r : ℕ}
    (eq : i*a = j*d+r) (lt : r < d) :
    term a d i = 2^j*(d+r) := by
  have div : i*a/d = j := Nat.div_eq_of_lt_le (by omega) (by rw [add_mul,one_mul]; omega)
  have rem := Nat.mod_add_div' (i*a) d
  rw [div] at rem
  unfold term
  rw [div,show i*a%d = r by omega]
theorem lastTwo (hp : 5 ≤ p) :
    2^(p+1)*(3*p+4) < total (3*p) (3*p+4) (p+1) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le hp
  have a : term (3*(5+q)) (3*(5+q)+4) (5+q) =
      2^(q+3)*(3*(5+q)+4+(2*(5+q)+8)) :=
    exactTerm_Distant (by ring) (by omega)
  have b : term (3*(5+q)) (3*(5+q)+4) (5+q+1) =
      2^(q+4)*(3*(5+q)+4+(2*(5+q)+4)) :=
    exactTerm_Distant (by ring) (by omega)
  unfold total
  rw [sum_range_succ,sum_range_succ,a,b,show 5+q+1=q+6 by omega,
    pow_add (2:ℕ) q 6,pow_add (2:ℕ) q 4,pow_add (2:ℕ) q 3]
  have z : 0 < (2:ℕ)^q := by positivity
  have y : 0 ≤ (2:ℕ)^q*q := Nat.zero_le _
  have g := Nat.zero_le (∑ x ∈ range (5+q), term (3*(5+q)) (3*(5+q)+4) x)
  linarith
theorem distant {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hp : 5 ≤ p) (hi : m < 2^(p+1)) (room : (p+4)*R < 2*m)
    (lo : m ≤ S.card+R) (size : S.card ≤ m) (cut : boundary G S ≤ R) :
    ∃ i ≤ 2*(p+1), ringIn G S i := by
  have b := Nat.mul_le_mul_right R (show 4 ≤ p+4 by omega)
  have pos : 0 < S.card := by omega
  have frac : boundary G S*(p+2) ≤ S.card*2 := by
    have := Nat.mul_le_mul_right (p+2) cut
    linarith only [this,lo,room]
  by_contra! no
  have f := moore col reg pos (by omega : 2 < p+2) frac no
  rw [show p+2-2=p by omega,show 3*(p+2)-2=3*p+4 by omega] at f
  exact (not_le_of_gt (lastTwo hp)) (f.trans (Nat.mul_le_mul_right _ (size.trans hi.le)))
end Grove

-- Far
namespace Grove
open SimpleGraph Finset
variable {p m b H : ℕ}
theorem eventual (j : ℕ) (large : 19 ≤ j) :
    32*(5*j+8)^2 < 2^(j+5) := by
  induction j, large using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [show j+1+5=j+5+1 by omega,pow_succ (2:ℕ) (j+5)]
    have up : 32*(5*(j+1)+8)^2 < 2*(32*(5*j+8)^2) := by
      have z := Nat.zero_le (j*j)
      linarith only [z,hj]
    linarith only [up,ih]
theorem farRoom (hp : 99 ≤ p) (lo : 2^p ≤ m) (cut : b ≤ 32*p)
    (depth : H ≤ 4*(p+1)/5-5) : (p+4)*(2^H*b) < 2*m := by
  let j := p/5
  have dj : H+(j+5) ≤ p+1 := by unfold j; omega
  have pj : p+4 ≤ 5*j+8 := by unfold j; omega
  have bj : b ≤ 32*(5*j+8) := by omega
  calc
    _ = 2^H*((p+4)*b) := by ring
    _ ≤ 2^H*((5*j+8)*(32*(5*j+8))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul pj bj)
    _ = 2^H*(32*(5*j+8)^2) := by ring
    _ < 2^H * 2^(j+5) := Nat.mul_lt_mul_of_pos_left
      (eventual j (by unfold j; omega)) (by positivity)
    _ = 2^(H+(j+5)) := (pow_add _ _ _).symm
    _ ≤ 2^(p+1) := Nat.pow_le_pow_right (by decide) dj
    _ ≤ 2*m := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ lo
theorem far {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
    (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hp : 99 ≤ p) (lower : 2^p ≤ m) (upper : m < 2^(p+1))
    (base : b ≤ 32*p) (depth : H ≤ 4*(p+1)/5-5)
    (lo : m ≤ S.card+(2^H-1)*b) (size : S.card ≤ m) (cut : boundary G S ≤ 2^H*b) :
    ∃ i ≤ 2*(p+1), ringIn G S i :=
  distant col reg (by omega) upper (farRoom hp lower base depth)
    (lo.trans (Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.sub_le _ _)) _)) size cut
end Grove

-- Deep
namespace Grove
open SimpleGraph Finset
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V} {p H : ℕ}
theorem deepOfRoom (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hp : 5 ≤ p) (upper : D.card < 2^(p+1))
    (room : (p+4)*(2^H*boundary G D) < 2*D.card) :
    ∃ i ≤ 2*(p+1), ringIn G (depths G D H) i := by
  obtain ⟨sub,lo,cut,_⟩ := depth_bounds reg D H
  exact distant col reg hp upper room
    (lo.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    (card_le_card sub) cut
theorem deepCycle (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hp : 99 ≤ p) (lower : 2^p ≤ D.card) (upper : D.card < 2^(p+1))
    (cut : boundary G D ≤ 32*p) :
    ∃ i ≤ 2*(p+1), ringIn G (depths G D (4*(p+1)/5-5)) i := by
  obtain ⟨sub,lo,cap,_⟩ := depth_bounds reg D (4*(p+1)/5-5)
  exact far col reg hp lower upper cut le_rfl lo (card_le_card sub) cap
end Grove

-- Tags
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {x y a b : V}
  {p q : List V} {i j k : ℕ}
def labels (G : SimpleGraph V) (S : Finset V) (a : V) :=
  if marked G S a then nbr G S a else {a}
def slots (G : SimpleGraph V) (S : Finset V) :=
  S.biUnion fun a => (labels G S a).image (Prod.mk a)
lemma slotCount (h : core G S) :
    (slots G S).card ≤ S.card + marks G S S := by
  refine card_biUnion_le.trans ?_
  unfold marks
  rw [card_filter]
  have one : (∑ _x ∈ S, (1:ℕ)) = S.card := by simp
  rw [← one,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  refine card_image_le.trans ?_
  unfold labels marked
  rcases h x hx with e|e <;> simp [e]
def accepts (G : SimpleGraph V) (S : Finset V) (p : List V) (t : V × V) :=
  t ∈ slots G S ∧ p.getLast? = some t.1 ∧
  (marked G S t.1 → 1 < p.length → p.dropLast.getLast? = some t.2)
lemma shorten (hp : p ∈ routes G S (i+1) x y) :
    p.dropLast ∈ routes G S i x y ∧
    ∃ a b, p.getLast? = some a ∧ p.dropLast.getLast? = some b ∧ G.Adj a b := by
  induction i generalizing x y p with
  | zero =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    rw [show q = [z] from mem_singleton.mp hq]
    exact ⟨by simp [routes],z,y,rfl,rfl,(mem_filter.mp (mem_erase.mp hz).2).2.symm⟩
  | succ i ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨t,rfl⟩ := starts hq
    obtain ⟨sub,u,v,e,f,adj⟩ := ih hq
    rw [List.dropLast_cons_cons]
    refine ⟨mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨_,sub,rfl⟩⟩,u,v,e,?_,adj⟩
    obtain ⟨w,eq⟩ := starts sub
    rw [eq] at f ⊢
    exact f
lemma tag_exists (hx : x ∈ S) (hy : y ∈ nbr G S x)
    (hp : p ∈ fan G S k x y) : ∃ t, accepts G S p t := by
  obtain ⟨ys,xy⟩ := back hx hy
  obtain ⟨i,_,a⟩ := extract (mem_filter.mp hp).1
  have insert {u v : V} (hu : u ∈ S) (hv : v ∈ labels G S u) : (u,v) ∈ slots G S :=
    mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,hv,rfl⟩⟩
  cases i with
  | zero =>
    rw [show p = [y] from mem_singleton.mp a]
    by_cases h : marked G S y
    · exact ⟨(y,x),insert ys (by simpa [labels,h] using xy),rfl,by simp⟩
    · exact ⟨(y,y),insert ys (by simp [labels,h]),rfl,by simp⟩
  | succ i =>
    obtain ⟨sub,u,v,e,f,adj⟩ := shorten a
    have mem {p : List V} {u : V} (l : p.getLast? = some u) (s : p.toFinset ⊆ S) : u ∈ S := by
      obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp l
      exact s (by simp)
    have us := mem e (shape a ys).2
    have vs := mem f (shape sub ys).2
    by_cases h : marked G S u
    · exact ⟨(u,v),insert us (by simp [labels,h,nbr,vs,adj]),e,fun _ _ => f⟩
    · exact ⟨(u,u),insert us (by simp [labels,h]),e,fun no => (h no).elim⟩
end Grove
end

-- Meetings
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {S : Finset V} {x y u v a b : V}
  {p q : List V} {i j k : ℕ}
def safe (G : SimpleGraph V) (S : Finset V) (k : ℕ) :=
  ∀ B ⊆ S, B.card ≤ 2*k+1 → (B.card ≤ k+1 ∨ marks G S B ≤ 2) → (inside G B).IsAcyclic
lemma meet (h : safe G S k) (xy : G.Adj x y) (ys : y ∈ S) (vs : v ∈ S)
    (side : x = u ∧ y = v ∨ x = v ∧ y = u)
    (hp : p ∈ routes G S i x y) (hq : q ∈ routes G S j u v)
    (hi : i ≤ k) (hj : j ≤ k) (e : p.getLast? = q.getLast?)
    (small : i = 0 ∨ j = 0 ∨ (marks G S p.toFinset ≤ 1 ∧ marks G S q.toFinset ≤ 1)) :
    p = q := by
  obtain ⟨l,s⟩ := shape hp ys
  obtain ⟨r,t⟩ := shape hq vs
  have common : (p.toFinset ∩ q.toFinset).Nonempty := by
    obtain ⟨w,rfl⟩ := starts hp
    obtain ⟨z,hz⟩ : ∃ z, (y::w).getLast? = some z :=
      ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    obtain ⟨_,eq⟩ := List.getLast?_eq_some_iff.mp hz
    obtain ⟨_,rfl⟩ := List.getLast?_eq_some_iff.mp (e.symm.trans hz)
    exact ⟨z,mem_inter.mpr ⟨by rw [eq];simp,by simp⟩⟩
  have size : (p.toFinset ∪ q.toFinset).card ≤ i+j+1 := by
    have := card_union_add_card_inter p.toFinset q.toFinset
    have := card_pos.mpr common
    have := List.toFinset_card_le p
    have := List.toFinset_card_le q
    omega
  have ac : (inside G (p.toFinset ∪ q.toFinset)).IsAcyclic := by
    apply h _ (union_subset s t) (by omega)
    rcases small with he|he|⟨a,b⟩
    · left; omega
    · left; omega
    right
    unfold marks at *
    rw [filter_union]
    exact (card_union_le _ _).trans (by omega)
  obtain ⟨z,w,hw,wp,absent,lw⟩ := path ac xy hp subset_union_left
  have uv : G.Adj u v := by rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩; exact xy; exact xy.symm
  obtain ⟨d,f,hf,fq,avoid,lf⟩ := path ac uv hq subset_union_right
  obtain rfl := Option.some.inj (lw.symm.trans (e.trans lf))
  rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · refine wp.symm.trans (Eq.trans ?_ fq)
    rw [Subtype.mk.inj ((ac.subsingleton_path y z).elim ⟨w,hw⟩ ⟨f,hf⟩)]
  · have edge : (inside G (p.toFinset ∪ q.toFinset)).Adj x y :=
      ⟨xy,mem_union_right _ (List.mem_toFinset.mpr (fq ▸ f.start_mem_support)),
        mem_union_left _ (List.mem_toFinset.mpr (wp ▸ w.start_mem_support))⟩
    have eq := Subtype.mk.inj ((ac.subsingleton_path x z).elim
      ⟨f,hf⟩ ⟨.cons edge w,hw.cons absent⟩)
    exfalso
    apply avoid
    rw [eq,Walk.support_cons]
    exact List.mem_cons_of_mem _ w.start_mem_support
lemma tag_unique (h : safe G S k) (xy : G.Adj x y) (ys : y ∈ S) (vs : v ∈ S)
    (side : x = u ∧ y = v ∨ x = v ∧ y = u)
    (hp : p ∈ fan G S k x y) (hq : q ∈ fan G S k u v)
    {t : V × V} (pt : accepts G S p t) (qt : accepts G S q t) : p = q := by
  obtain ⟨ph,pk⟩ := mem_filter.mp hp
  obtain ⟨qh,qk⟩ := mem_filter.mp hq
  obtain ⟨i,hi,pp⟩ := extract ph
  obtain ⟨j,hj,qq⟩ := extract qh
  have full := meet h xy ys vs side pp qq hi hj (pt.2.1.trans qt.2.1.symm)
  by_cases m : marked G S t.1
  · cases i with
    | zero => exact full (.inl rfl)
    | succ i =>
      cases j with
      | zero => exact full (.inr (.inl rfl))
      | succ j =>
        have pa := pt.2.2 m (by rw [(shape pp ys).1];omega)
        have qa := qt.2.2 m (by rw [(shape qq vs).1];omega)
        have a := meet h xy ys vs side (shorten pp).1 (shorten qq).1
          (by omega) (by omega) (pa.trans qa.symm) (.inr (.inr ⟨pk,qk⟩))
        obtain ⟨p',ep⟩ := List.getLast?_eq_some_iff.mp pt.2.1
        obtain ⟨q',eq⟩ := List.getLast?_eq_some_iff.mp qt.2.1
        rw [ep,eq,List.dropLast_concat,List.dropLast_concat] at a
        rw [ep,eq,a]
  · have aux {w : List V} (e : w.getLast? = some t.1) (kw : kept G S w) :
        marks G S w.toFinset ≤ 1 := by
      obtain ⟨l,rfl⟩ := List.getLast?_eq_some_iff.mp e
      simpa [marks,kept,filter_insert,m] using kw
    exact full (.inr (.inr ⟨aux pt.2.1 pk,aux qt.2.1 qk⟩))
theorem markedCapacity (h : safe G S k) (c : core G S) (x : V) (hx : x ∈ S)
    (y : V) (hy : y ∈ nbr G S x) :
    (fan G S k x y).card + (fan G S k y x).card ≤ S.card + marks G S S := by
  obtain ⟨ys,xy⟩ := back hx hy
  have adj := (mem_filter.mp hy).2
  have dis : Disjoint (fan G S k x y) (fan G S k y x) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨_,_,a⟩ := extract (mem_filter.mp hp).1
    obtain ⟨_,_,b⟩ := extract (mem_filter.mp hq).1
    obtain ⟨_,rfl⟩ := starts a
    obtain ⟨_,e⟩ := starts b
    exact adj.ne (List.cons.inj e).1.symm
  rw [← card_union_of_disjoint dis]
  let U := fan G S k x y ∪ fan G S k y x
  have ex (p : List V) (hp : p ∈ U) : ∃ t, accepts G S p t :=
    (mem_union.mp hp).elim (tag_exists hx hy) (tag_exists ys xy)
  let f (p : List V) := if hp : p ∈ U then (ex p hp).choose else (x,y)
  have ok (p : List V) (hp : p ∈ U) : accepts G S p (f p) := by
    simp only [f,dif_pos hp]
    exact (ex p hp).choose_spec
  refine (card_le_card_of_injOn f (fun p hp => (ok p hp).1) ?_).trans (slotCount c)
  intro p hp q hq e
  have a := ok p hp
  have b := ok q hq
  rw [e] at a
  rcases mem_union.mp hp with g|g <;> rcases mem_union.mp hq with l|l
  · exact tag_unique h adj ys ys (.inl ⟨rfl,rfl⟩) g l a b
  · exact tag_unique h adj ys hx (.inr ⟨rfl,rfl⟩) g l a b
  · exact tag_unique h adj.symm hx ys (.inr ⟨rfl,rfl⟩) g l a b
  · exact tag_unique h adj.symm hx hx (.inl ⟨rfl,rfl⟩) g l a b
end Grove
end

-- Window
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V}
theorem nineLevels :
    2 * ∑ i ∈ range 10, 2^i = 2046 ∧ ∑ i ∈ range 10, i*2^i = 8194 := by decide
end Grove

-- MarkedCycle
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D T S : Finset V} {b k : ℕ}
lemma pruned (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (room : 3*b < D.card) (cut : boundary G D ≤ b) :
    ∃ T ⊆ inner G D, core G T ∧ 0 < darts G T ∧
      T.card + marks G T T ≤ D.card+b ∧
      2*boundary G T*(3*D.card-5*b) ≤ 4*b*darts G T := by
  let S := inner G D
  obtain ⟨_,u,w,r⟩ := layer reg D
  change D.card ≤ S.card + boundary G D at u
  change boundary G S ≤ 2*boundary G D at w
  change boundary G S + S.card ≤ boundary G D + D.card at r
  have eq := boundary_eq reg S
  have den : boundary G S < S.card := by omega
  have avg : (3*S.card-boundary G S)*S.card ≤ S.card*darts G S := by
    rw [show 3*S.card-boundary G S = darts G S by omega,mul_comm]
  obtain ⟨T,ts,c,p,e⟩ := trim (show subcubic G S from fun x _ => smallNbr reg S x)
    den (by omega) avg
  rw [show 3*S.card-boundary G S = darts G S by omega] at e
  have a := boundary_eq reg T
  have gt : 0 < darts G S := by omega
  have pos := (Nat.mul_pos gt p).trans_le e
  have frac : boundary G T*S.card ≤ boundary G S*T.card := by
    linarith only [e,congrArg (fun t => t*T.card) eq,congrArg (fun t => t*S.card) a]
  have sub := card_le_card ts
  have less : boundary G T ≤ boundary G S := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card by omega)
    exact frac.trans (Nat.mul_le_mul_left _ sub)
  refine ⟨T,ts,c,Nat.pos_of_mul_pos_left pos,?_,?_⟩
  · have := outside_count reg T
    omega
  have extra : boundary G T*darts G S ≤ boundary G S*darts G T := by
    linarith only [frac,congrArg (fun t => t*boundary G T) eq,
      congrArg (fun t => t*boundary G S) a]
  have step : 3*D.card-5*b ≤ darts G S := by omega
  have last : boundary G S ≤ 2*b := by omega
  linarith only [extra,Nat.mul_le_mul_left (boundary G T) step,
    Nat.mul_le_mul_right (darts G T) last]
def window (m b k : ℕ) :=
  ∀ x y : ℕ, 0 < y → x*(3*m-5*b) ≤ 4*b*y →
  (m+b)*y + (∑ i ∈ range (k+1), i*2^i)*x < (2*∑ i ∈ range (k+1), 2^i)*y
def sheltered (G : SimpleGraph V) (D : Finset V) (k : ℕ) :=
  ∃ B ⊆ inner G D, marks G (inner G D) B ≤ 2 ∧ ∃ n ≤ 2*k, Even n ∧ ringIn G B n
theorem markedCycle (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (room : 3*b < D.card) (cut : boundary G D ≤ b) (win : window D.card b k)
    (girth : ∀ n ≤ k+1, ¬ ringIn G D n) : sheltered G D k := by
  obtain ⟨T,ts,c,p,cap,frac⟩ := pruned reg room cut
  by_contra fail
  have ac : safe G T k := by
    intro B bs sz weak
    by_contra bad
    obtain ⟨n,le,ev,lo,f,mem,adj⟩ := cycle col bad
    rcases weak with small|few
    · have sd := (bs.trans ts).trans (layer reg D).1
      exact girth n (by omega) ⟨lo,f,fun i => sd (mem i),adj⟩
    · have bound : n ≤ 2*k := by obtain ⟨j,e⟩ := ev; omega
      exact fail ⟨B,bs.trans ts,(mark_sub reg ts B).trans few,n,bound,ev,lo,f,mem,adj⟩
  have count := markedCount (k:=k) (cap:=D.card+b) c
    (fun x hx y hy => (markedCapacity ac c x hx y hy).trans cap)
  have miss : rich G T + 2*boundary G T = darts G T := by
    have := rich_eq c
    have := boundary_eq reg T
    omega
  have big := win _ _ p frac
  linarith only [big,count,congrArg (fun t => (∑ i ∈ range (k+1), i*2^i)*t) miss]
end Grove
end

-- SelectCycle
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {D S T : Finset V} {m k : ℕ}
lemma ring_mono (sub : S ⊆ T) (r : ringIn G S m) : ringIn G T m := by
  obtain ⟨lo,f,mem,adj⟩ := r
  exact ⟨lo,f,fun i => sub (mem i),adj⟩
lemma evenRing (col : G.Coloring (Fin 2)) (r : ringIn G S m) : Even m := by
  obtain ⟨lo,f,_,e⟩ := r
  let a := (col (f ⟨0,by omega⟩)).val
  have step (i : ℕ) (hi : i < m) :
      ((col (f ⟨i,hi⟩)).val = a ↔ i%2 = 0) := by
    induction i with
    | zero => simp [a]
    | succ i ih =>
      have p := ih (by omega)
      have ne := col.valid (e ⟨i,by omega⟩ ⟨i+1,hi⟩ (.inl rfl))
      have l : a < 2 := (col _).isLt
      omega
  have p := step (m-1) (by omega)
  have ne := col.valid (e ⟨m-1,by omega⟩ ⟨0,by omega⟩ (.inr ⟨by simp;omega,rfl⟩))
  unfold a at p
  exact ⟨m/2,by omega⟩
variable [Fintype V]
theorem depth_mono (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset V) :
    Antitone (depths G D) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (layer reg (depths G D n)).1
end Grove
end

-- Bands18
namespace Grove
open SimpleGraph Finset
def fee18 (a b c : ℕ) := max 72 (max (a-69) (max (b-126) (c-340)))
def price18 (m : ℕ) := fee18 (Nat.log 2 (m^12)) (Nat.log 2 (m^16)) (Nat.log 2 (m^28))
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
lemma fee18_bound {m h a b c : ℕ} (size : 0 < m) (hi : m ≤ h)
    (u : h^12 < 2^(a+1)) (v : h^16 < 2^(b+1)) (w : h^28 < 2^(c+1)) :
    price18 m ≤ fee18 a b c := by
  have x := Nat.log_lt_of_lt_pow (by positivity : m^12 ≠ 0) ((Nat.pow_le_pow_left hi _).trans_lt u)
  have y := Nat.log_lt_of_lt_pow (by positivity : m^16 ≠ 0) ((Nat.pow_le_pow_left hi _).trans_lt v)
  have z := Nat.log_lt_of_lt_pow (by positivity : m^28 ≠ 0) ((Nat.pow_le_pow_left hi _).trans_lt w)
  unfold price18 fee18
  omega
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V}
end Grove

-- Locality
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D S T : Finset V} {m k : ℕ}
def halo (G : SimpleGraph V) (S : Finset V) := S ∪ S.biUnion (nbr G univ)
lemma halo_sub (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : S ⊆ inner G T) :
    halo G S ⊆ T := by
  refine union_subset (sub.trans (layer reg T).1) (biUnion_subset.mpr ?_)
  intro x hx
  have eq : nbr G T x = nbr G univ x :=
    eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _))
      (by rw [degree reg,(mem_filter.mp (sub hx)).2])
  rw [← eq]
  exact filter_subset _ _
end Grove
end

-- Clean
namespace Grove
open SimpleGraph Classical Finset
variable {n m : ℕ} {G : SimpleGraph (Fin n)}
lemma halo_in {V : Type} [Fintype V] {H : SimpleGraph V} {S : Finset V} {x : V} (h : x ∈ S) :
    x ∈ halo H S := mem_union_left _ h
lemma halo_adj {V : Type} [Fintype V] {H : SimpleGraph V} {S : Finset V} {x y : V}
    (h : x ∈ S) (e : H.Adj x y) : y ∈ halo H S :=
  mem_union_right _ (mem_biUnion.mpr ⟨x,h,mem_filter.mpr ⟨mem_univ _,e⟩⟩)
lemma parts (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (x : Fin n) :
    (G.neighborSet x \ (S : Set (Fin n))).ncard +
    (G.neighborSet x ∩ (S : Set (Fin n))).ncard = (G.neighborSet x).ncard := by
  rw [← Set.ncard_union_eq Set.disjoint_sdiff_inter, Set.sdiff_union_inter]
lemma one_val [NeZero m] (lo : 3 ≤ m) : (1 : Fin m).val = 1 := by
  change 1 % m = 1
  exact Nat.mod_eq_of_lt (by omega)
lemma next [NeZero m] (lo : 3 ≤ m) (i : Fin m) :
    i.val + 1 = (i+1).val ∨ i.val + 1 = m ∧ (i+1).val = 0 := by
  rw [Fin.val_add,one_val lo]
  by_cases h : i.val + 1 < m
  · simp [Nat.mod_eq_of_lt h]
  · have eq : i.val + 1 = m := by omega
    simp [eq]
variable [NeZero m] {f : Fin m ↪ Fin n}
lemma close (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, ringIn G (halo G (univ.image f)) t → m/2+3 ≤ t) (u : Fin m) (l : ℕ) (hl : 1 ≤ l) (le : l < m)
    (z : Fin n) (start : G.Adj z (f u)) (stop : G.Adj (f (u + ⟨l,le⟩)) z)
    (fresh : ∀ i : Fin m, i.val ≤ l → f (u+i) ≠ z) : m/2+3 ≤ l + 2 := by
  let g (i : Fin (l+2)) := if hi : i.val ≤ l then f (u+⟨i.val,by omega⟩) else z
  apply minim
  refine ⟨by omega,⟨g,?_⟩,?_,?_⟩
  · intro i j e
    unfold g at e
    split at e <;> split at e
    · exact Fin.ext (congrArg (@Fin.val m) (add_left_cancel (f.injective e)))
    · exact (fresh _ (by assumption) e).elim
    · exact (fresh _ (by assumption) e.symm).elim
    · exact Fin.ext (by omega)
  · intro i
    change g i ∈ _
    unfold g
    split
    · exact halo_in (mem_image_of_mem f (mem_univ _))
    · exact halo_adj (mem_image_of_mem f (mem_univ u)) start.symm
  · intro i j h
    change G.Adj (g i) (g j)
    unfold g
    split <;> split
    · have eq : (⟨j.val,by omega⟩ : Fin m) = (⟨i.val,by omega⟩ : Fin m) + 1 := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt' (by simp; omega)]
        simp; omega
      rw [eq,← add_assoc]
      exact cyc _
    · have eq : i.val = l := by omega
      simpa only [eq] using stop
    · have eq : j.val = 0 := by omega
      rw [show (⟨j.val, by omega⟩ : Fin m) = 0 from Fin.ext eq,add_zero]; exact start
    · omega
omit [NeZero m] in
lemma gaps (i j : Fin m) (ne : i ≠ j) : (j-i).val + (i-j).val = m := by
  have work (a b : Fin m) (h : a.val < b.val) : (b-a).val + (a-b).val = m := by
    rw [Fin.sub_val_of_le (show a ≤ b from h.le),Fin.val_sub,Nat.mod_eq_of_lt (by omega)]
    omega
  rcases lt_or_gt_of_ne ne with h|h
  · exact work i j h
  · rw [add_comm]; exact work j i h
lemma chord (lo : 3 ≤ m) (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, ringIn G (halo G (univ.image f)) t → m/2+3 ≤ t) (i j : Fin m) (e : G.Adj (f i) (f j)) :
    f j = f (i+1) ∨ f j = f (i-1) := by
  have side (i j : Fin m) (e : G.Adj (f i) (f j)) :
      f j = f (i+1) ∨ m/2+3 ≤ (j-i).val+1 := by
    have ne : i ≠ j := fun eq => e.ne (congrArg f eq)
    have hz : (j-i).val ≠ 0 := fun h => ne (sub_eq_zero.mp (Fin.ext h)).symm
    have val := one_val lo
    by_cases h : (j-i).val = 1
    · exact Or.inl (congrArg f ((sub_eq_iff_eq_add').mp (Fin.ext (h.trans val.symm))))
    have le : (j-i).val-1 < m := by omega
    have eq : i + (⟨(j-i).val-1,le⟩ : Fin m) + 1 = j := by
      rw [add_assoc,show (⟨(j-i).val-1,le⟩ : Fin m) + 1 = j-i by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt' (by simp; omega)]
        simp; omega,add_sub_cancel]
    have low := close cyc minim i _ (by omega) le (f j) e.symm
      (by simpa only [eq] using cyc (i + ⟨(j-i).val-1,le⟩)) (by
        intro r hr same
        have er : j-i = r := sub_eq_iff_eq_add'.mpr (f.injective same).symm
        have := congrArg Fin.val er
        omega)
    exact Or.inr (by omega)
  rcases side i j e with a|a
  · exact Or.inl a
  rcases side j i e.symm with b|b
  · exact Or.inr (congrArg f (eq_sub_iff_add_eq.mpr (f.injective b).symm))
  have := gaps i j (fun eq => e.ne (congrArg f eq))
  omega
lemma spokes (_lo : 5 ≤ m) (cyc : ∀ i, G.Adj (f i) (f (i+1)))
    (minim : ∀ t, ringIn G (halo G (univ.image f)) t → m/2+3 ≤ t) (i j : Fin m) {z : Fin n}
    (outside : ∀ r, f r ≠ z) (e : G.Adj z (f i)) (g : G.Adj z (f j)) : i = j := by
  by_contra ne
  have aux (a b : Fin m) (na : a ≠ b) (p : G.Adj z (f a)) (q : G.Adj z (f b)) :
      m/2+3 ≤ (b-a).val+2 := by
    have hz : (b-a).val ≠ 0 := fun h => na (sub_eq_zero.mp (Fin.ext h)).symm
    exact close cyc minim a _ (by omega) (b-a).isLt z p (by simpa using q.symm)
      (fun r _ => outside _)
  have := aux i j ne e g
  have := aux j i (Ne.symm ne) g e
  have := gaps i j ne
  omega
lemma clean {S : Finset (Fin n)} (lo : 5 ≤ m) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (cyc : ∀ i, G.Adj (f i) (f (i+1))) (minim : ∀ t, ringIn G (halo G (univ.image f)) t → m/2+3 ≤ t)
    (hs : S = Finset.univ.image f) :
    (∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1) ∧
    (∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) := by
  have mem (i : Fin m) : f i ∈ S := hs ▸ Finset.mem_image_of_mem f (Finset.mem_univ _)
  have out (x) (hx : x ∈ S) : (G.neighborSet x \ (S : Set (Fin n))).ncard = 1 := by
    rw [hs] at hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    have pair : G.neighborSet (f i) ∩ (S : Set (Fin n)) = {f (i+1),f (i-1)} := by
      ext y
      constructor
      · rintro ⟨e,hy⟩
        change y ∈ S at hy
        rw [hs] at hy
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        exact chord (by omega) cyc minim i j e
      · rintro (rfl | h)
        · exact ⟨cyc i,mem _⟩
        obtain rfl : y = f (i-1) := h
        exact ⟨by simpa using (cyc (i-1)).symm,mem _⟩
    have ne : ∀ i : Fin m, i+1 ≠ i-1 := by
      intro i e
      have u : i+1+1 = i := eq_sub_iff_add_eq.mp e
      have t : (1 : Fin m)+1 = 0 := by
        rw [add_assoc] at u
        exact add_left_cancel (u.trans (add_zero _).symm)
      have v := congrArg Fin.val t
      rw [Fin.val_add_one_of_lt' (by have := one_val (m := m) (by omega); omega),
        one_val (by omega),Fin.val_zero] at v
      omega
    have p := parts G S (f i)
    rw [pair, Set.ncard_pair (f.injective.ne (ne i)), reg] at p
    omega
  refine ⟨out,?_⟩
  intro x y z e g ey ez
  by_cases hx : x ∈ S
  · exact (Set.ncard_le_one (Set.toFinite _)).mp (out x hx).le
      y ⟨e,fun hy => ey (iff_of_true hx hy)⟩ z ⟨g,fun hz => ez (iff_of_true hx hz)⟩
  have hy : y ∈ S := Classical.byContradiction fun h => ey (iff_of_false hx h)
  have hz : z ∈ S := Classical.byContradiction fun h => ez (iff_of_false hx h)
  rw [hs] at hy hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  have eq := spokes lo cyc minim i j (z := x) (fun r eq => hx (eq ▸ mem r)) e g
  exact congrArg f eq
end Grove

-- Anchors
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D S T : Finset V} {k : ℕ}
section Fixed
variable {n : ℕ} {H : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
structure Anchored (H : SimpleGraph (Fin n)) (A : Finset (Fin n)) (k : ℕ) : Prop where
  size : A.card = 2*k
  ring : ∃ (_ : NeZero (2*k)) (f : Fin (2*k) ↪ Fin n), A = univ.image f ∧
    ∀ i, H.Adj (f i) (f (i+1))
  out : ∀ x ∈ A, (H.neighborSet x \ (A : Set (Fin n))).ncard = 1
  indep : ∀ {x y z}, H.Adj x y → H.Adj x z →
    ¬ (x ∈ A ↔ y ∈ A) → ¬ (x ∈ A ↔ z ∈ A) → y = z
end Fixed
end Grove
end

-- RegionCut
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D A T : Finset V}
def cross (G : SimpleGraph V) (A B : Finset V) := ∑ x ∈ A, (nbr G B x).card
omit [Fintype V] in
lemma swapCross (G : SimpleGraph V) (A B : Finset V) :
    cross G A B = cross G B A := by
  unfold cross nbr
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]
omit [Fintype V] in
lemma partsCross (G : SimpleGraph V) (A B D : Finset V) (dj : Disjoint A B) :
    cross G D (A ∪ B) = cross G D A + cross G D B := by
  unfold cross nbr
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ A) (filter_subset _ B) dj)]
theorem cut_identity (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ D) :
    boundary G A + boundary G (D \ A) = boundary G D + 2*cross G A (D \ A) := by
  let B := D \ A
  have dj : Disjoint A B := disjoint_sdiff_self_right
  have eq : A ∪ B = D := union_sdiff_of_subset sub
  have d : darts G D = darts G A + darts G B + 2*cross G A B := by
    rw [← eq]
    change cross G (A ∪ B) (A ∪ B) = cross G A A + cross G B B + 2*cross G A B
    rw [partsCross G A B _ dj,swapCross G _ A,swapCross G (A ∪ B) B,
      partsCross G A B A dj,partsCross G A B B dj,swapCross G B A]
    omega
  have := boundary_eq reg A
  have := boundary_eq reg B
  have := boundary_eq reg D
  have sz : A.card+B.card=D.card := by rw [← card_union_of_disjoint dj,eq]
  change boundary G A + boundary G B = boundary G D + 2*cross G A B
  omega
end Grove
end

-- Roots
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def roots (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (i : Fin 2)
    (S : Finset (Fin n)) := Sᶜ.filter fun v => col v = i ∧ ¬∀ w, G.Adj v w → w ∈ Sᶜ
lemma root_mem {v : Fin n} (h : v ∈ roots G col i S) :
    v ∉ S ∧ col v = i ∧ ∃ w ∈ S, G.Adj v w := by
  obtain ⟨a,b,c⟩ := mem_filter.mp h
  push Not at c
  obtain ⟨w,e,s⟩ := c
  exact ⟨mem_compl.mp a,b,w,by simpa using s,e⟩
end Grove
end

-- TrimEdges
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T R L K : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma nb_union (G : SimpleGraph (Fin n)) (x : Fin n) (dj : Disjoint T R) :
    (nbr G (T ∪ R) x).card = (nbr G T x).card + (nbr G R x).card := by
  unfold nbr
  rw [filter_union,card_union_of_disjoint
    (Disjoint.mono (filter_subset _ T) (filter_subset _ R) dj)]
lemma splitCross (G : SimpleGraph (Fin n)) (L : Finset (Fin n)) (dj : Disjoint T R) :
    cross G L (T ∪ R) = cross G L T + cross G L R := by
  unfold cross
  simp_rw [nb_union G _ dj,sum_add_distrib]
lemma degreeSplit (reg : ∀ x, (G.neighborSet x).ncard = 3) (T : Finset (Fin n)) (x : Fin n) :
    (nbr G T x).card + (nbr G Tᶜ x).card = 3 := by
  rw [← nb_union G x disjoint_compl_right,union_compl,degree reg]
lemma outsideEdges (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    boundary G T = cross G T Tᶜ := by
  exact sum_congr rfl fun x _ => congrArg card (by ext; simp [nbr,and_comm])
lemma crossSub (G : SimpleGraph (Fin n)) {X Y U V : Finset (Fin n)}
    (x : X ⊆ Y) (u : U ⊆ V) : cross G X U ≤ cross G Y V := by
  exact (sum_le_sum (s:=X) fun _ _ => card_le_card (filter_subset_filter _ u)).trans
    (sum_le_sum_of_subset x)
def doubleRoot (G : SimpleGraph (Fin n)) (R L : Finset (Fin n)) :=
  R.filter (fun v => (nbr G L v).card = 2)
lemma rootFree (h : ∀ x ∈ R, col x = i) {x : Fin n} (hx : x ∈ R) :
    ∀ y, G.Adj x y → y ∉ R := fun y e hy => col.valid e ((h x hx).trans (h y hy).symm)
lemma forward (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (eq : R = roots G col i S) (off : Disjoint T S) (x : Fin n) (hx : x ∈ R) :
    (nbr G T x).card ≤ 2 := by
  obtain ⟨_,_,u,us,e⟩ := root_mem (eq ▸ hx : x ∈ roots G col i S)
  have := degreeSplit reg T x
  have := card_pos.mpr (show (nbr G Tᶜ x).Nonempty from
    ⟨u,mem_filter.mpr ⟨mem_compl.mpr (fun h => Finset.disjoint_left.mp off h us),e⟩⟩)
  omega
end Grove
end

-- Erosion
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D A U : Finset (Fin n)}
lemma relativeStrip (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ D) (i : ℕ) :
    boundary G (A ∩ depths G D i) + (A ∩ depths G D i).card ≤ boundary G A + A.card := by
  induction i with
  | zero => simp [depths,inter_eq_left.mpr sub]
  | succ i ih =>
    let X := A ∩ depths G D i
    let Y := A ∩ depths G D (i+1)
    have ys : Y ⊆ X := inter_subset_inter Subset.rfl (depth_mono reg D (by omega : i ≤ i+1))
    have low (v) (hv : v ∈ X \ Y) : (nbr G X v).card ≤ 2 := by
      obtain ⟨m,a⟩ := mem_sdiff.mp hv
      have ne : (nbr G (depths G D i) v).card ≠ 3 := fun e =>
        a (mem_inter.mpr ⟨(mem_inter.mp m).1,mem_filter.mpr ⟨(mem_inter.mp m).2,e⟩⟩)
      have := smallNbr reg (depths G D i) v
      exact (card_le_card (filter_subset_filter _ inter_subset_right)).trans (by change (nbr G (depths G D i) v).card ≤ 2;omega)
    have e : X \ (X \ Y) = Y := by ext v; simp; grind
    have l := strip reg (show X \ Y ⊆ X from sdiff_subset) low
    have dec : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [dec] at l
    rw [e] at l
    exact l.trans ih
lemma frontier (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ D) (i : ℕ) :
    let U := depths G D i
    cross G (A ∩ U) Uᶜ + (A ∩ U).card ≤ A.card + cross G A (A ∪ U)ᶜ := by
  intro U
  have us : U ⊆ D := (depth_bounds reg D i).1
  have h := relativeStrip reg (union_subset sub us) i
  change boundary G ((A ∪ U) ∩ U) + ((A ∪ U) ∩ U).card ≤ _ at h
  rw [inter_eq_right.mpr subset_union_right, outsideEdges, outsideEdges] at h
  have e : A ∩ U ∪ (U \ A) = U := by ext; simp; tauto
  have f : A ∪ (U \ A) = A ∪ U := by ext; simp
  have d : Disjoint (A ∩ U) (U \ A) :=
    disjoint_sdiff_self_right.mono_left inter_subset_left
  have one (B) : cross G (A ∩ U) B + cross G (U \ A) B = cross G U B := by
    rw [swapCross G _ B,swapCross G (U \ A) B,← splitCross G B d,e,swapCross]
  have two (B) : cross G A B + cross G (U \ A) B = cross G (A ∪ U) B := by
    rw [swapCross G _ B,swapCross G (U \ A) B,← splitCross G B disjoint_sdiff_self_right,f,swapCross]
  have le := crossSub G (Subset.rfl : U \ A ⊆ _) (compl_subset_compl.mpr
    (show U ⊆ A ∪ U from subset_union_right))
  rw [← one, ← two] at h
  have := card_union_add_card_inter A U
  omega
lemma singleLoss (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ D) (i : ℕ) :
    2*(A ∩ depths G D i).card ≤ (A ∩ depths G D (i+1)).card + A.card +
      cross G A (A ∪ depths G D i)ᶜ := by
  let U := depths G D i
  have step : (A ∩ U).card ≤ (A ∩ inner G U).card + cross G (A ∩ U) Uᶜ := by
    have e : A ∩ inner G U = (A ∩ U).filter fun x => (nbr G U x).card = 3 := by
      ext; simp [inner,and_assoc]
    rw [e,card_filter,cross,← sum_add_distrib]
    have ones : (A ∩ U).card = ∑ _v ∈ A ∩ U, (1:ℕ) := by simp
    rw [ones]
    apply sum_le_sum
    intro x _
    have := degreeSplit reg U x
    split <;> omega
  have z := frontier reg sub i
  change 2*(A ∩ U).card ≤ (A ∩ inner G U).card + A.card + cross G A (A ∪ U)ᶜ
  change cross G (A ∩ U) Uᶜ + (A ∩ U).card ≤ A.card + cross G A (A ∪ U)ᶜ at z
  omega
theorem erosion (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ D)
    (i : ℕ) {e f : ℕ} (ex : cross G A Dᶜ ≤ e)
    (shallow : cross G A (D \ (A ∪ depths G D i)) ≤ f) :
    A.card ≤ (A ∩ depths G D (i+1)).card + (2^(i+1)-1)*e + (2^i-1)*f := by
  induction i with
  | zero =>
    have h := singleLoss reg sub 0
    rw [depths,inter_eq_left.mpr sub,union_eq_right.mpr sub] at h
    simp only [pow_zero,Nat.reduceSub,zero_mul,add_zero]
    omega
  | succ i ih =>
    have inc : D \ (A ∪ depths G D i) ⊆ D \ (A ∪ depths G D (i+1)) := by
      intro x hx
      obtain ⟨m,a⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨m,fun b => a (union_subset_union Subset.rfl
        (depth_mono reg D (by omega : i ≤ i+1)) b)⟩
    have old := ih ((crossSub G Subset.rfl inc).trans shallow)
    let X := A ∪ depths G D (i+1)
    have decomp : Xᶜ = Dᶜ ∪ (D \ X) := by
      have sub' : X ⊆ D := union_subset sub (depth_bounds reg D _).1
      ext; simp; grind
    have dj : Disjoint Dᶜ (D \ X) := disjoint_compl_left.mono_right sdiff_subset
    have next := singleLoss reg sub (i+1)
    rw [show (A ∪ depths G D (i+1))ᶜ = _ from decomp, splitCross G A dj] at next
    have eq (j t : ℕ) : (2^(j+1)-1)*t = 2*((2^j-1)*t)+t := by
      have z : 2^(j+1)-1 = 2*(2^j-1)+1 := by
        have : 0 < (2:ℕ)^j := by positivity
        rw [pow_succ]; omega
      rw [z,add_mul,mul_assoc,one_mul]
    rw [eq (i+1) e,eq i f]
    unfold X at next
    omega
end Grove
end

-- Bough
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V} {p : ℕ}
def upper18 (p : ℕ) := fee18 ((p+1)*12) ((p+1)*16) ((p+1)*28)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
lemma fee18_top {m p : ℕ} (hi : m < 2^(p+1)) : price18 m ≤ upper18 p := by
  have step (i : ℕ) : Nat.log 2 (m^i) ≤ (p+1)*i := by
    have := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left hi.le i)
    rwa [← pow_mul,Nat.log_pow (by decide)] at this
  have := step 12
  have := step 16
  have := step 28
  unfold price18 upper18 fee18
  omega
end Grove

-- Reach
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D S T : Finset V}
  {x y : V} {i j k : ℕ} {p q : List V}
lemma depthStep (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hx : x ∈ depths G D (i+1)) (e : G.Adj x y) : y ∈ depths G D i :=
  halo_sub reg (singleton_subset_iff.mpr hx) (halo_adj (mem_singleton_self x) e)
end Grove
end

-- Arc
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G H : SimpleGraph V} {S T B : Finset V}
  {x y z : V} {m i j k : ℕ} {p q : List V}
lemma routeReach (a : p ∈ routes G T i x y) (endp : p.getLast? = some z)
    (lift : ∀ u ∈ p.toFinset, ∀ v ∈ p.toFinset, G.Adj u v → H.Adj u v) :
    H.Reachable y z := by
  induction i generalizing x y p with
  | zero =>
    rw [show p = [y] from mem_singleton.mp a] at endp
    obtain rfl : y = z := by simpa using endp
    exact .rfl
  | succ i ih =>
    obtain ⟨w,hw,t⟩ := mem_biUnion.mp a
    obtain ⟨r,hr,rfl⟩ := mem_image.mp t
    obtain ⟨u,rfl⟩ := starts hr
    have e := lift y (by simp) w (by simp) (mem_filter.mp (mem_erase.mp hw).2).2
    exact e.reachable.trans (ih hr endp (fun u hu v hv => lift u
      (by rw [List.toFinset_cons]; exact mem_insert_of_mem hu) v
      (by rw [List.toFinset_cons]; exact mem_insert_of_mem hv)))
variable [NeZero m] {f : Fin m ↪ V}
def arcSet (f : Fin m ↪ V) (a b : Fin m) :=
  univ.image (fun i : Fin ((b-a).val+1) => f (a + ⟨i.val,by omega⟩))
lemma arcReach (cyc : ∀ i, G.Adj (f i) (f (i+1))) (a b : Fin m)
    (lift : ∀ u ∈ arcSet f a b, ∀ v ∈ arcSet f a b, G.Adj u v → H.Adj u v) :
    H.Reachable (f a) (f b) := by
  have work (i : ℕ) (hi : i ≤ (b-a).val) : H.Reachable (f a) (f (a+⟨i,by omega⟩)) := by
    have mem (j : ℕ) (hj : j ≤ (b-a).val) : f (a+⟨j,by omega⟩) ∈ arcSet f a b :=
      mem_image.mpr ⟨⟨j,by omega⟩,mem_univ _,rfl⟩
    induction i with
    | zero =>
      rw [show (⟨0,by omega⟩ : Fin m) = 0 from rfl,add_zero]
    | succ i ih =>
      apply (ih (by omega) mem).trans
      apply Adj.reachable
      apply lift _ (mem i (by omega)) _ (mem _ hi)
      rw [show (⟨i+1,by omega⟩ : Fin m) = ⟨i,by omega⟩ + 1 by
        apply Fin.ext; rw [Fin.val_add_one_of_lt' (by simp; omega)],← add_assoc]
      exact cyc _
  simpa using work (b-a).val le_rfl
theorem arcCycle (cyc : ∀ i, G.Adj (f i) (f (i+1))) {a b : Fin m} (ne : a ≠ b)
    (dis : ∀ u, f u ∉ T) (ys : y ∈ T) (zs : z ∈ T)
    (e : G.Adj (f a) y) (g : G.Adj (f b) z)
    (hp : p ∈ routes G T i (f a) y) (hq : q ∈ routes G T j (f b) z)
    (eq : p.getLast? = q.getLast?) :
    ¬ (inside G (arcSet f a b ∪ (p.toFinset ∪ q.toFinset))).IsAcyclic := by
  let U := arcSet f a b ∪ (p.toFinset ∪ q.toFinset)
  let H := (inside G U).deleteEdges {s(f a,y)}
  have amem : f a ∈ arcSet f a b := by
    refine mem_image.mpr ⟨⟨0,by omega⟩,mem_univ _,?_⟩
    change f (a + 0) = _
    rw [add_zero]
  have bmem : f b ∈ arcSet f a b := by
    refine mem_image.mpr ⟨⟨(b-a).val,by omega⟩,mem_univ _,?_⟩
    change f (a + (b-a)) = _
    rw [add_sub_cancel]
  have ym : y ∈ p.toFinset := by obtain ⟨_,rfl⟩ := starts hp; simp
  have zm : z ∈ q.toFinset := by obtain ⟨_,rfl⟩ := starts hq; simp
  have lift {u v} (um : u ∈ U) (vm : v ∈ U) (h : G.Adj u v)
      (avoid : ¬ (u = f a ∧ v = y) ∧ ¬ (u = y ∧ v = f a)) : H.Adj u v := by
    refine deleteEdges_adj.mpr ⟨⟨h,um,vm⟩,?_⟩
    simpa [Sym2.eq_iff] using avoid
  have arc : H.Reachable (f a) (f b) := by
    apply arcReach cyc
    intro u hu v hv adj
    apply lift (mem_union_left _ hu) (mem_union_left _ hv) adj
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    obtain ⟨r,_,rfl⟩ := mem_image.mp hv
    exact ⟨fun h => dis _ (h.2.symm ▸ ys),fun h => dis _ (h.1.symm ▸ ys)⟩
  have last : H.Adj (f b) z := lift (mem_union_left _ bmem)
    (mem_union_right _ (mem_union_right _ zm)) g
    ⟨fun h => ne (f.injective h.1).symm,fun h => dis b (h.1.symm ▸ ys)⟩
  have extLift (w : Finset V) (ws : w ⊆ T) (wu : w ⊆ U) :
      ∀ u ∈ w, ∀ v ∈ w, G.Adj u v → H.Adj u v :=
    fun u hu v hv adj => lift (wu hu) (wu hv) adj
      ⟨fun h => dis a (h.1 ▸ ws hu),fun h => dis a (h.2 ▸ ws hv)⟩
  obtain ⟨t,tend⟩ : ∃ t, p.getLast? = some t := by
    obtain ⟨w,rfl⟩ := starts hp
    exact ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  have l := routeReach hp tend (extLift _ (shape hp ys).2
    (subset_union_left.trans subset_union_right))
  have r := routeReach hq (eq.symm.trans tend) (extLift _ (shape hq zs).2
    (subset_union_right.trans subset_union_right))
  have spoke : (inside G U).Adj (f a) y :=
    ⟨e,mem_union_left _ amem,mem_union_right _ (mem_union_left _ ym)⟩
  intro ac
  exact isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac spoke)
    (arc.trans (last.reachable.trans (r.trans l.symm)))
theorem arcBound (cyc : ∀ i, G.Adj (f i) (f (i+1))) {a b : Fin m} (ne : a ≠ b)
    (dis : ∀ u, f u ∉ T) (ys : y ∈ T) (zs : z ∈ T)
    (e : G.Adj (f a) y) (g : G.Adj (f b) z)
    (hp : p ∈ routes G T i (f a) y) (hq : q ∈ routes G T j (f b) z)
    (eq : p.getLast? = q.getLast?) (forest : clear G S k)
    (sub : ∀ u, f u ∈ S) (ps : p.toFinset ⊆ S) (qs : q.toFinset ⊆ S) :
    2*k+2 ≤ (b-a).val+i+j+2 := by
  by_contra! h
  apply arcCycle cyc ne dis ys zs e g hp hq eq
  apply forest
  · apply union_subset _ (union_subset ps qs)
    exact image_subset_iff.mpr fun _ _ => sub _
  have u : (arcSet f a b).card ≤ (b-a).val+1 := by
    unfold arcSet
    exact card_image_le.trans (by simp)
  have both : (p.toFinset ∩ q.toFinset).Nonempty := by
    obtain ⟨w,rfl⟩ := starts hp
    obtain ⟨v,hv⟩ : ∃ v, (y::w).getLast? = some v :=
      ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
    obtain ⟨_,e₁⟩ := List.getLast?_eq_some_iff.mp hv
    obtain ⟨_,e₂⟩ := List.getLast?_eq_some_iff.mp (eq.symm.trans hv)
    exact ⟨v,mem_inter.mpr ⟨by rw [e₁];simp,by rw [e₂];simp⟩⟩
  have := card_union_add_card_inter p.toFinset q.toFinset
  have := card_pos.mpr both
  have := List.toFinset_card_le p
  have := List.toFinset_card_le q
  have := (shape hp ys).1
  have := (shape hq zs).1
  exact (card_union_le _ _).trans (by omega)
end Grove
end

-- Collision
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k i j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {y z : Fin n} {p q : List (Fin n)}
structure Meeting (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (f : Fin (2*k) ↪ Fin n)
    (a b : Fin (2*k)) (y z : Fin n) (p q : List (Fin n)) (i j : ℕ) : Prop where
  cyc : ∀ r, G.Adj (f r) (f (r+1))
  diff : a ≠ b
  dis : ∀ r, f r ∉ T
  left : y ∈ T
  right : z ∈ T
  first : G.Adj (f a) y
  second : G.Adj (f b) z
  route₁ : p ∈ routes G T i (f a) y
  route₂ : q ∈ routes G T j (f b) z
  eq : p.getLast? = q.getLast?
omit [NeZero (2*k)] in
lemma colorRoute {V : Type} {G : SimpleGraph V} {T : Finset V} {p : List V} {x y z : V} (col : G.Coloring (Fin 2)) (hp : p ∈ routes G T i x y)
    (last : p.getLast? = some z) : (col z).val = ((col y).val+i)%2 := by
  induction i generalizing x y p with
  | zero =>
    rw [show p = [y] from mem_singleton.mp hp] at last
    obtain rfl : y = z := by simpa using last
    omega
  | succ i ih =>
    obtain ⟨w,hw,t⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp t
    obtain ⟨u,rfl⟩ := starts hq
    have := col.valid (mem_filter.mp (mem_erase.mp hw).2).2
    have := ih hq last
    omega
variable (h : Meeting G T f a b y z p q i j)
include h
lemma Meeting.swap : Meeting G T f b a z y q p j i :=
  ⟨h.cyc,h.diff.symm,h.dis,h.right,h.left,h.second,h.first,h.route₂,h.route₁,h.eq.symm⟩
lemma Meeting.girth (col : G.Coloring (Fin 2)) {u : ℕ} (no : long G u) :
    2*u+2 ≤ (b-a).val+i+j+2 :=
  arcBound h.cyc h.diff h.dis h.left h.right h.first h.second h.route₁ h.route₂ h.eq
    (forest_of_no_ring col (no univ)) (fun _ => mem_univ _) (subset_univ _) (subset_univ _)
lemma Meeting.parity (col : G.Coloring (Fin 2)) (color : col y = col z) : Even (i+j) := by
  obtain ⟨t,tend⟩ : ∃ t, p.getLast? = some t := by
    obtain ⟨w,eq⟩ := starts h.route₁
    rw [eq]
    exact ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  have := colorRoute col h.route₁ tend
  have := colorRoute col h.route₂ (h.eq.symm.trans tend)
  exact ⟨(i+j)/2,by omega⟩
end Grove
end

-- Packing
namespace Grove
open SimpleGraph Finset Classical
variable {U : Type} [Fintype U] {m d : ℕ}
theorem arcPacking [NeZero m] (a : U → Fin m) (bound : d ≤ m)
    (gap : ∀ u v, u ≠ v → d ≤ (a v - a u).val) :
    Fintype.card U * d ≤ m := by
  let ix (t : Fin d) : Fin m := ⟨t.val,by omega⟩
  let addr (u : U × Fin d) := a u.1 + ix u.2
  have cmp (u v : U) (t s : Fin d) (eq : a u + ix t = a v + ix s) (le : s ≤ t) :
      u = v := by
    by_contra ne
    have e : a v - a u = ix t - ix s := by
      rw [sub_eq_sub_iff_add_eq_add,← eq,add_comm]
    have := gap u v ne
    rw [e,Fin.sub_val_of_le (show ix s ≤ ix t from le)] at this
    change d ≤ t.val-s.val at this
    omega
  have inj : Function.Injective addr := by
    rintro ⟨u,t⟩ ⟨v,s⟩ eq
    change a u + ix t = a v + ix s at eq
    have e : u = v := (le_total s t).elim (cmp u v t s eq) (fun l => (cmp v u s t eq.symm l).symm)
    subst v
    have h : ix t = ix s := add_left_cancel eq
    exact Prod.ext rfl (Fin.ext (congrArg (@Fin.val m) h))
  simpa using Fintype.card_le_of_injective addr inj
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {f : Fin (2*k) ↪ Fin n}
structure Arrivals (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (f : Fin (2*k) ↪ Fin n)
    (col : G.Coloring (Fin 2)) (U : Type) (r : ℕ) where
  pos : U → Fin (2*k)
  root : U → Fin n
  word : U → List (Fin n)
  cyc : ∀ a, G.Adj (f a) (f (a+1))
  dis : ∀ a, f a ∉ T
  mem : ∀ u, root u ∈ T
  spoke : ∀ u, G.Adj (f (pos u)) (root u)
  color : ∀ u v, col (root u) = col (root v)
  route : ∀ u, word u ∈ ball G T r (f (pos u)) (root u)
  ends : ∀ u v, (word u).getLast? = (word v).getLast?
  distinct : ∀ u v, pos u = pos v → word u = word v → u = v
variable {col : G.Coloring (Fin 2)} {r : ℕ} (a : Arrivals G T f col U r)
omit [Fintype U] in
lemma Arrivals.pair (u v : U) (diff : a.pos u ≠ a.pos v) :
    ∃ i ≤ r, ∃ j ≤ r, Meeting G T f (a.pos u) (a.pos v) (a.root u) (a.root v)
      (a.word u) (a.word v) i j := by
  obtain ⟨i,hi,p⟩ := extract (a.route u)
  obtain ⟨j,hj,q⟩ := extract (a.route v)
  exact ⟨i,hi,j,hj,a.cyc,diff,a.dis,a.mem u,a.mem v,a.spoke u,a.spoke v,p,q,a.ends u v⟩
lemma globalRoutes {W : Type} [Fintype W] {H : SimpleGraph W} {X : Finset W}
    {x y : W} {p : List W} {j : ℕ} (a : p ∈ routes H X j x y) :
    p ∈ routes H univ j x y := by
  induction j generalizing x y p with
  | zero => exact a
  | succ j ih =>
    obtain ⟨z,h,t⟩ := mem_biUnion.mp a
    obtain ⟨q,hq,rfl⟩ := mem_image.mp t
    obtain ⟨ne,g⟩ := mem_erase.mp h
    exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨ne,mem_filter.mpr
      ⟨mem_univ _,(mem_filter.mp g).2⟩⟩,mem_image.mpr ⟨q,ih hq,rfl⟩⟩
lemma globalBall {W : Type} [Fintype W] {H : SimpleGraph W} {X : Finset W}
    {x y : W} {p : List W} {j g : ℕ} (a : p ∈ ball H X j x y) (le : j ≤ g) :
    p ∈ ball H univ g x y := by
  obtain ⟨i,hi,t⟩ := extract a
  exact mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),globalRoutes t⟩
theorem Arrivals.shortBound (a : Arrivals G T f col U r) {g : ℕ} (no : long G g)
    (anchor : Anchored G S k) (mem : ∀ i, f i ∈ S) (off : Disjoint T S)
    (small : r ≤ g) (cap : g-r ≤ k) : Fintype.card U * (g-r) ≤ k := by
  have inj : Function.Injective a.pos := by
    intro u v eq
    have x := mem (a.pos u)
    have y := Finset.disjoint_left.mp off (a.mem u)
    have z := Finset.disjoint_left.mp off (a.mem v)
    have b := a.spoke v
    have toAll (w : U) : a.word w ∈ ball G univ g (f (a.pos w)) (a.root w) := by
      exact globalBall (a.route w) small
    have q := toAll v
    rw [← eq] at b q
    have e := anchor.indep (a.spoke u) b (fun e => y (e.mp x)) (fun e => z (e.mp x))
    rw [← e] at q
    exact a.distinct u v eq (same (forest_of_no_ring col (no univ)) (mem_univ _)
      (a.spoke u) (toAll u) q (a.ends u v))
  have gap (u v : U) (ne : u ≠ v) : 2*(g-r) ≤ (a.pos v-a.pos u).val := by
    obtain ⟨i,hi,j,hj,h⟩ := a.pair u v (inj.ne ne)
    have := h.girth col no
    omega
  have pack := arcPacking a.pos (by omega : 2*(g-r) ≤ 2*k) gap
  rw [← mul_assoc,mul_comm (Fintype.card U),mul_assoc] at pack
  omega
end Grove

-- Fare
namespace Grove
open SimpleGraph Finset Classical
variable {U : Type} [Fintype U] {h z k : ℕ}
lemma toBall {W : Type} {H : SimpleGraph W} {X : Finset W} {x y : W}
    {p : List W} {j r : ℕ} (a : p ∈ routes H X j x y) (le : j ≤ r) :
    p ∈ ball H X r x y := mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),a⟩
variable {n : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {col : G.Coloring (Fin 2)}
end Grove

-- Changes
namespace Grove
variable {m t s k u a b : ℕ}
lemma ratio (pos : 0 < m) (den : 0 < b) (bound : b*m ≤ a*s)
    (test : a^k ≤ 2^u*b^k) : Nat.log 2 (m^k) ≤ Nat.log 2 (s^k) + u := by
  have h : m^k ≤ 2^u*s^k := by
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < b^k by positivity)
    have z := Nat.pow_le_pow_left bound k
    rw [mul_pow,mul_pow] at z
    apply z.trans
    rw [← mul_assoc,mul_comm (b^k)]
    exact Nat.mul_le_mul_right _ test
  have up : m^k < 2^(Nat.log 2 (s^k)+u+1) := by
    rw [show Nat.log 2 (s^k)+u+1 = u+(Nat.log 2 (s^k)+1) by omega,pow_add]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_left
      (Nat.lt_pow_succ_log_self (by decide) _) (by positivity))
  exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by positivity) up)
end Grove

-- TrimCut
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T R L K A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def inward {V : Type} (G : SimpleGraph V) (D A : Finset V) := cross G A (D \ A)
lemma inward_eq {V : Type} {H : SimpleGraph V} {U B : Finset V} (sub : B ⊆ U) :
    darts H B + inward H U B = cross H B U := by
  change cross H B B + cross H B (U \ B) = _
  rw [← partsCross _ _ _ _ disjoint_sdiff_self_right,union_sdiff_of_subset sub]
end Grove
end

-- Extract
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def middle (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (i : Fin 2)
    (D S T : Finset (Fin n)) := (D ∩ T) \ roots G col i S
def farLinks (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (i : Fin 2)
    (S T : Finset (Fin n)) := cross G (T \ roots G col i S) Tᶜ
structure Data (G : SimpleGraph (Fin n)) (D A : Finset (Fin n)) (k d f p r c : ℕ) : Prop where
  subset : A ⊆ D
  pos : 0 < A.card
  half : 2*A.card ≤ D.card
  cut : inward G D A ≤ c
  eq : c+r=p+f
  first : p ≤ 3*(k-d)+f
  low : f+1 ≤ p
  far : f+3*(k-d) ≤ 2*k
  cap : p ≤ k+r
  roots : 2*r ≤ p
  small : c ≤ 3*k-3
  one : c ≤ k+f
  two : c ≤ 3*(k-d)+2*f
end Grove
end

-- Branches
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} {G : SimpleGraph V} {T R : Finset V}
    {x y : V} {p : List V} {i j h : ℕ}
def stage (G : SimpleGraph V) (R T : Finset V) (j : ℕ) :=
  R.biUnion (fun y => routes G T (j+1) y y)
def pool (G : SimpleGraph V) (R T : Finset V) (h : ℕ) :=
  (range h).biUnion (stage G R T)
def steps (p : List V) := p.length-1
lemma stageInfo (sub : R ⊆ T) (hp : p ∈ stage G R T j) :
    steps p = j+1 ∧ ∃ y ∈ R, p ∈ routes G T (j+1) y y := by
  obtain ⟨y,hy,r⟩ := mem_biUnion.mp hp
  have := (shape r (sub hy)).1
  exact ⟨by unfold steps;omega,y,hy,r⟩
lemma poolInfo (sub : R ⊆ T) (hp : p ∈ pool G R T h) :
    0 < steps p ∧ steps p ≤ h ∧ ∃ y ∈ R, p ∈ routes G T (steps p) y y := by
  obtain ⟨j,hj,hp⟩ := mem_biUnion.mp hp
  have := mem_range.mp hj
  obtain ⟨e,y,hy,r⟩ := stageInfo sub hp
  rw [e]
  exact ⟨by omega,by omega,y,hy,r⟩
lemma useSpoke (out : x ∉ T) (a : p ∈ routes G T (i+1) y y) :
    p ∈ routes G T (i+1) x y := by
  obtain ⟨z,hz,g⟩ := mem_biUnion.mp a
  obtain ⟨_,m⟩ := mem_erase.mp hz
  have zt := (mem_filter.mp m).1
  exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨by rintro rfl;contradiction,m⟩,g⟩
lemma sumStage (G : SimpleGraph V) (R T : Finset V) (j : ℕ) (F : List V → ℕ) :
    ∑ p ∈ stage G R T j, F p = ∑ y ∈ R, ∑ p ∈ routes G T (j+1) y y, F p := by
  unfold stage
  apply sum_biUnion
  intro u _ v _ ne
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨_,rfl⟩ := starts hp
  obtain ⟨_,eq⟩ := starts hq
  exact ne (List.cons.inj eq).1
lemma startCount (G : SimpleGraph V) (R T : Finset V) :
    (stage G R T 0).card = cross G R T := by
  have e := sumStage G R T 0 (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [e]
  apply sum_congr rfl
  intro y _
  have s := sum_routes (G:=G) (S:=T) (i:=0) (x:=y) (y:=y) (fun _ => 1)
  have miss : y ∉ nbr G T y := fun m => (mem_filter.mp m).2.ne rfl
  simp only [sum_const,smul_eq_mul,mul_one,erase_eq_of_notMem miss] at s
  rw [s]
  simp [routes]
variable [Nonempty V]
def tip (p : List V) := p.getLast?.getD (Classical.arbitrary V)
lemma tipSpec (hp : p ∈ routes G T i x y) : p.getLast? = some (tip p) := by
  obtain ⟨w,rfl⟩ := starts hp
  simp [tip,List.getLast?_cons]
def escapes (G : SimpleGraph V) (T : Finset V) (p : List V) :=
  3 - (nbr G T (tip p)).card
variable [Fintype V]
lemma routeDouble (reg : ∀ x, (G.neighborSet x).ncard = 3) (xy : G.Adj x y)
    (xt : x ∈ T) (yt : y ∈ T) (j : ℕ) :
    (routes G T (j+1) x y).card + ∑ p ∈ routes G T j x y, escapes G T p =
      2 * (routes G T j x y).card := by
  induction j generalizing x y with
  | zero =>
    have e := sum_routes (G:=G) (S:=T) (i:=0) (x:=x) (y:=y) (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at e
    rw [e]
    have := card_erase_add_one (show x ∈ nbr G T y from mem_filter.mpr ⟨xt,xy.symm⟩)
    have := smallNbr reg T y
    simp [routes,escapes,tip]
    omega
  | succ j ih =>
    have e (i : ℕ) := sum_routes (G:=G) (S:=T) (i:=i) (x:=x) (y:=y) (fun _ => 1)
    simp only [sum_const,smul_eq_mul,mul_one] at e
    rw [e (j+1),sum_routes,e j,← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro z hz
    obtain ⟨zt,yz⟩ := mem_filter.mp (mem_erase.mp hz).2
    rw [← ih yz yt zt]
    congr 1
    apply sum_congr rfl
    intro p hp
    obtain ⟨_,rfl⟩ := starts hp
    simp [escapes,tip,List.getLast?_cons_cons]
theorem stageDouble (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : R ⊆ T) (j : ℕ) :
    (stage G R T (j+1)).card + ∑ p ∈ stage G R T j, escapes G T p =
      2 * (stage G R T j).card := by
  have e (i : ℕ) := sumStage G R T i (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [e (j+1),sumStage,e j,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro y hy
  have t (i : ℕ) := sum_routes (G:=G) (S:=T) (i:=i) (x:=y) (y:=y) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at t
  rw [t (j+1),sum_routes,t j,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro z hz
  obtain ⟨zt,yz⟩ := mem_filter.mp (mem_erase.mp hz).2
  rw [← routeDouble reg yz (sub hy) zt j]
  congr 1
  apply sum_congr rfl
  intro p hp
  obtain ⟨_,rfl⟩ := starts hp
  simp [escapes,tip,List.getLast?_cons_cons]
end Grove
end

-- Frame
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p : List (Fin n)} {v : Fin n}
omit [NeZero (2*k)] in
lemma tipMem {V : Type} [Nonempty V] {w : List V} (t : w.getLast? = some (tip w)) :
    tip w ∈ w.toFinset := by
  generalize tip w = x at t ⊢
  obtain ⟨_,eq⟩ := List.getLast?_eq_some_iff.mp t
  rw [eq];simp
variable [Nonempty (Fin n)]
end Grove
end

-- Small
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v : Fin n}
    [Nonempty (Fin n)]
def fromRoot (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) (f : Fin (2*k) ↪ Fin n)
    (p : List (Fin n)) : Prop :=
  ∃ a y, y ∈ R ∧ G.Adj (f a) y ∧ p ∈ routes G T (steps p) (f a) y
end Grove
end

-- Payload
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v : Fin n}
    [Nonempty (Fin n)]
lemma inPool {V : Type} {G : SimpleGraph V} {R T : Finset V} {j : ℕ} {p : List V}
    (hj : j < 4) (m : p ∈ stage G R T j) : p ∈ pool G R T 4 :=
  mem_biUnion.mpr ⟨j,mem_range.mpr hj,m⟩
end Grove
end

-- Sites
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {V : Type} [Nonempty V] {H : SimpleGraph V} {B : Finset V}
    {x y : V} {l : List V} {j : ℕ}
lemma previousStep (h : l ∈ routes H B (j+1) x y) :
    ∃ r ∈ routes H B j x y, H.Adj (tip l) (tip r) := by
  induction j generalizing x y l with
  | zero =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp a
    have e := (mem_filter.mp (mem_erase.mp hz).2).2
    rw [show w = [z] from mem_singleton.mp hw]
    exact ⟨[y],mem_singleton_self _,by simpa [tip] using e.symm⟩
  | succ j ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp a
    obtain ⟨r,hr,t⟩ := ih hw
    refine ⟨y::r,mem_biUnion.mpr ⟨z,hz,mem_image.mpr ⟨r,hr,rfl⟩⟩,?_⟩
    obtain ⟨_,rfl⟩ := starts hw
    obtain ⟨_,rfl⟩ := starts hr
    exact t
lemma backOne {C : Finset V} (h : l ∈ stage H C B (j+1)) :
    ∃ r ∈ stage H C B j, H.Adj (tip l) (tip r) := by
  obtain ⟨u,hu,r⟩ := mem_biUnion.mp h
  obtain ⟨m,hm,e⟩ := previousStep r
  exact ⟨m,mem_biUnion.mpr ⟨u,hu,hm⟩,e⟩
lemma backZero {C : Finset V} (h : l ∈ stage H C B 0) : ∃ u ∈ C, H.Adj (tip l) u := by
  obtain ⟨u,hu,r⟩ := mem_biUnion.mp h
  obtain ⟨l,m,e⟩ := previousStep r
  rw [show l = [u] from mem_singleton.mp m] at e
  exact ⟨u,hu,by simpa [tip] using e⟩
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v : Fin n}
    [Nonempty (Fin n)]
def sites (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) (j : ℕ) :=
  (stage G R T j).image tip
lemma parentSite (h : v ∈ sites G R T (j+1)) :
    ∃ u ∈ sites G R T j, G.Adj v u := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  obtain ⟨l,m,e⟩ := backOne hw
  exact ⟨tip l,mem_image.mpr ⟨l,m,rfl⟩,e⟩
lemma firstSite (h : v ∈ sites G R T 0) : ∃ u ∈ R, G.Adj v u := by
  obtain ⟨w,hw,rfl⟩ := mem_image.mp h
  exact backZero hw
end Grove
end

-- Remove
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {X Y T L R K A : Finset (Fin n)} {v : Fin n}
lemma splitLeft (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (dj : Disjoint X T) :
    cross G (X ∪ T) Y = cross G X Y + cross G T Y := sum_union dj
lemma hasParent (sub : A ⊆ T) (h : ∃ u ∈ T, u ∉ A ∧ G.Adj v u) :
    (nbr G A v).card+1 ≤ (nbr G T v).card := by
  obtain ⟨u,t,off,e⟩ := h
  apply card_lt_card
  refine ⟨filter_subset_filter _ sub,fun s => off ?_⟩
  exact (mem_filter.mp (s (mem_filter.mpr ⟨t,e⟩))).1
lemma cutErase (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : X ⊆ A) :
    boundary G (A \ X)+3*X.card ≤ boundary G A+2*cross G X A := by
  let Y := A \ X
  have dj : Disjoint X Y := disjoint_sdiff_self_right
  have eq : X ∪ Y = A := union_sdiff_of_subset sub
  have dart : darts G A ≤ darts G Y + 2*cross G X A := by
    change cross G A A ≤ cross G Y Y + 2*cross G X A
    rw [← eq,splitLeft _ _ dj,splitCross G Y dj,splitCross G X dj,swapCross G Y X]
    omega
  have := boundary_eq reg A
  have := boundary_eq reg Y
  have sz : X.card+Y.card = A.card := by rw [← card_union_of_disjoint dj,eq]
  change boundary G Y+3*X.card ≤ _
  omega
lemma stripCost (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : X ⊆ A) (at' : A ⊆ T)
    (parent : ∀ v ∈ X, ∃ u ∈ T, u ∉ A ∧ G.Adj v u) :
    boundary G (A \ X) + 2*cross G X Tᶜ ≤ boundary G A + X.card := by
  have cap : cross G X A + cross G X Tᶜ ≤ X.card*2 := by
    unfold cross
    rw [← sum_add_distrib]
    apply sum_le_card_nsmul
    intro v hv
    have := degreeSplit reg T v
    have := hasParent at' (parent v hv)
    omega
  have := cutErase reg sub
  omega
def leavesAt (G : SimpleGraph (Fin n)) (A X : Finset (Fin n)) :=
  X.filter (fun v => (nbr G A v).card ≤ 1)
lemma firstLeaves (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : X ⊆ L)
    (at' : A ⊆ T) (ka : K = doubleRoot G R L) (al : A = L ∪ K)
    (lr : L = T \ R) (parent : ∀ v ∈ X, ∃ u ∈ R, G.Adj v u) (rt : R ⊆ T)
    (exit1 : ∀ v ∈ X, (nbr G Tᶜ v).card ≤ 1) :
    cross G X Tᶜ ≤ (leavesAt G A X).card + 2*K.card := by
  have cap : cross G X K ≤ 2*K.card := by
    rw [swapCross]
    refine (crossSub G Subset.rfl sub).trans ?_
    unfold cross
    rw [sum_const_nat (m:=2) (fun v hv =>
      (mem_filter.mp (ka ▸ hv : v ∈ doubleRoot G R L)).2),mul_comm]
  apply le_trans _ (Nat.add_le_add_left cap _)
  rw [leavesAt,card_filter,cross,cross,← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  have := exit1 v hv
  obtain ⟨u,ur,e⟩ := parent v hv
  by_cases uk : u ∈ K
  · have := card_pos.mpr (show (nbr G K v).Nonempty from ⟨u,mem_filter.mpr ⟨uk,e⟩⟩)
    omega
  have off : u ∉ A := by rw [al,lr];simp [ur,uk]
  have := hasParent at' (show ∃ w ∈ T, w ∉ A ∧ G.Adj v w from ⟨u,rt ur,off,e⟩)
  have := degreeSplit reg T v
  split <;> omega
end Grove
end

-- Remainder
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v : Fin n}
variable {X Y Z K A L : Finset (Fin n)}
lemma stripKeep (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (dj : Disjoint L K) (eq : A = L ∪ K)
    (low : ∀ v ∈ K, (nbr G A v).card ≤ 2) :
    boundary G L ≤ boundary G A + K.card := by
  have kl : K ⊆ A := by rw [eq];exact subset_union_right
  have e : A \ K = L := by
    ext x;rw [eq,mem_sdiff,mem_union];have no : x ∈ L → x ∉ K := fun h => Finset.disjoint_left.mp dj h;tauto
  have h := cutErase reg kl
  rw [e] at h
  have le : cross G K A ≤ K.card*2 := sum_le_card_nsmul _ _ _ low
  omega
lemma afterTwo (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (rt : R ⊆ T) (eq : L = T \ R) (xs : X ⊆ L) (ys : Y ⊆ L)
    (dj : Disjoint X Y) (parent : ∀ v ∈ X, ∃ u ∈ R, G.Adj v u)
    (next : ∀ v ∈ Y, ∃ u ∈ X, G.Adj v u) :
    let B := (L \ X) \ Y
    B.card + X.card + Y.card = L.card ∧
    boundary G B + 2*cross G X Tᶜ + 2*cross G Y Tᶜ ≤ boundary G L + X.card + Y.card := by
  intro B
  have lt : L ⊆ T := by rw [eq];exact sdiff_subset
  have rem : Y ⊆ L \ X := fun v hv =>
    mem_sdiff.mpr ⟨ys hv,Finset.disjoint_right.mp dj hv⟩
  have sx := card_sdiff_add_card_eq_card xs
  have sy := card_sdiff_add_card_eq_card rem
  have a := stripCost reg xs lt (by
    intro v hv
    obtain ⟨u,h,e⟩ := parent v hv
    exact ⟨u,rt h,by simp [eq,h],e⟩)
  have c := stripCost reg rem (sdiff_subset.trans lt) (by
    intro v hv
    obtain ⟨u,h,e⟩ := next v hv
    exact ⟨u,lt (xs h),by simp [h],e⟩)
  unfold B; constructor <;> omega
end Grove
end

-- Exits
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v : Fin n}
    [Nonempty (Fin n)]
omit [Nonempty (Fin n)] in
lemma exitUnion (G : SimpleGraph (Fin n)) (A D J : Finset (Fin n)) :
    cross G A (D ∩ J)ᶜ ≤ cross G A Dᶜ + cross G A Jᶜ := by
  unfold cross
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro v _
  have s : nbr G (D ∩ J)ᶜ v ⊆ nbr G Dᶜ v ∪ nbr G Jᶜ v := by
    intro w
    simp [nbr]
    tauto
  exact (card_le_card s).trans (card_union_le _ _)
end Grove
end

-- HallCore
namespace Direct20
namespace Force
open SimpleGraph Classical FourCut
variable {n : ℕ} {S U V : Finset (Fin n)} {G : SimpleGraph (Fin n)}
lemma exterior_count (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z)
    :
    2 * (Sᶜ.filter (fun z => c z = i)).card + S.card = n ∧
    2 * (Sᶜ.filter (fun z => c z = i ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)).card + 2 * S.card = n := by
  let T := Sᶜ
  let A := T.filter fun z => c z = i
  let B := T.filter fun z => ¬ c z = i
  let d := fun x => (G.neighborSet x \ (T : Set (Fin n))).ncard
  have ha := partition_count reg T A B (by
    intro x hx y e
    have eq : c x = i := (Finset.mem_filter.mp hx).2
    have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
    simp [B,ne])
  have hb := partition_count reg T B A (by
    intro x hx y e
    have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
    have eq : c y = i := by have := c.valid e; omega
    simp [A,eq])
  rw [swap] at hb
  have tot : (∑ x ∈ A, d x) + (∑ x ∈ B, d x) = S.card := by
    rw [Finset.sum_filter_add_sum_filter_not]
    unfold d T
    rw [flip_cut,Finset.sum_congr rfl out]
    simp
  have balance (P : Finset (Fin n)) (k : ℕ)
      (const : ∀ x ∈ P, (G.neighborSet x \ (P : Set (Fin n))).ncard = k)
      (small : k < 3) : 2 * (P.filter (fun z => c z = i)).card = P.card := by
    let A := P.filter fun z => c z = i
    let B := P.filter fun z => ¬ c z = i
    have ha := partition_count reg P A B (by
      intro x hx y e
      have eq : c x = i := (Finset.mem_filter.mp hx).2
      have ne : c y ≠ i := fun hy => c.valid e (eq.trans hy.symm)
      simp [B,ne])
    have hb := partition_count reg P B A (by
      intro x hx y e
      have ne : c x ≠ i := (Finset.mem_filter.mp hx).2
      have eq : c y = i := by
        have := c.valid e
        omega
      simp [A,eq])
    rw [swap] at hb
    have cons (Q : Finset (Fin n)) (h : Q ⊆ P) :
        (∑ x ∈ Q, (G.neighborSet x \ (P : Set (Fin n))).ncard) = Q.card * k := by
      rw [Finset.sum_congr rfl (fun x hx => const x (h hx))]
      simp
    rw [cons _ (Finset.filter_subset _ P)] at ha hb
    have split : A.card + B.card = P.card := Finset.card_filter_add_card_filter_not ..
    unfold A B at ha hb split
    interval_cases k <;> omega
  have inside := balance S 1 out (by decide)
  have both := balance Finset.univ 0 (fun x _ => by simp) (by decide)
  have together : (S.filter (fun z => c z = i)).card + A.card =
      (Finset.univ.filter (fun z => c z = i)).card := by
    unfold A T
    rw [← Finset.card_union_of_disjoint
      (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) disjoint_compl_right),
      ← Finset.filter_union,Finset.union_compl]
  rw [Finset.card_univ,Fintype.card_fin] at both
  have ct : A.card + B.card + S.card = n := by
    rw [Finset.card_filter_add_card_filter_not,Finset.card_compl,Fintype.card_fin]
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega
  let free := fun x => ∀ y, G.Adj x y → y ∈ T
  have part := Finset.card_filter_add_card_filter_not (s := A) free
  have eq : (A.filter (fun x => ¬free x)).card = ∑ x ∈ A, d x := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have xt : x ∈ T := (Finset.mem_filter.mp hx).1
    split
    next h =>
      have atMost : d x ≤ 1 := by
        refine (Set.ncard_le_one (Set.toFinite _)).mpr ?_
        rintro a ⟨xa,na⟩ b ⟨xb,nb⟩
        exact indep xa xb (fun e => na (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
          (fun e => nb (Finset.mem_compl.mpr (mt e.mpr (Finset.mem_compl.mp xt))))
      unfold free at h
      push Not at h
      obtain ⟨w,e,hw⟩ := h
      exact Nat.le_antisymm (Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem ⟨e,hw⟩)) atMost
    next h =>
      have sub : G.neighborSet x ⊆ (T : Set (Fin n)) := not_not.mp h
      unfold d
      rw [Set.sdiff_eq_empty.mpr sub, Set.ncard_empty]
  change 2 * A.card + S.card = n ∧ 2 * (T.filter (fun z => c z = i ∧ free z)).card + 2 * S.card = n
  rw [← Finset.filter_filter]
  change 2 * A.card + S.card = n ∧ 2 * (A.filter free).card + 2 * S.card = n
  unfold d at *
  omega
end Force
namespace Force
open SimpleGraph Classical FourCut
variable {n : ℕ} {S X Z : Finset (Fin n)} {G : SimpleGraph (Fin n)}
def Away (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (i : Fin 2)
    (S X : Finset (Fin n)) :=
  ∀ x ∈ X, x ∈ Sᶜ ∧ c x = i ∧ ∀ y, G.Adj x y → y ∈ Sᶜ
def Blocked (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (S : Finset (Fin n)) :=
  ∃ (i j : Fin 2) (X Z : Finset (Fin n)), i ≠ j ∧
    Away G c i S X ∧ Away G c j S Z ∧ X.Nonempty ∧ Z.Nonempty ∧
    (∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z) ∧ n < 2 * (S.card + X.card + Z.card)
lemma extend (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : ¬ Blocked G c S)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) :
    ∃ M : G.Subgraph, M.IsPerfectMatching ∧
      ∀ x y, G.Adj x y → ¬ (x ∈ S ↔ y ∈ S) → M.Adj x y := by
  have counts (i) := exterior_count c i reg out indep
  refine extend_cut ⟨c⟩ c indep ?_
  rintro T (rfl | rfl) i X Y one sub free keep
  · by_cases h : X.Nonempty
    · obtain ⟨x,hx⟩ := h
      have inc : G.neighborSet x ⊆ (T : Set (Fin n)) := fun y e => free x hx y e
      have p := out x (sub hx)
      rw [Set.sdiff_eq_empty.mpr inc,Set.ncard_empty] at p
      omega
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  · by_contra! fail
    obtain ⟨j,hj⟩ := exists_ne i
    let R := fun k => Sᶜ.filter (fun z => c z = k ∧ ∀ w, G.Adj z w → w ∈ Sᶜ)
    have bal (k) : 2 * (R k).card + 2 * S.card = n := (counts k).2
    have xi : X ⊆ R i := fun x hx => Finset.mem_filter.mpr ⟨sub hx,one x hx,free x hx⟩
    let Z := R j \ Y
    have low : (R j).card ≤ Z.card + Y.card := by
      have inc : R j ⊆ Z ∪ Y := by
        intro z hz
        by_cases h : z ∈ Y
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩)
      exact (Finset.card_le_card inc).trans (Finset.card_union_le _ _)
    have high := Finset.card_le_card xi
    have := bal i
    have := bal j
    have prop (z) (hz : z ∈ Z) := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
    have rest (z) (hz : z ∈ Z) : ∀ w, G.Adj z w → w ∈ Sᶜ := (prop z hz).2.2
    have anti (x) (hx : x ∈ X) (z) (hz : z ∈ Z) : ¬ G.Adj x z :=
      fun e => (Finset.mem_sdiff.mp hz).2 (keep x hx z e (rest z hz))
    apply no
    exact ⟨i,j,X,Z,hj.symm,fun x hx => ⟨sub hx,one x hx,free x hx⟩,prop,
      Finset.card_pos.mp (by omega),Finset.card_pos.mp (by omega),anti,by omega⟩
lemma surround (c : G.Coloring (Fin 2)) {i j : Fin 2}
    (ij : i ≠ j) (one : Away G c i S X) (other : Away G c j S Z)
    (anti : ∀ x ∈ X, ∀ z ∈ Z, ¬ G.Adj x z) :
    ∃ Y : Finset (Fin n), Y.card + Z.card = (Sᶜ.filter fun v => c v = j).card ∧
      (∀ y ∈ Y, y ∈ Sᶜ ∧ c y = j ∧ y ∉ Z) ∧
      (∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y) := by
  let T := Sᶜ.filter fun v => c v = j
  have sub : Z ⊆ T := fun z hz => Finset.mem_filter.mpr ⟨(other z hz).1,(other z hz).2.1⟩
  refine ⟨T \ Z, Finset.card_sdiff_add_card_eq_card sub,?_,?_⟩
  · intro y hy
    obtain ⟨m,e⟩ := Finset.mem_sdiff.mp hy
    exact ⟨(Finset.mem_filter.mp m).1,(Finset.mem_filter.mp m).2,e⟩
  · intro x hx y e
    have := c.valid e
    have := (one x hx).2.1
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨(one x hx).2.2 y e,by omega⟩,fun h => anti x hx y h e⟩
end Force
namespace Force
open SimpleGraph Classical FourCut
variable {n : ℕ} {S X Y Z W : Finset (Fin n)} {G : SimpleGraph (Fin n)}
noncomputable def cut (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :=
  ∑ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard
structure Shore (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2))
    (i j : Fin 2) (S X Y : Finset (Fin n)) (d : ℕ) : Prop where
  away : Away G c i S X
  non : X.Nonempty
  other : ∀ y ∈ Y, y ∈ Sᶜ ∧ c y = j
  all : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y
  card : Y.card = X.card + d
  edges : cut G (X ∪ Y) = 3*d
def Division (G : SimpleGraph (Fin n)) (c : G.Coloring (Fin 2)) (S : Finset (Fin n)) :=
  ∃ (i j : Fin 2) (X Y Z W : Finset (Fin n)) (d : ℕ), i ≠ j ∧
    Shore G c i j S X Y d ∧ Shore G c j i S Z W d ∧
    Disjoint (X ∪ Y) (Z ∪ W) ∧ (X ∪ Y) ∪ (Z ∪ W) = Sᶜ ∧
    2 ≤ d ∧ 2*d < S.card ∧ S.card ≤ 6*d ∧
    n = S.card + 2*(X.card + Z.card + d)
lemma count_edges (c : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (one : ∀ x ∈ X, c x = i) (other : ∀ y ∈ Y, c y ≠ i)
    (all : ∀ x ∈ X, ∀ y, G.Adj x y → y ∈ Y) :
    cut G (X ∪ Y) + 3*X.card = 3*Y.card := by
  have dj := Finset.disjoint_left.mpr
    (show ∀ ⦃x⦄, x ∈ X → x ∈ Y → False from fun x h k => other x k (one x h))
  have a := partition_count reg (X ∪ Y) X Y (by
    intro x hx y e
    exact iff_of_true (Finset.mem_union_right _ (all x hx y e)) (all x hx y e))
  have b := partition_count reg (X ∪ Y) Y X (by
    intro x hx y e
    have ne : y ∉ Y := by
      intro hy
      have := other x hx
      have := other y hy
      have := c.valid e
      omega
    simp [ne])
  rw [swap] at b
  have z : (∑ x ∈ X, (G.neighborSet x \ (↑(X ∪ Y) : Set (Fin n))).ncard) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have h : G.neighborSet x ⊆ (↑(X ∪ Y) : Set (Fin n)) :=
      fun y e => Finset.mem_union_right _ (all x hx y e)
    rw [Set.sdiff_eq_empty.mpr h, Set.ncard_empty]
  unfold cut
  rw [Finset.sum_union dj]
  omega
lemma sum_cuts (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) (dj : Disjoint X Y) :
    cut G (X ∪ Y) ≤ cut G X + cut G Y := by
  unfold cut
  rw [Finset.sum_union dj]
  apply Nat.add_le_add
  · exact Finset.sum_le_sum fun _ _ => Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_left))
  · exact Finset.sum_le_sum fun _ _ => Set.ncard_le_ncard
      (Set.sdiff_subset_sdiff_right (Finset.coe_subset.mpr Finset.subset_union_right))
lemma divide (c : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (block : Blocked G c S) (lo : 7 ≤ S.card)
    (out : ∀ x ∈ S, (G.neighborSet x \ (S : Set (Fin n))).ncard = 1)
    (indep : ∀ {x y z}, G.Adj x y → G.Adj x z →
      ¬ (x ∈ S ↔ y ∈ S) → ¬ (x ∈ S ↔ z ∈ S) → y = z) : Division G c S := by
  obtain ⟨i,j,X,Z,ij,hx,hz,nx,nz,anti,lt⟩ := block
  obtain ⟨Y,ys,hy,xy⟩ := surround c ij hx hz anti
  obtain ⟨W,ws,hw,zw⟩ := surround c ij.symm hz hx (fun z k x h e => anti x h z k e.symm)
  have xc (x) (h : x ∈ X) := (hx x h).2.1
  have zc (z) (h : z ∈ Z) := (hz z h).2.1
  have yc (y) (h : y ∈ Y) : c y ≠ i := fun e => ij (e.symm.trans (hy y h).2.1)
  have wc (w) (h : w ∈ W) : c w ≠ j := fun e => ij ((hw w h).2.1.symm.trans e)
  have off : X ∪ Y ⊆ Sᶜ := Finset.union_subset
    (fun x h => (hx _ h).1) (fun y h => (hy _ h).1)
  have bi := (exterior_count c i reg out indep).1
  have bj := (exterior_count c j reg out indep).1
  have lx := count_edges c i reg xc yc xy
  have lz := count_edges c j reg zc wc zw
  have dj : Disjoint (X ∪ Y) (Z ∪ W) := by
    refine Finset.disjoint_left.mpr ?_
    intro v h k
    rcases Finset.mem_union.mp h with a|a <;> rcases Finset.mem_union.mp k with b|b
    · exact ij ((xc v a).symm.trans (zc v b))
    · exact (hw v b).2.2 a
    · exact (hy v a).2.2 b
    · exact wc v b (hy v a).2.1
  have eq : X ∪ Y ∪ (Z ∪ W) = Sᶜ := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset off (Finset.union_subset
      (fun z h => (hz _ h).1) (fun w h => (hw _ h).1)))
    rw [Finset.card_union_of_disjoint dj,
      Finset.card_union_of_disjoint (show Disjoint X Y from
        Finset.disjoint_left.mpr fun _ a b => yc _ b (xc _ a)),
      Finset.card_union_of_disjoint (show Disjoint Z W from
        Finset.disjoint_left.mpr fun _ a b => wc _ b (zc _ a)),
      Finset.card_compl,Fintype.card_fin]
    omega
  have le := sum_cuts G _ _ dj
  rw [eq,show cut G Sᶜ = S.card from by
    unfold cut
    rw [flip_cut,Finset.sum_congr rfl out]
    simp] at le
  refine ⟨i,j,X,Y,Z,W,Y.card-X.card,ij,⟨hx,nx,fun y h => ⟨(hy y h).1,(hy y h).2.1⟩,
    xy,by omega,by omega⟩,⟨hz,nz,fun w h => ⟨(hw w h).1,(hw w h).2.1⟩,
    zw,by omega,by omega⟩,dj,eq,by omega,by omega,by omega,by omega⟩
end Force
end Direct20

-- General
noncomputable section
namespace Direct20
open SimpleGraph Finset Classical Grove
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T X Y Z W : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
lemma rootCount (col : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (a : Anchored G S k) :
    (roots G col i S).card = k := by
  obtain ⟨b,e⟩ := Force.exterior_count col i reg a.out a.indep
  let L := Sᶜ.filter fun v => col v = i
  let free := fun v => ∀ w, G.Adj v w → w ∈ Sᶜ
  have eq : (L.filter free).card + (roots G col i S).card = L.card := by
    have := card_filter_add_card_filter_not (s:=L) free
    simpa only [roots,L,free,filter_filter] using this
  unfold L free at eq
  rw [filter_filter] at eq
  have := a.size
  omega
end Direct20
end

-- Profiles
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
def shallow (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (D S : Finset (Fin n))
    (i : Fin 2) (j : ℕ) := (S.filter fun v => col v ≠ i ∧ v ∉ depths G D j).card
end Canopy
end

-- Sides
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove Direct20
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T X Y Z W R : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i j : Fin 2}
structure Shore (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D S T : Finset (Fin n)) (i : Fin 2) (k d : ℕ) : Prop where
  surplus : 2 ≤ d ∧ d < k
  edge : boundary G T = 3*d
  off : Disjoint T S
  closed : ∀ v ∈ T, col v ≠ i → ∀ w, G.Adj v w → w ∈ T
  number : (roots G col i S).card = k
  contains : roots G col i S ⊆ T
  half : 2*(D ∩ T).card ≤ D.card
lemma toShore (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (a : Anchored G S k) (ne : i ≠ j)
    (s : Force.Shore G col i j S X Y d) (t : Force.Shore G col j i S Z W d)
    (all : (X ∪ Y) ∪ (Z ∪ W) = Sᶜ) (sur : 2 ≤ d ∧ d < k)
    (half : 2*(D ∩ (X ∪ Y)).card ≤ D.card) : Shore G col D S (X ∪ Y) j k d := by
  refine ⟨sur,?_,?_,?_,rootCount col j reg a,?_,half⟩
  · rw [← s.edges]
    unfold boundary Force.cut
    apply sum_congr rfl
    intro x _
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp [nbr]
  · apply Finset.disjoint_left.mpr
    intro v hv m
    rcases mem_union.mp hv with u|u
    · exact mem_compl.mp (s.away v u).1 m
    · exact mem_compl.mp (s.other v u).1 m
  · intro v hv h w e
    rcases mem_union.mp hv with u|u
    · exact mem_union_right _ (s.all v u w e)
    · exact (h (s.other v u).2).elim
  · intro v hv
    obtain ⟨off,color,w,ws,e⟩ := root_mem hv
    have m := mem_compl.mpr off
    rw [← all] at m
    rcases mem_union.mp m with u|u
    · exact u
    rcases mem_union.mp u with h|h
    · exact (mem_compl.mp ((t.away v h).2.2 w e) ws).elim
    · exact (ne ((t.other v h).2.symm.trans color)).elim
lemma Shore.firstSteps (b : Shore G col D S T i k d) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (eq : R = roots G col i S) :
    cross G R T = 3*(k-d) + cross G (T \ R) Tᶜ := by
  have sub : R ⊆ T := by rw [eq]; exact b.contains
  have sz : R.card = k := eq ▸ b.number
  have all := splitCross G R (T:=T) (R:=Tᶜ) disjoint_compl_right
  rw [union_compl] at all
  have cnt : cross G R univ = 3*k := by simp [cross,degree reg,sz,mul_comm]
  have both : cross G R Tᶜ + cross G (T \ R) Tᶜ = 3*d := by
    rw [swapCross G R,swapCross G (T \ R),← splitCross G Tᶜ disjoint_sdiff_self_right,
      union_sdiff_of_subset sub,swapCross,← outsideEdges,b.edge]
  have := b.surplus
  omega
end Canopy
end

-- Cost18
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D S A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
theorem exitEq (G : SimpleGraph (Fin n)) (sub : A ⊆ D) :
    boundary G A = inward G D A + cross G A Dᶜ := by
  have e : Aᶜ = (D \ A) ∪ Dᶜ := by
    ext x; simp; specialize @sub x; tauto
  rw [outsideEdges,e,splitCross G A (disjoint_compl_right.mono_left sdiff_subset)]
  unfold inward
  have dec : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
  rw [dec]
end Canopy

-- Loss18
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k d j : ℕ} {G : SimpleGraph (Fin n)} {D S T R L : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def poor (G : SimpleGraph (Fin n)) (D R : Finset (Fin n)) (j : ℕ) :=
  R.filter (fun v => v ∉ depths G D j)
lemma poorBound (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (a : Anchored G S k) (eq : R = roots G col i S) (D : Finset (Fin n)) (j : ℕ) :
    (poor G D R j).card ≤ shallow G col D S i (j+1) := by
  subst R
  let W := poor G D (roots G col i S) j
  have ex (v : Fin n) (hv : v ∈ W) : ∃ w ∈ S, G.Adj v w := (root_mem (mem_filter.mp hv).1).2.2
  let f (v : Fin n) := if h : v ∈ W then (ex v h).choose else v
  have spec (v) (hv : v ∈ W) : f v ∈ S ∧ G.Adj v (f v) := by
    simp only [f,dif_pos hv]
    exact (ex v hv).choose_spec
  apply card_le_card_of_injOn (s:=W) f
  · intro v hv
    obtain ⟨ws,e⟩ := spec v hv
    refine mem_filter.mpr ⟨ws,fun he => col.valid e
      ((root_mem (mem_filter.mp hv).1).2.1.trans he.symm),?_⟩
    intro deep
    have sub : {f v} ⊆ inner G (depths G D j) := singleton_subset_iff.mpr deep
    exact (mem_filter.mp hv).2 (halo_sub reg sub (halo_adj (mem_singleton_self _) e.symm))
  · intro v hv w hw eq
    obtain ⟨s,e⟩ := spec v hv
    have t := (spec w hw).2
    rw [← eq] at t
    exact a.indep e.symm t.symm (fun b => (root_mem (mem_filter.mp hv).1).1 (b.mp s))
      (fun b => (root_mem (mem_filter.mp hw).1).1 (b.mp s))
end Canopy
end

-- Retain
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k d j : ℕ} {G : SimpleGraph (Fin n)} {D S T R L K A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma fewStarts (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (eq : R = roots G col i S) (el : L = (D ∩ T) \ R)
    (two : ∀ v ∈ D, 2 ≤ (nbr G D v).card) (off : Disjoint T S) :
    cross G (R ∩ D) L ≤ cross G R T ∧
    cross G R T ≤ cross G (R ∩ D) L + (poor G D R 0).card + (poor G D R 1).card := by
  refine ⟨crossSub G inter_subset_left (by rw [el];exact sdiff_subset.trans inter_subset_right),?_⟩
  have int : R ∩ D = R.filter (· ∈ D) := by ext; simp
  rw [int]
  unfold cross poor
  rw [sum_filter,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have free := rootFree (G:=G) (col:=col) (i:=i) (R:=R)
    (fun v hv => (root_mem (eq ▸ hv : v ∈ roots G col i S)).2.1) hx
  have inc : nbr G T x ⊆ nbr G L x ∪ nbr G Dᶜ x := by
    intro y hy
    obtain ⟨yt,e⟩ := mem_filter.mp hy
    by_cases h : y ∈ D
    · rw [el]
      exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,yt⟩,free y e⟩,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr h,e⟩)
  have := (card_le_card inc).trans (card_union_le _ _)
  have := degreeSplit reg D x
  have := forward reg eq off x hx
  rw [depths,depths,depths]
  by_cases dx : x ∈ D
  · have := two x dx
    by_cases nx : x ∈ inner G D
    · have := (mem_filter.mp nx).2
      simp only [dx,nx,not_true_eq_false,if_true,if_false]
      omega
    simp only [dx,nx,not_true_eq_false,not_false_eq_true,if_true,if_false]
    omega
  have nx : x ∉ inner G D := fun h => dx (mem_filter.mp h).1
  simp only [dx,nx,not_false_eq_true,if_true,if_false]
  omega
lemma trim18 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (el : L = (D ∩ T) \ R) (ek : K = doubleRoot G (R ∩ D) L) (ea : A = L ∪ K)
    (sub : R ⊆ T) :
    A ⊆ D ∩ T ∧ inward G D A + K.card ≤ cross G (R ∩ D) L + cross G (T \ R) Tᶜ := by
  have kr : K ⊆ R ∩ D := by rw [ek]; exact filter_subset _ _
  have lt : L ⊆ T \ R := by
    rw [el]; exact sdiff_subset_sdiff inter_subset_right Subset.rfl
  have subA : A ⊆ D ∩ T := by rw [ea,el]; exact union_subset sdiff_subset (kr.trans (inter_subset_inter sub Subset.rfl |>.trans (by rw [inter_comm])))
  have dj : Disjoint L K := by
    rw [el]; exact Disjoint.mono Subset.rfl (kr.trans inter_subset_left) disjoint_sdiff_self_left
  have twice : cross G K L = 2*K.card := by
    unfold cross
    rw [sum_const_nat (m:=2) (fun x hx => (mem_filter.mp (ek ▸ hx : x ∈ doubleRoot G (R ∩ D) L)).2),mul_comm]
  have low : cross G L L + 4*K.card ≤ darts G A := by
    rw [ea]
    change _ ≤ cross G (L ∪ K) (L ∪ K)
    rw [splitCross _ _ dj,swapCross G (L ∪ K) L,swapCross G (L ∪ K) K,
      splitCross G L dj,splitCross G K dj,swapCross G L K,twice]
    omega
  have ld : cross G L D ≤ cross G L L + cross G (R ∩ D) L + cross G (T \ R) Tᶜ := by
    rw [swapCross G (R ∩ D) L,add_assoc]
    refine le_trans (b:=cross G L L + (cross G L (R ∩ D) + cross G L Tᶜ)) ?_
      (Nat.add_le_add_left (Nat.add_le_add_left (crossSub G lt Subset.rfl) _) _)
    unfold cross
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have a : nbr G D x ⊆ nbr G L x ∪ (nbr G (R ∩ D) x ∪ nbr G Tᶜ x) := by
      intro y hy
      obtain ⟨yd,e⟩ := mem_filter.mp hy
      by_cases r : y ∈ R
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨r,yd⟩,e⟩))
      by_cases t : y ∈ T
      · rw [el]
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨yd,t⟩,r⟩,e⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr t,e⟩))
    exact (card_le_card a).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  have kd : cross G K D ≤ 3*K.card :=
    (crossSub G Subset.rfl (subset_univ D)).trans (by simp [cross,degree reg,mul_comm])
  have eq := inward_eq (H:=G) (subA.trans inter_subset_left)
  have u : cross G A D = cross G L D + cross G K D := by
    rw [ea,swapCross,splitCross _ _ dj,swapCross _ D L,swapCross _ D K]
  exact ⟨subA,by omega⟩
end Canopy
end

-- Collect
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k d j : ℕ} {G : SimpleGraph (Fin n)} {D S T R L K A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma kept (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (lt : L ⊆ T) (ek : K = doubleRoot G R L)
    (eq : R ⊆ roots G col i S) (off : Disjoint T S) :
    2*K.card ≤ cross G R L ∧ cross G R L ≤ R.card + K.card := by
  have cnt : K.card = ∑ x ∈ R, if (nbr G L x).card = 2 then 1 else 0 := by
    rw [ek,doubleRoot,card_filter]
  rw [cnt,mul_sum]
  constructor
  · apply sum_le_sum
    intro x _
    split <;> omega
  · have one : (∑ _x ∈ R, (1:ℕ)) = R.card := by simp
    rw [← one,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have := (card_le_card (filter_subset_filter (G.Adj x) lt)).trans
      (forward reg (col:=col) (i:=i) rfl off x (eq hx))
    change (nbr G L x).card ≤ 2 at this
    split <;> omega
lemma rootsCross (sub : R ⊆ roots G col i S) (eq : L = T \ R) :
    cross G R L = cross G R T := by
  refine sum_congr rfl fun v hv => congrArg card ?_
  have free := rootFree (G:=G) (col:=col) (i:=i) (R:=R)
    (fun v hv => (root_mem (sub hv)).2.1) hv
  ext u
  by_cases a : G.Adj v u
  · simp [eq,nbr,a,free u a]
  · simp [eq,nbr,a]
def localRoots (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (i : Fin 2)
    (D S : Finset (Fin n)) := roots G col i S ∩ D
def core18 (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (i : Fin 2)
    (D S T : Finset (Fin n)) :=
  let L := middle G col i D S T
  L ∪ doubleRoot G (localRoots G col i D S) L
lemma middleEq (h : R = localRoots G col i D S) :
    middle G col i D S T = (D ∩ T) \ R := by
  ext; simp [middle,h,localRoots]; tauto
end Canopy
end

-- First
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k d j : ℕ} {G : SimpleGraph (Fin n)} {D S T R L K A J X Q : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma firstCount (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (b : Shore G col D S J i k d)
    (eq : Q = roots G col i S) (r : R = Q ∩ D) (lt : L ⊆ J) (xs : X ⊆ L)
    (parent : ∀ v ∈ X, ∃ u ∈ R, G.Adj v u) (lim : ∀ v ∈ X, (nbr G Dᶜ v).card ≤ 1) :
    cross G X Dᶜ + (poor G D Q 0).card ≤ (poor G D Q 2).card + (doubleRoot G R L).card := by
  let W := (poor G D Q 2) ∩ D
  let Y := X.filter fun v => (nbr G Dᶜ v).card = 1
  have wr : W ⊆ R := by rw [r];exact inter_subset_inter (filter_subset _ _) Subset.rfl
  have inc : Y ⊆ W.biUnion (nbr G L) := by
    intro v hv
    obtain ⟨m,e⟩ := mem_filter.mp hv
    obtain ⟨u,ur,adj⟩ := parent v m
    obtain ⟨uq,ud⟩ := mem_inter.mp (r ▸ ur : u ∈ Q ∩ D)
    have low : u ∉ depths G D 2 := by
      intro hi
      have t : v ∈ inner G D := depthStep (i:=1) reg hi adj.symm
      have := (mem_filter.mp t).2
      have := degreeSplit reg D v
      omega
    exact mem_biUnion.mpr ⟨u,mem_inter.mpr ⟨mem_filter.mpr ⟨uq,low⟩,ud⟩,
      mem_filter.mpr ⟨xs m,adj.symm⟩⟩
  have h : cross G X Dᶜ = Y.card := by
    unfold Y cross
    rw [card_filter]
    refine sum_congr rfl fun v hv => ?_
    have := lim v hv
    split <;> omega
  have w : Y.card ≤ cross G W L := (card_le_card inc).trans card_biUnion_le
  have sub : W ⊆ roots G col i S := by rw [← eq];exact wr.trans (by rw [r];exact inter_subset_left)
  have := (kept reg lt rfl sub b.off).2
  have hK : (doubleRoot G W L).card ≤ (doubleRoot G R L).card :=
    card_le_card (filter_subset_filter _ wr)
  have wo : Disjoint W (poor G D Q 0) := by
    exact disjoint_left.mpr fun _ m p => (mem_filter.mp p).2 (mem_inter.mp m).2
  have cat : W ∪ poor G D Q 0 ⊆ poor G D Q 2 := by
    apply union_subset inter_subset_left
    apply show poor G D Q 0 ⊆ poor G D Q 2 from by
      intro v hv
      obtain ⟨m,o⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨m,fun t => o ((depth_bounds reg D 2).1 t)⟩
  have := card_le_card cat
  rw [card_union_of_disjoint wo] at this
  omega
end Canopy
end

-- Partners
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
section
variable {V : Type} {G : SimpleGraph V} {T : Finset V} {u v x : V} {p : List V}
lemma triple (hp : p ∈ routes G T 3 u u) :
    ∃ a b c, p = [u,a,b,c] ∧ a ∈ T ∧ b ∈ T ∧ c ∈ T ∧
      G.Adj u a ∧ G.Adj a b ∧ G.Adj b c ∧ b ≠ u ∧ c ≠ a := by
  obtain ⟨a,h,e⟩ := mem_biUnion.mp hp
  obtain ⟨p,pp,rfl⟩ := mem_image.mp e
  obtain ⟨b,t,e⟩ := mem_biUnion.mp pp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp e
  obtain ⟨c,r,e⟩ := mem_biUnion.mp hq
  obtain ⟨z,hz,rfl⟩ := mem_image.mp e
  obtain ⟨_,ha⟩ := mem_erase.mp h
  obtain ⟨bu,hb⟩ := mem_erase.mp t
  obtain ⟨ca,hc⟩ := mem_erase.mp r
  obtain ⟨at',ua⟩ := mem_filter.mp ha
  obtain ⟨bt,ab⟩ := mem_filter.mp hb
  obtain ⟨ct,bc⟩ := mem_filter.mp hc
  rw [show z = [c] from mem_singleton.mp hz]
  exact ⟨a,b,c,rfl,at',bt,ct,ua,ab,bc,bu,ca⟩
lemma prepend {j : ℕ} (a : G.Adj u v) (t : v ∈ T) (ne : v ≠ x)
    (member : p ∈ routes G T j u v) : u::p ∈ routes G T (j+1) x u :=
  mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨t,a⟩⟩,mem_image.mpr ⟨p,member,rfl⟩⟩
lemma inStage {R : Finset V} {j : ℕ} : p ∈ stage G R T j ↔ ∃ y ∈ R, p ∈ routes G T (j+1) y y := mem_biUnion
end
def doubledAt (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) (p : List (Fin n)) :=
  ∃ q ∈ stage G R T 2, q ≠ p ∧ tip q = tip p
def doubles (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) :=
  (sites G R T 2).filter fun z => ((stage G R T 2).filter fun p => tip p = z).card = 2
end Canopy
end

-- Grow
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n j : ℕ} {G : SimpleGraph (Fin n)} {R T U : Finset (Fin n)}
    {p q : List (Fin n)} {x y z v : Fin n} [Nonempty (Fin n)]
section
variable {V : Type} [Nonempty V] {G : SimpleGraph V} {T : Finset V} {x y v : V} {p : List V}
lemma extendWord (h : p ∈ routes G T (j+1) x y) (vt : v ∈ T)
    (e : G.Adj (tip p) v) (ok : ∀ q ∈ routes G T j x y, q ++ [tip p] = p → tip q ≠ v) :
    p ++ [v] ∈ routes G T (j+2) x y := by
  induction j generalizing p x y with
  | zero =>
    obtain ⟨z,m,g⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp g
    rw [show w = [z] from mem_singleton.mp hw] at e ok ⊢
    have ne : y ≠ v := ok [y] (mem_singleton_self _) rfl
    exact mem_biUnion.mpr ⟨z,m,mem_image.mpr
      ⟨[z,v],prepend e vt ne.symm (mem_singleton_self _),rfl⟩⟩
  | succ j ih =>
    obtain ⟨z,m,g⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp g
    obtain ⟨u,rfl⟩ := starts hw
    have eq : tip (y::z::u) = tip (z::u) := by simp [tip,List.getLast?_cons_cons]
    rw [eq] at e ok
    refine mem_biUnion.mpr ⟨z,m,mem_image.mpr ⟨_,ih hw e ?_,rfl⟩⟩
    intro w wh last
    have a := ok (y::w) (mem_biUnion.mpr ⟨z,m,mem_image.mpr ⟨w,wh,rfl⟩⟩)
      (by rw [List.cons_append,last])
    obtain ⟨_,rfl⟩ := starts wh
    simpa only [tip,List.getLast?_cons_cons] using a
end
def wordsAt (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) (j : ℕ) (v : Fin n) :=
  (stage G R T j).filter (fun p => tip p = v)
lemma grow (vt : v ∈ T) (off : v ∉ sites G R T j) :
    ∑ z ∈ nbr G U v, (wordsAt G R T (j+1) z).card ≤ (wordsAt G R T (j+2) v).card := by
  let W := (stage G R T (j+1)).filter (fun w => tip w ∈ nbr G U v)
  have inc : ∀ w ∈ W, tip w ∈ nbr G U v := fun _ h => (mem_filter.mp h).2
  have cnt : ∑ z ∈ nbr G U v, (wordsAt G R T (j+1) z).card = W.card := by
    have e := sum_fiberwise_of_maps_to inc (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one] at e
    rw [← e]
    apply sum_congr rfl
    intro z hz
    congr 1
    ext p
    simp only [W,wordsAt,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [cnt]
  refine card_le_card_of_injOn (fun p => p ++ [v]) ?_
    (fun p _ q _ e => List.append_cancel_right e)
  intro p hp
  obtain ⟨a,t⟩ := mem_filter.mp hp
  obtain ⟨y,yr,g⟩ := inStage.mp a
  refine mem_filter.mpr ⟨inStage.mpr ⟨y,yr,extendWord g vt (mem_filter.mp t).2.symm ?_⟩,?_⟩
  · intro q hq _ he
    exact off (mem_image.mpr ⟨q,inStage.mpr ⟨y,yr,hq⟩,he⟩)
  · simp [tip]
end Canopy
end

-- Degree18
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
omit [NeZero (2*k)] in
lemma hasWord (h : v ∈ sites G R T j) : 1 ≤ (wordsAt G R T j v).card := by
  obtain ⟨p,hp,e⟩ := mem_image.mp h
  exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,e⟩⟩
omit [NeZero (2*k)] [Nonempty (Fin n)] in
lemma pool5 {V : Type} {G : SimpleGraph V} {R T : Finset V} {p : List V} (h : p ∈ stage G R T 4) : p ∈ pool G R T 5 := mem_biUnion.mpr ⟨4,mem_range.mpr (by decide),h⟩
end Canopy
end

-- Counts
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
omit [NeZero (2*k)] [Nonempty (Fin n)] in
lemma totalSide (G : SimpleGraph (Fin n)) (Y W : Finset (Fin n)) (m : ℕ)
    (fn : Fin n → ℕ) (cap : ∀ v ∈ W, ∑ z ∈ nbr G Y v, fn z ≤ m) :
    ∑ y ∈ Y, (nbr G W y).card * fn y ≤ W.card*m := by
  have t := sum_le_card_nsmul W _ m cap
  simp only [nbr,sum_filter,smul_eq_mul] at t
  rw [sum_comm] at t
  refine le_trans (le_of_eq ?_) t
  apply sum_congr rfl
  intro y _
  rw [← smul_eq_mul,← sum_const]
  unfold nbr; rw [sum_filter]; exact sum_congr rfl fun x _ => by rw [adj_comm]
omit [NeZero (2*k)] [Nonempty (Fin n)] in
lemma colorSides (col : G.Coloring (Fin 2)) (i : Fin 2)
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ev : V = B.filter fun x => col x ≠ i) (ew : W = B.filter fun x => col x = i) :
    V.card + W.card = B.card ∧
    cross G V Bᶜ + cross G W Bᶜ = boundary G B ∧
    2*cross G V Bᶜ + 3*W.card = 3*V.card + boundary G B := by
  have dj : Disjoint V W := by
    rw [ev,ew]
    exact disjoint_left.mpr fun _ h e => (mem_filter.mp h).2 (mem_filter.mp e).2
  have all : V ∪ W = B := by rw [ev,ew];ext;simp;tauto
  have bd : cross G V Bᶜ + cross G W Bᶜ = boundary G B := by
    rw [← splitLeft _ _ dj,all,← outsideEdges]
  have s (P : Finset (Fin n)) : cross G P B + cross G P Bᶜ = 3*P.card := by
    rw [← splitCross _ _ disjoint_compl_right,union_compl]
    simp [cross,degree reg,mul_comm]
  have vl : cross G V B = cross G V W := by
    refine sum_congr rfl fun x hx => congrArg card ?_
    have ne := (mem_filter.mp (ev ▸ hx : x ∈ B.filter fun z => col z ≠ i)).2
    ext y
    simp only [ew,nbr,mem_filter]
    refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    have := col.valid h.2
    omega
  have wl : cross G W B = cross G W V := by
    refine sum_congr rfl fun x hx => congrArg card ?_
    have eq := (mem_filter.mp (ew ▸ hx : x ∈ B.filter fun z => col z = i)).2
    ext y
    simp only [ev,nbr,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,fun e => col.valid h.2 (eq.trans e.symm)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have sv := s V
  have sw := s W
  rw [vl,swapCross] at sv
  rw [wl] at sw
  exact ⟨by rw [← card_union_of_disjoint dj,all],bd,by omega⟩
end Canopy
end

-- Frontier
noncomputable section
namespace Canopy
open SimpleGraph Finset Classical Grove
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
def flag (H : Finset (Fin n)) (v : Fin n) : ℕ := if v ∈ H then 1 else 0
omit [NeZero (2*k)] [Nonempty (Fin n)] in
lemma sumFlag (s : H ⊆ Z) : ∑ v ∈ Z, flag H v = H.card := by
  simp [flag,inter_eq_right.mpr s]
end Canopy
end

-- Jump18
namespace Canopy
open Grove Finset
variable {c f t a b u v w l h j U C : ℕ}
def series (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => series a b n + term a b n
lemma seriesSum (a b n : ℕ) : series a b n = ∑ i ∈ range n, term a b i := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series,ih,sum_range_succ]
def jumps (j cap budget h : ℕ) : ℕ → List ℕ → Bool
  | v, [] => decide (h < v)
  | v, u::r =>
    let w := min cap (budget-v)
    decide (w < v) &&
    decide ((u-1)*(3*v-w) < 2*series (3*(v-w)) (3*v-w) (j+1)) &&
    jumps j cap budget h u r
lemma jumps.sound {cap budget : ℕ} {r : List ℕ} (ok : jumps j cap budget h v r = true)
    (lo : v ≤ U) (cut : C ≤ cap) (all : C+U ≤ budget)
    (dens : ∀ v w : ℕ, w < v → v ≤ U → C ≤ w →
      total (3*(v-w)) (3*v-w) j ≤ U*(3*v-w)) : h < U := by
  induction r generalizing v with
  | nil => simp only [jumps,decide_eq_true_eq] at ok;omega
  | cons u r ih =>
    simp only [jumps,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨den,step⟩,next⟩ := ok
    apply ih next
    have m := dens _ _ den lo (by omega)
    rw [seriesSum] at step
    unfold total at m
    by_contra! h
    exact (not_le_of_gt step) (m.trans (Nat.mul_le_mul_right _ (by omega)))
end Canopy

-- Saturate16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D : Finset (Fin n)} {x : Fin n}
def closed16 (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) : Prop :=
  ∀ x, 2 ≤ (nbr G D x).card → x ∈ D
def sat (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  univ.filter (fun x => ∀ D, A ⊆ D → closed16 G D → x ∈ D)
lemma subSat : A ⊆ sat G A :=
  fun _ m => mem_filter.mpr ⟨mem_univ _, fun _ sub _ => sub m⟩
lemma satLeast (h : A ⊆ D) (c : closed16 G D) : sat G A ⊆ D :=
  fun _ m => (mem_filter.mp m).2 D h c
lemma satClosed : closed16 G (sat G A) := by
  intro x two
  refine mem_filter.mpr ⟨mem_univ _,fun D sub cl => cl x (two.trans ?_)⟩
  exact card_le_card (filter_subset_filter _ (satLeast sub cl))
lemma satMono (h : A ⊆ D) : sat G A ⊆ sat G D :=
  satLeast (h.trans subSat) satClosed
lemma satFix (cl : closed16 G D) : sat G D = D := Subset.antisymm (satLeast Subset.rfl cl) subSat
lemma gained (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (out : x ∉ A) (two : 2 ≤ (nbr G A x).card) :
    boundary G (insert x A) + 1 ≤ boundary G A := by
  have ins : x ∈ insert x A := mem_insert_self _ _
  have rm := erase_darts G ins
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de,erase_insert out] at rm
  have : 2 ≤ (nbr G (insert x A) x).card :=
    two.trans (card_le_card (filter_subset_filter _ (subset_insert _ _)))
  have := boundary_eq reg A
  have := boundary_eq reg (insert x A)
  have := card_insert_of_notMem out
  omega
theorem satCost (reg : ∀ v, (G.neighborSet v).ncard = 3) (A : Finset (Fin n)) :
    boundary G (sat G A) + (sat G A).card ≤ boundary G A + A.card := by
  by_cases cl : closed16 G A
  · rw [satFix cl]
  unfold closed16 at cl
  push Not at cl
  obtain ⟨x,t,h⟩ := cl
  have z := gained reg h t
  have m : x ∈ sat G A :=
    satClosed x (t.trans (card_le_card (filter_subset_filter _ subSat)))
  have eq : sat G (insert x A) = sat G A :=
    Subset.antisymm (satLeast (insert_subset m subSat) satClosed) (satMono (subset_insert _ _))
  have card := card_insert_of_notMem h
  have ih := satCost reg (insert x A)
  rw [eq] at ih
  omega
termination_by n - A.card
decreasing_by
  have := card_le_univ (insert x A)
  rw [Fintype.card_fin] at this
  omega
lemma satDegree (high : ∀ x ∈ A, 2 ≤ (nbr G A x).card) :
    ∀ x ∈ sat G A, 2 ≤ (nbr G (sat G A) x).card := by
  intro x m
  by_contra! h
  have off : x ∉ A := fun a => h.not_ge ((high x a).trans
    (card_le_card (filter_subset_filter _ subSat)))
  have sub : A ⊆ (sat G A).erase x := fun y yA =>
    mem_erase.mpr ⟨by rintro rfl; contradiction, subSat yA⟩
  have cl : closed16 G ((sat G A).erase x) := by
    intro w t
    have z := t.trans (card_le_card (filter_subset_filter _ (erase_subset _ _)))
    exact mem_erase.mpr ⟨fun e => h.not_ge (e ▸ z),satClosed w z⟩
  exact notMem_erase _ _ (satLeast sub cl m)
end Alpine
end

-- Eligible16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n k i : ℕ} {G : SimpleGraph (Fin n)} {A D S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
def level (k : ℕ) :=
  if k < 100 then ([0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 9, 10, 11, 11, 12, 13, 14, 15, 16, 16, 17, 17, 18, 18, 19, 19, 20, 20, 21, 21, 22, 22, 24, 24, 24, 24, 24, 24, 24, 26, 26, 35, 36, 37, 37, 37, 38, 38, 39, 39, 40, 40, 40, 41, 41, 41, 42, 42, 42, 43, 43, 43, 44, 44, 46, 49, 49, 50, 51, 51, 51, 51, 51, 51, 52, 52, 52, 54, 54, 54, 55, 55, 55, 55, 55, 57, 57, 57, 57, 57] : List ℕ)[k]?.getD 0 else 4*k/5-5
lemma depthLarger (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sub : A ⊆ D) (i : ℕ) : depths G A i ⊆ depths G D i := by
  induction i with
  | zero => exact sub
  | succ i ih =>
    intro x h
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨ih m,le_antisymm (smallNbr reg _ _)
      (e ▸ card_le_card (filter_subset_filter _ ih))⟩
def noFour16 (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (S : Finset (Fin n)) :=
  ∀ c (f : Fin 5 ↪ Fin n), f 0 ∈ roots G col c S → f 4 ∈ roots G col c S →
    (∀ i, f i ∉ S) → (∀ i j, i.val+1=j.val → G.Adj (f i) (f j)) → False
def plain (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D S : Finset (Fin n)) (k : ℕ) :=
  S ⊆ depths G D (level k) ∨
    (k ≤ 9 ∧ S ⊆ depths G D 1 ∧ ∀ c, Canopy.shallow G col D S c 2 ≤ 2) ∨
    (10 ≤ k ∧ k ≤ 11 ∧ S ⊆ depths G D 2 ∧ (S \ depths G D 3).card ≤ 2 ∧
      (noFour16 G col S ∨
        (k = 10 ∧ ∀ x ∈ S, ∀ y, G.Adj x y → 2 ≤ (nbr G (inner G D) y).card)))
def bandDepth (k j : ℕ) (extra : Bool) :=
  if k = 8 then min j 2 else if k = 9 then min j 3 else
  if k ≤ 11 then (if extra then (if j = 0 then 2 else min j 9) else min (j+1) 5)
  else if k ≤ 13 then min (j+3) 8 else min (j+4) 9
def centered (G : SimpleGraph (Fin n)) (D : Finset (Fin n))
    (k : ℕ) (f : Fin (2*k) ↪ Fin n) :=
  k ≤ 15 ∧ ∃ (a : Fin (2*k)) (b : Bool), ∀ i : Fin (2*k),
    let j := (i.val-a.val)+(a.val-i.val)
    f i ∈ depths G D (bandDepth k (min j (2*k-j)) b)
def candidate (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2)) (D : Finset (Fin n))
    (k : ℕ) :=
  8 ≤ k ∧ ∃ f : Fin (2*k) ↪ Fin n,
    (∀ i j, (i.val + 1 = j.val ∨ i.val + 1 = 2*k ∧ j.val = 0) → G.Adj (f i) (f j)) ∧
    (plain G col D (univ.image f) k ∨ centered G D k f)
lemma candMono (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sub : A ⊆ D) (h : candidate G col A k) : candidate G col D k := by
  obtain ⟨lo,f,cyc,test⟩ := h
  refine ⟨lo,f,cyc,?_⟩
  have dep := depthLarger reg sub
  rcases test with (r|⟨u,d,e⟩|⟨u,v,d,e,p⟩)|⟨u,a,b,d⟩
  · exact .inl (.inl (r.trans (dep _)))
  · refine .inl (.inr (.inl ⟨u,d.trans (dep _),fun c => ?_⟩))
    apply le_trans _ (e c)
    apply card_le_card
    intro x hx
    obtain ⟨m,q,y⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨m,q,fun z => y (dep _ z)⟩
  · refine .inl (.inr (.inr ⟨u,v,d.trans (dep _),le_trans (card_le_card ?_) e,?_⟩))
    · exact sdiff_subset_sdiff Subset.rfl (dep 3)
    refine p.imp_right fun h => ⟨h.1,?_⟩
    exact fun x m y adj => (h.2 x m y adj).trans (card_le_card (filter_subset_filter _ (dep 1)))
  exact .inr ⟨u,a,b,fun i => dep _ (d i)⟩
end Alpine
end

-- Rank16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n k m : ℕ} {G : SimpleGraph (Fin n)} {A D U V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
private lemma existsRank_Rank16 (col : G.Coloring (Fin 2)) (D : Finset (Fin n)) :
    ∃ k, candidate G col D k ∨ k = n+19 := ⟨_,.inr rfl⟩
def rank16 (col : G.Coloring (Fin 2)) (D : Finset (Fin n)) :=
  Nat.find (existsRank_Rank16 col D)
lemma rankSpec (col : G.Coloring (Fin 2)) (D : Finset (Fin n)) :
    candidate G col D (rank16 col D) ∨ rank16 col D = n+19 :=
  Nat.find_spec (existsRank_Rank16 col D)
lemma rankMin (c : candidate G col D k) : rank16 col D ≤ k :=
  Nat.find_min' (existsRank_Rank16 col D) (.inl c)
lemma rankLow (col : G.Coloring (Fin 2)) (D : Finset (Fin n)) : 8 ≤ rank16 col D := by
  rcases rankSpec col D with c|e
  · exact c.1
  omega
lemma rankAnti (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (col : G.Coloring (Fin 2)) (inc : A ⊆ D) : rank16 col D ≤ rank16 col A := by
  rcases rankSpec col A with c|e
  · exact rankMin (candMono reg inc c)
  rw [e]
  exact Nat.find_min' (existsRank_Rank16 col D) (.inr rfl)
lemma rankSat (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (col : G.Coloring (Fin 2)) (inc : V ⊆ sat G U) :
    rank16 col (sat G U) ≤ rank16 col (sat G V) :=
  rankAnti reg col (satLeast inc satClosed)
lemma levelMono : Monotone level := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases sm : i < 100
  · have grid : ∀ j : Fin 100, level j.val ≤ level (j.val+1) := by decide
    exact grid ⟨i,sm⟩
  rw [level,if_neg sm,level,if_neg (by omega)]
  omega
lemma rankRegular (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (le : m ≤ 2*k) (c : ringIn G (depths G D (level k)) m) :
    rank16 col D ≤ k := by
  obtain ⟨j,e⟩ := evenRing col c
  have large : 8 ≤ j := by
    by_contra! h
    exact no _ _ (by omega) c
  have small : j ≤ k := by omega
  rw [show m = 2*j by omega] at c
  obtain ⟨_,f,mem,cyc⟩ := c
  refine le_trans (rankMin ⟨large,f,cyc,.inl (.inl ?_)⟩) small
  intro x hx
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  exact depth_mono reg D (levelMono small) (mem a)
lemma rankMarked (col : G.Coloring (Fin 2)) (no : long G 7)
    (h : sheltered G D 9) : rank16 col D ≤ 9 := by
  obtain ⟨B,sub,marksB,l,hi,⟨j,eq⟩,cy⟩ := h
  have large : 8 ≤ j := by
    by_contra! small
    exact no _ _ (by omega) cy
  rw [show l = 2*j by omega] at cy
  obtain ⟨_,f,mem,adj⟩ := cy
  have inside : univ.image f ⊆ B := by
    intro x h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact mem a
  refine le_trans (rankMin ⟨large,f,adj,.inl (.inr (.inl ⟨by omega,inside.trans sub,?_⟩))⟩)
    (by omega)
  intro c
  refine le_trans (card_le_card ?_) marksB
  intro x h
  obtain ⟨m,_,off⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨inside m,fun e => off (mem_filter.mpr ⟨sub (inside m),e⟩)⟩
end Alpine
end

-- Anchor16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Direct20
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
set_option maxHeartbeats 1400000 in
lemma spare16 (lo : 14 ≤ k) : level (k/2+1)+1 ≤ level k := by
  by_cases h : k < 100
  · have all : ∀ i : Fin 100, 14 ≤ i.val → level (i.val/2+1)+1 ≤ level i.val := by decide
    exact all ⟨k,h⟩ lo
  by_cases b : k/2+1 < 100
  · have := levelMono (show k/2+1 ≤ 99 by omega)
    rw [show level 99 = 57 by decide] at this
    conv_rhs => rw [level,if_neg h]
    omega
  unfold level; split_ifs; omega
private lemma haloDepth16_Anchor16 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {f : Fin (2*k) ↪ Fin n}
    (h : plain G col D (univ.image f) k ∨ centered G D k f)
    (lo : 14 ≤ k) : halo G (univ.image f) ⊆ depths G D (level (k/2+1)) := by
  apply halo_sub reg
  rcases h with (a|⟨a,_⟩|⟨_,a,_⟩)|⟨hi,a,b,d⟩
  · exact a.trans (depth_mono reg D (spare16 lo))
  · omega
  · omega
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  change f i ∈ depths G D (level (k/2+1)+1)
  refine depth_mono reg D ?_ (d i)
  have := levelMono (show k/2+1 ≤ 8 by omega)
  rw [show level 8 = 2 by decide] at this
  unfold bandDepth
  split_ifs <;> omega
def ordinary16 (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (k : ℕ) :=
  ∃ f : Fin (2*k) ↪ Fin n,
    (∀ i j, (i.val+1=j.val ∨ i.val+1=2*k ∧ j.val=0) → G.Adj (f i) (f j)) ∧
    univ.image f ⊆ depths G D (level k)
theorem anchor16 (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (h : candidate G col D k) (eq : rank16 col D = k) :
    ∃ S, Anchored G S k ∧ ∃ f : Fin (2*k) ↪ Fin n, S = univ.image f ∧
      (∀ i j, (i.val+1=j.val ∨ i.val+1=2*k ∧ j.val=0) → G.Adj (f i) (f j)) ∧
      (plain G col D S k ∨ centered G D k f) ∧
      (ordinary16 G D k → S ⊆ depths G D (level k)) := by
  have choose : ∃ f : Fin (2*k) ↪ Fin n,
      (∀ i j, (i.val+1=j.val ∨ i.val+1=2*k ∧ j.val=0) → G.Adj (f i) (f j)) ∧
      (plain G col D (univ.image f) k ∨ centered G D k f) ∧
      (ordinary16 G D k → univ.image f ⊆ depths G D (level k)) := by
    by_cases pick : ordinary16 G D k
    · obtain ⟨f,adj,depth⟩ := pick
      exact ⟨f,adj,.inl (.inl depth),fun _ => depth⟩
    obtain ⟨f,adj,kind⟩ := h.2
    exact ⟨f,adj,kind,fun p => (pick p).elim⟩
  have lo := h.1
  obtain ⟨f,adj,kind,pref⟩ := choose
  have nz : NeZero (2*k) := ⟨by omega⟩
  have cyc (i) := adj i (i+1) (Grove.next (by omega) i)
  have near (m) (ring : ringIn G (halo G (univ.image f)) m) : 2*k/2+3 ≤ m := by
    by_contra! lt
    obtain ⟨j,e⟩ := evenRing col ring
    have big : 14 ≤ k := by
      by_contra! sm
      exact no _ _ (by omega : m ≤ 2*7) ring
    have dep := haloDepth16_Anchor16 reg kind big
    have := rankRegular col reg no (by omega : m ≤ 2*(k/2+1)) (ring_mono dep ring)
    omega
  obtain ⟨out,ind⟩ := Grove.clean (by omega) reg cyc near rfl
  refine ⟨_,⟨?_,⟨nz,f,rfl,cyc⟩,out,ind⟩,f,rfl,adj,kind,pref⟩
  rw [card_image_of_injective _ f.injective]
  simp
end Alpine
end

-- Risk16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n k j d : ℕ} {G : SimpleGraph (Fin n)} {D S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
private lemma shallowZero_Risk16 (col : G.Coloring (Fin 2)) (i : Fin 2)
    (sub : S ⊆ depths G D d) : Canopy.shallow G col D S i d = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x h
  obtain ⟨m,_,out⟩ := mem_filter.mp h
  exact out (sub m)
private lemma bandLow_Risk16 (b : Bool) :
    min j 2 ≤ bandDepth k j b ∧ (12 ≤ k → 2 ≤ bandDepth k j b) := by
  unfold bandDepth
  split_ifs <;> omega
private lemma oneOffNat_Risk16 {x a b c m : ℕ} (xl : x < m) (al : a < m) (bl : b < m) (cl : c < m)
    (next : a+1 = b ∨ a+1 = m ∧ b = 0)
    (prev : c+1 = a ∨ c+1 = m ∧ a = 0)
    (near : min ((x-a)+(a-x)) (m-((x-a)+(a-x))) < 2) :
    x = a ∨ x = b ∨ x = c := by
  by_cases small : x ≤ a
  · rw [Nat.sub_eq_zero_of_le small,zero_add] at near
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : a ≤ x),add_zero] at near
  omega
private lemma oneOff_Risk16 [NeZero (2*k)] (lo : 8 ≤ k) (a x : Fin (2*k))
    (near : min ((x.val-a.val)+(a.val-x.val)) (2*k-((x.val-a.val)+(a.val-x.val))) < 2) :
    x = a ∨ x = a+1 ∨ x = a-1 := by
  have := Grove.next (by omega : 3 ≤ 2*k) a
  have prev := Grove.next (by omega : 3 ≤ 2*k) (a-1)
  rw [sub_add_cancel] at prev
  rw [Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  exact oneOffNat_Risk16 x.isLt a.isLt (a+1).isLt (a-1).isLt this prev near
private lemma centerRisk_Risk16 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {f : Fin (2*k) ↪ Fin n} (lo : 8 ≤ k)
    (adj : ∀ i j, (i.val+1=j.val ∨ i.val+1=2*k ∧ j.val=0) → G.Adj (f i) (f j))
    (c : centered G D k f) (i : Fin 2) :
    Canopy.shallow G col D (univ.image f) i 1 + Canopy.shallow G col D (univ.image f) i 2 ≤ 2 := by
  obtain ⟨_,a,b,depth⟩ := c
  have nz : NeZero (2*k) := ⟨by omega⟩
  have cyc (j) := adj j (j+1) (Grove.next (by omega) j)
  have miss (x : Fin (2*k)) (d : ℕ) (h : d ≤ 2) (off : f x ∉ depths G D d) :
      min ((x.val-a.val)+(a.val-x.val)) (2*k-((x.val-a.val)+(a.val-x.val))) < d := by
    by_contra! e
    exact off (depth_mono reg D ((le_min e h).trans (bandLow_Risk16 b).1) (depth x))
  let C := ({f a} : Finset (Fin n))
  let F := ({f (a+1),f (a-1)} : Finset (Fin n))
  have one : (univ.image f).filter (fun x => col x ≠ i ∧ x ∉ depths G D 1) ⊆ C := by
    intro x h
    obtain ⟨m,_,out⟩ := mem_filter.mp h
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    have := miss z 1 (by decide) out
    exact mem_singleton.mpr (congrArg f (show z = a by omega))
  have two {x} (m : x ∈ univ.image f) (out : x ∉ depths G D 2) :
      x = f a ∨ x ∈ F ∧ col x ≠ col (f a) := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp m
    rcases oneOff_Risk16 lo a z (miss z 2 le_rfl out) with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr ⟨mem_insert_self _ _,col.valid (cyc a).symm⟩
    · have step := cyc (a-1)
      rw [sub_add_cancel] at step
      exact .inr ⟨mem_insert_of_mem (mem_singleton_self _),col.valid step⟩
  by_cases same : col (f a) = i
  · have zero : Canopy.shallow G col D (univ.image f) i 1 = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_of_forall_notMem
      intro x h
      have ex : x = f a := mem_singleton.mp (one h)
      exact (mem_filter.mp h).2.1 (ex ▸ same)
    rw [zero,zero_add]
    refine le_trans (b:=F.card) (card_le_card ?_) ((card_insert_le _ _).trans (by simp))
    intro x h
    obtain ⟨m,diff,out⟩ := mem_filter.mp h
    exact ((two m out).resolve_left (fun e => diff (e ▸ same))).1
  have twoC : Canopy.shallow G col D (univ.image f) i 2 ≤ C.card := by
    apply card_le_card
    intro x h
    obtain ⟨m,diff,out⟩ := mem_filter.mp h
    rcases two m out with e|⟨_,ne⟩
    · exact mem_singleton.mpr e
    exact (ne (by omega)).elim
  exact (Nat.add_le_add (card_le_card one) twoC).trans (by simp [C])
theorem risk16 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (S : Finset (Fin n)) (k : ℕ) (lo : 8 ≤ k)
    (p : plain G col D S k ∨ ∃ f : Fin (2*k) ↪ Fin n, S = univ.image f ∧
      (∀ i j, (i.val+1=j.val ∨ i.val+1=2*k ∧ j.val=0) → G.Adj (f i) (f j)) ∧ centered G D k f)
    (i : Fin 2) :
    Canopy.shallow G col D S i 1 + Canopy.shallow G col D S i 2 ≤ 2 ∧
      (12 ≤ k → Canopy.shallow G col D S i 1 + Canopy.shallow G col D S i 2 = 0) := by
  have zero {A} (h : A ⊆ depths G D 2) :
      Canopy.shallow G col D A i 1 + Canopy.shallow G col D A i 2 = 0 := by
    rw [shallowZero_Risk16 col i (h.trans (depth_mono reg D (by decide : 1 ≤ 2))),shallowZero_Risk16 col i h]
  rcases p with (r|⟨l,m,e⟩|⟨_,_,m,_⟩)|⟨f,rfl,adj,c⟩
  · have z := zero (r.trans (depth_mono reg D ((by decide : 2 ≤ level 8).trans (levelMono lo))))
    exact ⟨by omega,fun _ => z⟩
  · rw [shallowZero_Risk16 col i m,zero_add]
    exact ⟨e i,by omega⟩
  · exact ⟨by rw [zero m];decide,fun _ => zero m⟩
  refine ⟨centerRisk_Risk16 col reg lo adj c i,fun hk => zero ?_⟩
  obtain ⟨_,a,b,m⟩ := c
  intro x h
  obtain ⟨z,_,rfl⟩ := mem_image.mp h
  exact depth_mono reg D ((bandLow_Risk16 b).2 hk) (m z)
end Alpine
end

-- Transfer16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D U V : Finset (Fin n)}
lemma splitCut (reg : ∀ v, (G.neighborSet v).ncard = 3) (sub : A ⊆ D) :
    boundary G A + boundary G (D \ A) = boundary G D + 2*cross G A (D \ A) := by
  have h := cut_identity reg sub
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at h
  exact h
lemma cutSubmod (reg : ∀ v, (G.neighborSet v).ncard = 3) (U V : Finset (Fin n)) :
    boundary G (U ∩ V) + boundary G (U ∪ V) ≤ boundary G U + boundary G V := by
  have l := splitCut reg (show U ∩ V ⊆ U from inter_subset_left)
  have r := splitCut reg (show V ⊆ U ∪ V from subset_union_right)
  have a : U \ (U ∩ V) = U \ V := by ext; simp
  have b : (U ∪ V) \ V = U \ V := by ext; simp;tauto
  rw [a] at l
  rw [b] at r
  have := crossSub G (show U ∩ V ⊆ V from inter_subset_right) (Subset.refl (U \ V))
  omega
theorem transfer (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (eq : D = sat G U) (sub : A ⊆ D) :
    boundary G (U \ A) + boundary G D + (A \ U).card ≤
    boundary G U + boundary G (D \ A) := by
  have ud : U ⊆ D := eq.symm ▸ subSat
  have c : closed16 G D := eq.symm ▸ satClosed
  have e : sat G (U ∪ (D \ A)) = D := by
    refine Subset.antisymm (satLeast (union_subset ud sdiff_subset) c) ?_
    exact fun x hx => satMono subset_union_left (show x ∈ sat G U from eq ▸ hx)
  have a : U ∩ (D \ A) = U \ A := by ext x; simp; specialize @ud x; tauto
  have b : D \ (U ∪ (D \ A)) = A \ U := by ext x; simp; specialize @sub x; tauto
  have len := card_sdiff_add_card_eq_card (union_subset ud (sdiff_subset (t:=A)))
  rw [b] at len
  have cap := satCost reg (U ∪ (D \ A))
  rw [e] at cap
  have h := cutSubmod reg U (D \ A)
  rw [a] at h
  omega
lemma deltaCut (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (eq : D = sat G U) (sub : A ⊆ D) :
    boundary G (U \ A) + cross G A Dᶜ + (A \ U).card ≤
      boundary G U + cross G A (D \ A) := by
  have := transfer reg eq sub
  have := splitCut reg sub
  have ex : boundary G A = cross G A (D \ A) + cross G A Dᶜ := by
    have e : Aᶜ = D \ A ∪ Dᶜ := by ext x; simp; specialize @sub x; tauto
    rw [outsideEdges,e,splitCross G A (disjoint_compl_right.mono_left sdiff_subset)]
  omega
end Alpine
end

-- Price16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {k j m b y : ℕ}
def low16 (m : ℕ) := if m < 660 then 45 else if m < 731 then 46 else 47
def base16 (m : ℕ) := max 59 (min (Nat.log 2 (m^28)-258) (price18 m))
def fee (k m b : ℕ) :=
  if k ≤ 8 then 42 else
  if k = 9 ∨ m < 760 then low16 m else
  if k = 10 then 53 else
  if k = 11 ∨ m < 1707 then 59 else
  if k ≤ 18 ∨ m < 7600 then max 59 (106-b) else max 106 (base16 m)
lemma lowRange (m : ℕ) : 45 ≤ low16 m ∧ low16 m ≤ 47 := by
  unfold low16;split_ifs <;> omega
set_option maxHeartbeats 1300000 in
lemma feeRank (le : k ≤ j) : fee k m b ≤ fee j m b := by
  have := lowRange m
  have inc : Monotone (fun i => fee i m b) := by
    apply monotone_nat_of_le_succ
    intro u
    change fee u m b ≤ fee (u+1) m b
    unfold fee
    by_cases h : u ≥ 19
    · simp [show ¬u ≤ 8 by omega,show ¬u+1 ≤ 8 by omega,show u ≠ 9 by omega,
        show u+1 ≠ 9 by omega,show u ≠ 10 by omega,show u+1 ≠ 10 by omega,
        show u ≠ 11 by omega,show u+1 ≠ 11 by omega,
        show ¬u ≤ 18 by omega,show ¬u+1 ≤ 18 by omega]
    have h : u ≤ 18 := by omega
    interval_cases u <;> norm_num <;> (try split_ifs) <;> omega
  exact inc le
lemma feeScore (two : y ≤ b) : fee k m b ≤ fee k m y := by
  unfold fee
  split_ifs <;> omega
lemma smallFee (h : m < 760) : fee k m b ≤ low16 m := by
  have := lowRange m
  unfold fee
  split_ifs <;> omega
lemma topFee : fee k m b ≤ max 106 (price18 m) := by
  have := lowRange m
  unfold fee base16
  split_ifs <;> omega
lemma halfFee (start : 165 ≤ m) : 2*fee k m b < m := by
  by_cases sm : m < 760
  · have := smallFee (k:=k) (b:=b) sm
    have := lowRange m
    omega
  have h := topFee (m:=m) (k:=k) (b:=b)
  let p := Nat.log 2 m
  have bot : 9 ≤ p := by
    have := Nat.log_mono_right (b:=2) (show 2^9 ≤ m by omega)
    rwa [Nat.log_pow (by decide)] at this
  have high := fee18_top (p:=p) (m:=m) (Nat.lt_pow_succ_log_self (by decide) _)
  have lin (l : ℕ) (hl : 9 ≤ l) : 56*l ≤ 2^l := by
    induction l,hl using Nat.le_induction with
    | base => decide
    | succ i ge ih => rw [pow_succ];omega
  have upper := (lin p bot).trans (Nat.pow_log_le_self _ (by omega : m ≠ 0))
  unfold upper18 fee18 at high
  omega
end Alpine
end

-- Universal16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A R V D : Finset (Fin n)}
def rho16 (G : SimpleGraph (Fin n)) (R : Finset (Fin n)) (x : Fin n) : ℕ :=
  if x ∈ R then
    if x ∈ depths G R 1 then
      if x ∈ depths G R 2 then 0 else 1
    else 2
  else 0
def credit16 (G : SimpleGraph (Fin n)) (R A : Finset (Fin n)) :=
  ∑ x ∈ A, rho16 G R x
lemma credit16_le (G : SimpleGraph (Fin n)) (R A : Finset (Fin n)) :
    credit16 G R A ≤ 2*A.card := by
  rw [mul_comm]
  apply sum_le_card_nsmul
  intro x _
  unfold rho16
  split_ifs <;> decide
lemma credit16_count (G : SimpleGraph (Fin n)) (sub : A ⊆ R) :
    credit16 G R A = 2*(A \ depths G R 1).card +
      ((A ∩ depths G R 1) \ depths G R 2).card := by
  have one : A \ depths G R 1 = A.filter (fun x => x ∉ depths G R 1) := by
    ext; simp
  have two : (A ∩ depths G R 1) \ depths G R 2 =
      A.filter (fun x => x ∈ depths G R 1 ∧ x ∉ depths G R 2) := by
    ext; simp [and_assoc]
  rw [one,two,card_filter,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro x h
  simp only [rho16,if_pos (sub h)]
  split_ifs <;> simp_all
lemma credit16_total (reg : ∀ x, (G.neighborSet x).ncard = 3) (D : Finset (Fin n)) :
    credit16 G D D ≤ 4 * boundary G D := by
  have a : depths G D 1 ⊆ D := (layer reg D).1
  have b : depths G D 2 ⊆ depths G D 1 := (layer reg (depths G D 1)).1
  rw [credit16_count G Subset.rfl,inter_eq_right.mpr a,card_sdiff_of_subset a,card_sdiff_of_subset b]
  have x : D.card ≤ (depths G D 1).card + boundary G D := (layer reg D).2.1
  have y : boundary G (depths G D 1) ≤ 2*boundary G D := (layer reg D).2.2.1
  have z : (depths G D 1).card ≤ (depths G D 2).card + boundary G (depths G D 1) :=
    (layer reg (depths G D 1)).2.1
  omega
variable (G : SimpleGraph (Fin n)) (ok : Finset (Fin n) → Prop)
private def offers_Universal16 (V : Finset (Fin n)) : Finset ℕ :=
  insert (2*V.card) ((univ.filter fun R => sat G V ⊆ R ∧ ok R).image fun R => credit16 G R V)
private theorem offers_nonempty_Universal16 (V : Finset (Fin n)) : (offers_Universal16 G ok V).Nonempty :=
  ⟨_,mem_insert_self _ _⟩
def Q (V : Finset (Fin n)) : ℕ :=
  (offers_Universal16 G ok V).min' (offers_nonempty_Universal16 G ok V)
theorem Q_le (V : Finset (Fin n)) : Q G ok V ≤ 2*V.card :=
  min'_le _ _ (mem_insert_self _ _)
theorem Q_credit (sub : sat G V ⊆ R) (good : ok R) :
    Q G ok V ≤ credit16 G R V :=
  min'_le _ _ (mem_insert_of_mem (mem_image.mpr
    ⟨R,mem_filter.mpr ⟨mem_univ _,sub,good⟩,rfl⟩))
theorem le_Q {u : ℕ} (size : u ≤ 2*V.card)
    (paid : ∀ R, sat G V ⊆ R → ok R → u ≤ credit16 G R V) :
    u ≤ Q G ok V := by
  have m := min'_mem (offers_Universal16 G ok V) (offers_nonempty_Universal16 G ok V)
  change Q G ok V ∈ offers_Universal16 G ok V at m
  rcases mem_insert.mp m with e|m
  · exact size.trans_eq e.symm
  obtain ⟨R,h,e⟩ := mem_image.mp m
  obtain ⟨_,sub,good⟩ := mem_filter.mp h
  exact (paid R sub good).trans_eq e
theorem Q_mono (sub : A ⊆ V) : Q G ok A ≤ Q G ok V := by
  refine le_Q G ok ((Q_le G ok A).trans (Nat.mul_le_mul_left _ (card_le_card sub))) ?_
  intro R inc good
  exact (Q_credit G ok ((satMono sub).trans inc) good).trans (sum_le_sum_of_subset sub)
theorem Q_bound (reg : ∀ x, (G.neighborSet x).ncard = 3) (good : ok (sat G V)) :
    Q G ok V ≤ 4 * boundary G (sat G V) := by
  exact (Q_credit G ok Subset.rfl good).trans
    ((sum_le_sum_of_subset subSat).trans (credit16_total reg (sat G V)))
theorem Q_delete_item (V A : Finset (Fin n)) {u : ℕ} (size : u ≤ 2*A.card)
    (paid : ∀ R, sat G V ⊆ R → ok R → u ≤ credit16 G R A) :
    Q G ok (V \ A) + u ≤ Q G ok V + 2*(A \ V).card := by
  have eq : (V \ A) ∪ A = (A \ V) ∪ V := by
    rw [sdiff_union_self_eq_union,sdiff_union_self_eq_union,union_comm]
  suffices bound : Q G ok (V \ A) + u - 2*(A \ V).card ≤ Q G ok V by omega
  apply le_Q
  · have card := congrArg Finset.card eq
    rw [card_union_of_disjoint disjoint_sdiff_self_left,
        card_union_of_disjoint disjoint_sdiff_self_left] at card
    have := Q_le G ok (V \ A)
    omega
  intro R sub good
  have cap := credit16_le G R (A \ V)
  have old := Q_credit G ok ((satMono (show V \ A ⊆ V from sdiff_subset)).trans sub) good
  have new := paid R sub good
  have split := congrArg (credit16 G R) eq
  unfold credit16 at *
  rw [sum_union disjoint_sdiff_self_left,sum_union disjoint_sdiff_self_left] at split
  omega
end Alpine
end

-- Region16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {A D U V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
def ok16 (col : G.Coloring (Fin 2)) (D : Finset (Fin n)) :=
  closed16 G D ∧ (∀ x ∈ D, 2 ≤ (nbr G D x).card) ∧ 12 ≤ rank16 col D
def q16 (col : G.Coloring (Fin 2)) := Q G (ok16 col)
def offer (col : G.Coloring (Fin 2)) (k : ℕ) (U : Finset (Fin n)) :=
  fee k U.card (q16 col U / 5)
def price16 (col : G.Coloring (Fin 2)) (U : Finset (Fin n)) :=
  offer col (rank16 col (sat G U)) U
structure Seed (col : G.Coloring (Fin 2)) (U : Finset (Fin n)) : Prop where
  start : 165 ≤ U.card
  cut : boundary G U ≤ price16 col U
  least : ∀ V : Finset (Fin n), 165 ≤ V.card → V.card < U.card →
    price16 col V < boundary G V
theorem selectSeed [NeZero n] (col : G.Coloring (Fin 2))
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (no : long G 7) :
    ∃ U, Seed col U := by
  have huge : 510 ≤ (univ : Finset (Fin n)).card := by
    have pos : 0 < (univ : Finset (Fin n)).card := card_pos.mpr univ_nonempty
    have bound := moore col reg pos (by decide : 0 < 1) (by simp [boundary]) (no univ)
    have t : total (3*(1-0)) (3*1-0) 7 = 1530 := by decide
    omega
  let P (U : Finset (Fin n)) := 165 ≤ U.card ∧ boundary G U ≤ price16 col U
  have ok : P univ := ⟨by omega,by rw [outsideEdges];simp [cross,nbr]⟩
  let F := univ.filter P
  obtain ⟨U,a,h⟩ := exists_min_image F Finset.card (show F.Nonempty from
    ⟨univ,mem_filter.mpr ⟨mem_univ _,ok⟩⟩)
  obtain ⟨l,c⟩ := (mem_filter.mp a).2
  refine ⟨U,l,c,?_⟩
  intro V t lt
  by_contra! cut
  exact lt.not_ge (h V (mem_filter.mpr ⟨mem_univ _,t,cut⟩))
lemma Seed.compare (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sub : V ⊆ sat G U) (sz : 165 ≤ V.card) (sm : V.card < U.card) :
    offer col (rank16 col (sat G U)) V < boundary G V := by
  refine lt_of_le_of_lt ?_ (s.least V sz sm)
  unfold price16 offer
  exact feeRank (rankSat reg col sub)
lemma Seed.half (s : Seed col U) : 2*price16 col U < U.card :=
  halfFee s.start
lemma Seed.budget (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    boundary G (sat G U) + (sat G U).card ≤ price16 col U + U.card :=
  (satCost reg U).trans (Nat.add_le_add_right s.cut _)
theorem Seed.size (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) : 386 ≤ U.card := by
  by_contra! h
  have cost : price16 col U ≤ 45 := by
    refine le_trans (smallFee (by omega)) ?_
    rw [low16,if_pos (by omega)]
  have cut := s.cut.trans cost
  have cnt := s.start
  have step (v t : ℕ) (den : 45 < v) (st : v ≤ U.card)
      (test : (t-1)*(3*v-45) < total (3*(v-45)) (3*v-45) 7) : t ≤ U.card := by
    have e := moore col reg (by omega : 0 < U.card) den
      (by rw [mul_comm U.card];exact Nat.mul_le_mul cut st) (no U)
    by_contra! low
    exact test.not_ge (e.trans (Nat.mul_le_mul_right _ (by omega)))
  have := step 165 235 (by decide) cnt (by decide)
  have := step 235 301 (by decide) (by omega) (by decide)
  have := step 301 349 (by decide) (by omega) (by decide)
  have := step 349 372 (by decide) (by omega) (by decide)
  have := step 372 381 (by decide) (by omega) (by decide)
  have := step 381 384 (by decide) (by omega) (by decide)
  have := step 384 385 (by decide) (by omega) (by decide)
  have := step 385 386 (by decide) (by omega) (by decide)
  omega
end Alpine
end

-- Early16
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n m k b : ℕ} {G : SimpleGraph (Fin n)} {D U : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
lemma earlyWindow (lo : 386 ≤ m) (hi : m ≤ 1539)
    (mode : m < 660 ∧ b = 45 ∨ 660 ≤ m ∧ b = 59) : window m b 9 := by
  intro x y pos freq
  change (m+b)*y + (∑ i ∈ range 10, i*2^i)*x < (2*∑ i ∈ range 10, 2^i)*y
  rw [nineLevels.1,nineLevels.2]
  have z : ((3*m-5*b : ℕ) : ℤ) = 3*(m:ℤ)-5*b := by omega
  have win : (m+b)*(3*m-5*b) + 8194*(4*b) < 2046*(3*m-5*b) := by
    zify
    rw [z]
    rcases mode with ⟨h,rfl⟩|⟨h,rfl⟩ <;> norm_num
    · have t : 0 ≤ (m-386 : ℤ)*(659-m) := mul_nonneg (by omega) (by omega)
      linarith only [t,show (386:ℤ) ≤ m by omega]
    have t : 0 ≤ (m-660 : ℤ)*(1539-m) := mul_nonneg (by omega) (by omega)
    linarith only [t,show (m:ℤ) ≤ 1539 by omega]
  have lt := Nat.mul_lt_mul_of_pos_right win pos
  by_contra! h
  linarith only [lt,Nat.mul_le_mul_right (3*m-5*b) h,Nat.mul_le_mul_left 8194 freq]
lemma throughNine (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (lo : 386 ≤ D.card) (hi : D.card ≤ 1539)
    (cut : boundary G D ≤ 59) (low : D.card < 660 → boundary G D ≤ 45) :
    rank16 col D ≤ 9 := by
  apply rankMarked col no
  by_cases sm : D.card < 660
  · exact markedCycle col reg (by omega) (low sm) (earlyWindow lo hi (.inl ⟨sm,rfl⟩))
      (fun i l => no D i (by omega))
  exact markedCycle col reg (by omega) cut (earlyWindow lo hi (.inr ⟨by omega,rfl⟩))
    (fun i l => no D i (by omega))
lemma through59 (sm : m < 1707) : fee k m b ≤ 59 := by
  have := lowRange m
  unfold fee
  split_ifs <;> omega
lemma Seed.early (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (lo : 10 ≤ rank16 col (sat G U)) :
    1540 ≤ (sat G U).card ∧ 1481 ≤ U.card := by
  have m := s.size reg no
  have sub := card_le_card (show U ⊆ sat G U from subSat)
  have cut := s.budget reg
  have a : 1540 ≤ (sat G U).card := by
    by_contra! h
    have le : price16 col U ≤ 59 := through59 (by omega)
    have b : (sat G U).card < 660 → boundary G (sat G U) ≤ 45 := by
      intro u
      have l : price16 col U ≤ low16 U.card := smallFee (by omega)
      rw [low16,if_pos (by omega)] at l
      omega
    have := throughNine col reg no (by omega) (by omega) (by omega) b
    omega
  refine ⟨a,?_⟩
  by_contra! h
  have le : price16 col U ≤ 59 := through59 (by omega)
  omega
end Alpine

-- UpperCore16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n m k l h b d : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
def upperFee16 (m : ℕ) := max 106 (price18 m)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
lemma price18Mono16 : Monotone price18 := by
  intro i j ij
  have step (k : ℕ) := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left ij k)
  have := step 12
  have := step 16
  have := step 28
  unfold price18 fee18
  omega
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
lemma checkedRange16 (pos : (2^d-1)*b < l) {seq : List ℕ}
    (chain : Canopy.jumps k (2^d*b) (h+b) h (l-(2^d-1)*b) seq = true) :
    checkRange l h d k b := by
  intro v c low hi cut both
  by_contra! deny
  apply hi.not_gt
  apply Canopy.jumps.sound (C:=c) chain (by omega) cut (by omega)
  intro x y den small cap
  exact deny x y (by omega) den small cap
def window16 (l h k : ℕ) :=
  ∃ b, (∀ m, l ≤ m → m ≤ h → upperFee16 m ≤ b) ∧ checkRange l h (level k) k b
def test16 (l h k x y z : ℕ) (seq : List ℕ) :=
  let b := max 106 (fee18 x y z)
  let d := level k
  h^12 < 2^(x+1) ∧ h^16 < 2^(y+1) ∧ h^28 < 2^(z+1) ∧
  (2^d-1)*b < l ∧ Canopy.jumps k (2^d*b) (h+b) h (l-(2^d-1)*b) seq = true
instance (l h k x y z : ℕ) (seq : List ℕ) : Decidable (test16 l h k x y z seq) := by
  unfold test16
  infer_instance
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
lemma certify16 (x y z : ℕ) (seq : List ℕ) (t : test16 l h k x y z seq) : window16 l h k := by
  obtain ⟨p,q,r,pos,chain⟩ := t
  refine ⟨_,?_,checkedRange16 pos chain⟩
  intro m lo hi
  unfold upperFee16
  exact max_le_max le_rfl (fee18_bound (by omega) hi p q r)
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 3000 in
lemma inWindow16 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (cut : boundary G D ≤ upperFee16 D.card) (w : window16 l h k)
    (lo : l ≤ D.card) (hi : D.card ≤ h) :
    rank16 col D ≤ k := by
  obtain ⟨b,lim,cert⟩ := w
  obtain ⟨m,le,ring⟩ := interval col reg cert lo hi (cut.trans (lim _ lo hi))
  exact rankRegular col reg no le ring
end Alpine
end

-- UpperBands16
namespace Alpine
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_7355 : window16 7355 20999 13 :=
  certify16 172 229 402 [5766, 5768, 5773, 5783, 5805, 5851, 5948, 6145, 6525, 7215, 8342, 10299, 13203, 15995, 18359, 20273, 27313] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_21000 : window16 21000 104999 15 :=
  certify16 200 266 467 [20488, 30035, 50381, 75018, 93800, 101384, 108133] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_105000 : window16 105000 197999 16 :=
  certify16 211 281 492 [127006, 157030, 177560, 187525, 191561, 216508] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_198000 : window16 198000 339999 17 :=
  certify16 220 294 514 [208635, 239397, 262385, 280025, 295832, 308353, 317337, 323336, 376108] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_340000 : window16 340000 399308 18 :=
  certify16 223 297 520 [295345, 297531, 301322, 307760, 318311, 334632, 357773, 426471] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_399309 : window16 399309 479999 18 :=
  certify16 226 301 528 [360162, 371080, 383891, 397981, 412387, 426115, 438315, 495872] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_480000 : window16 480000 524287 20 :=
  certify16 227 303 531 [385950, 395748, 421802, 487233, 2134664] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_524288 : window16 524288 705639 20 :=
  certify16 233 310 543 [421663, 424355, 430832, 446493, 483174, 570644, 812536] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_705640 : window16 705640 1852996 20 :=
  certify16 249 333 582 [583248, 585894, 591366, 602516, 631940, 705518, 862775, 1145396, 1656032, 2168077] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_1852997 : window16 1852997 2999999 20 :=
  certify16 258 344 602 [2105773, 2465389, 2722237, 2863448, 2930121, 3553312] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_3000000 : window16 3000000 4999999 21 :=
  certify16 267 356 623 [3192342, 3678123, 4050717, 4317315, 4548894, 4748610, 5371379] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_5000000 : window16 5000000 5786604 22 :=
  certify16 269 359 628 [4419354, 4432128, 4450388, 4476300, 4512691, 4563062, 4651136, 4808002, 5072551, 5480210, 10080114] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_5786605 : window16 5786605 7999999 22 :=
  certify16 275 366 642 [5264350, 5403239, 5595221, 5844322, 6142403, 6466442, 6784083, 7065685, 7294780, 7468534, 8380226] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_8000000 : window16 8000000 26999999 23 :=
  certify16 296 394 691 [12608298, 19253478, 24251537, 26187926, 26737650, 31128866] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_27000000 : window16 27000000 49999999 24 :=
  certify16 306 409 716 [35346162, 44360721, 49037502, 56939845] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_50000000 : window16 50000000 96999999 25 :=
  certify16 318 424 742 [61988676, 76146215, 87101128, 93102731, 95784714, 120532037] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_97000000 : window16 97000000 179999999 26 :=
  certify16 329 438 767 [112100637, 130588851, 146416911, 159820928, 169065203, 174574638, 198182746] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_180000000 : window16 180000000 319999999 27 :=
  certify16 339 452 791 [188173819, 215055384, 239165453, 256502323, 268007795, 276246778, 283436497, 289978882, 295645422, 300347256, 304111695, 307040339, 337670999] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_320000000 : window16 320000000 361287331 28 :=
  certify16 341 454 795 [291180458, 293006537, 296311515, 302185942, 312299467, 328790651, 353438131, 857516452] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_361287332 : window16 361287332 499999999 28 :=
  certify16 346 462 809 [341649240, 357177321, 377237749, 400643626, 424920536, 447226837, 465575023, 479370375, 651804868] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_500000000 : window16 500000000 1073741823 29 :=
  certify16 359 479 839 [892627449, 1404099728] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_1073741824 : window16 1073741824 2147483647 30 :=
  certify16 371 495 867 [1760611971, 2644486064] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_2147483648 : window16 2147483648 4294967295 31 :=
  certify16 383 511 895 [5542496334] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_4294967296 : window16 4294967296 8589934591 32 :=
  certify16 395 527 923 [10548264494] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_8589934592 : window16 8589934592 17179869183 33 :=
  certify16 407 543 951 [27351585273] (by decide)
set_option maxHeartbeats 2500000 in
set_option maxRecDepth 3500 in
lemma band16_17179869184 : window16 17179869184 34359738367 34 :=
  certify16 419 559 979 [53585086976] (by decide)
end Alpine

-- Upper16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n p : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
theorem deep16 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (hp : 35 ≤ p) (lower : 2^p ≤ D.card) (upper : D.card < 2^(p+1))
    (cut : boundary G D ≤ upperFee16 D.card) :
    ∃ i ≤ 2*(p+1), ringIn G (depths G D (level (p+1))) i := by
  have c : boundary G D ≤ upper18 p := by
    refine cut.trans (max_le ?_ (fee18_top upper))
    unfold upper18 fee18
    omega
  by_cases small : p < 99
  · have check : ∀ i : Fin 64, let n := i.val+35
        (n+4)*(2^(level (n+1))*upper18 n) < 2*2^n := by decide
    have u := check ⟨p-35,by omega⟩
    simp only [Nat.sub_add_cancel hp] at u
    have step := Nat.mul_le_mul_left (p+4) (Nat.mul_le_mul_left (2^(level (p+1))) c)
    exact deepOfRoom col reg (by omega) upper
      ((step.trans_lt u).trans_le (Nat.mul_le_mul_left 2 lower))
  have b : boundary G D ≤ 32*p := by
    unfold upper18 fee18 at c
    omega
  rw [level,if_neg (by omega)]
  exact deepCycle col reg (by omega) lower upper b
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma upperTail16 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (cut : boundary G D ≤ upperFee16 D.card) (low : 2^35 ≤ D.card) :
    rank16 col D ≤ Nat.log 2 D.card + 1 := by
  have floor := Nat.log_mono_right (b:=2) low
  rw [Nat.log_pow (by decide)] at floor
  obtain ⟨m,le,r⟩ := deep16 col reg floor (Nat.pow_log_le_self _ (by omega))
    (Nat.lt_pow_succ_log_self (by decide) _) cut
  exact rankRegular col reg no le r
def rankLimit (m : ℕ) :=
  if m < 21000 then 13 else
  if m < 105000 then 15 else
  if m < 198000 then 16 else
  if m < 340000 then 17 else
  if m < 480000 then 18 else
  if m < 3000000 then 20 else
  if m < 5000000 then 21 else
  if m < 8000000 then 22 else
  if m < 27000000 then 23 else
  if m < 50000000 then 24 else
  if m < 97000000 then 25 else
  if m < 180000000 then 26 else
  if m < 320000000 then 27 else
  if m < 500000000 then 28 else
  if m < 1073741824 then 29 else
  if m < 2147483648 then 30 else
  if m < 4294967296 then 31 else
  if m < 8589934592 then 32 else
  if m < 17179869184 then 33 else
  if m < 34359738368 then 34 else
  Nat.log 2 m + 1
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
private lemma byUpper_Upper16 {u m h a b : ℕ} (yes : m < h → u ≤ a) (no : h ≤ m → u ≤ b) :
    u ≤ if m < h then a else b := by
  split
  · exact yes (by assumption)
  exact no (by omega)
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
theorem ordinaryUpper (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (cut : boundary G D ≤ upperFee16 D.card) (low : 7355 ≤ D.card) :
    rank16 col D ≤ rankLimit D.card := by
  unfold rankLimit
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_7355 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_21000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_105000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_198000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    by_cases h0 : D.card ≤ 399308
    · exact inWindow16 col reg no cut band16_340000 (by omega) h0
    exact inWindow16 col reg no cut band16_399309 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    by_cases h0 : D.card ≤ 524287
    · exact inWindow16 col reg no cut band16_480000 (by omega) h0
    by_cases h1 : D.card ≤ 705639
    · exact inWindow16 col reg no cut band16_524288 (by omega) h1
    by_cases h2 : D.card ≤ 1852996
    · exact inWindow16 col reg no cut band16_705640 (by omega) h2
    exact inWindow16 col reg no cut band16_1852997 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_3000000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    by_cases h0 : D.card ≤ 5786604
    · exact inWindow16 col reg no cut band16_5000000 (by omega) h0
    exact inWindow16 col reg no cut band16_5786605 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_8000000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_27000000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_50000000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_97000000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_180000000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    by_cases h0 : D.card ≤ 361287331
    · exact inWindow16 col reg no cut band16_320000000 (by omega) h0
    exact inWindow16 col reg no cut band16_361287332 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_500000000 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_1073741824 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_2147483648 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_4294967296 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_8589934592 (by omega) (by omega)
  clear low
  intro low
  refine byUpper_Upper16 ?_ ?_
  · intro hi
    exact inWindow16 col reg no cut band16_17179869184 (by omega) (by omega)
  clear low
  intro low
  exact upperTail16 col reg no cut low
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma ordinaryUpper13 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (cut : boundary G D ≤ upperFee16 D.card)
    (low : 7355 ≤ D.card) (hi : D.card < 21000) : rank16 col D ≤ 13 := by
  exact ordinaryUpper col reg no cut low |>.trans_eq (by rw [rankLimit, if_pos hi])
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
private lemma capIf_Upper16 {t : Prop} [Decidable t] {u a b : ℕ} (yes : a ≤ 34)
    (no : b ≤ u) (big : 34 ≤ u) : (if t then a else b) ≤ u := by
  split
  · exact yes.trans big
  exact no
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma rankLimit_le (m : ℕ) : rankLimit m ≤ max 34 (Nat.log 2 m + 1) := by
  unfold rankLimit
  repeat' refine capIf_Upper16 (by decide) ?_ (le_max_left _ _)
  exact le_max_right _ _
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3500 in
lemma finiteRank16 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (cut : boundary G D ≤ upperFee16 D.card)
    (low : 7355 ≤ D.card) : rank16 col D < n+19 := by
  refine lt_of_le_of_lt ((ordinaryUpper col reg no cut low).trans (rankLimit_le _)) ?_
  have hi := card_le_univ D
  rw [Fintype.card_fin] at hi
  have := Nat.log_le_self 2 D.card
  omega
end Alpine
end

-- Credit16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D U R : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
theorem thirdLayer (reg : ∀ v, (G.neighborSet v).ncard = 3) (sub : U ⊆ R) :
    let l := U.card - (U ∩ depths G R 3).card
    let C := boundary G U
    let q := credit16 G R U
    l ≤ C + 2*q ∧ 3*l ≤ 5*C + 4*q := by
  intro l C q
  have loss (j : ℕ) :
      2*(U ∩ depths G R j).card ≤ (U ∩ depths G R (j+1)).card + U.card + C := by
    refine (singleLoss reg sub j).trans (Nat.add_le_add_left ?_ _)
    change _ ≤ boundary G U
    rw [outsideEdges]
    exact crossSub G Subset.rfl (compl_le_compl subset_union_left)
  have a := loss 1
  have b := loss 2
  norm_num at a b
  have x := card_sdiff_add_card_inter U (depths G R 1)
  have y := card_sdiff_add_card_inter (U ∩ depths G R 1) (depths G R 2)
  rw [inter_assoc,inter_eq_right.mpr (depth_mono reg R (by decide : 1 ≤ 2))] at y
  have := credit16_count G sub
  unfold l q
  omega
lemma smallCredit (s : Seed col U)
    (lo : 1707 ≤ U.card) (hi : U.card < 7600)
    (bd : 59 < boundary G U) :
    ∃ R, sat G U ⊆ R ∧ ok16 col R ∧ credit16 G R U + 5*boundary G U ≤ 534 := by
  have offerCap : price16 col U ≤ max 59 (106 - q16 col U / 5) := by
    have := lowRange U.card
    unfold price16 offer fee
    split_ifs <;> omega
  have cap := s.cut.trans offerCap
  by_contra! h
  have low : 535-5*boundary G U ≤ q16 col U := by
    apply le_Q
    · omega
    intro R sub good
    have := h R sub good
    omega
  omega
theorem seedCore (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (lo : 1707 ≤ U.card) (hi : U.card < 7600)
    (rank : 12 ≤ rank16 col (sat G U)) :
    ∃ R, U ⊆ R ∧ 12 ≤ rank16 col R ∧
      let l := U.card - (U ∩ depths G R 3).card
      l ≤ 413 ∧ boundary G U + l ≤ 472 ∧ l + 9*boundary G U ≤ 1068 := by
  by_cases sm : boundary G U ≤ 59
  · have := (depth_bounds reg U 3).2.1
    have h : U ∩ depths G U 3 = depths G U 3 := inter_eq_right.mpr (depth_bounds reg U 3).1
    refine ⟨U,Subset.rfl,rank.trans (rankAnti reg col subSat),?_⟩
    rw [h]
    omega
  obtain ⟨R,sub,good,q⟩ := smallCredit s lo hi (by omega)
  have us := subSat.trans sub
  have := thirdLayer reg us
  exact ⟨R,us,good.2.2,by omega⟩
end Alpine
end

-- Steps16
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n k t c : ℕ} {G : SimpleGraph (Fin n)} {D U R : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
set_option maxHeartbeats 1300000 in
lemma layerRoom (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sub : U ⊆ R) (high : k < rank16 col R)
    {v h cap budget : ℕ} (seq : List ℕ)
    (cert : Canopy.jumps k cap budget h v seq = true)
    (low : v ≤ (U ∩ depths G R (level k)).card)
    (cut : boundary G (U ∩ depths G R (level k)) ≤ cap)
    (size : boundary G U + U.card ≤ budget) : h < U.card := by
  refine lt_of_lt_of_le ?_ (card_le_card (show U ∩ depths G R (level k) ⊆ U from inter_subset_left))
  apply Canopy.jumps.sound cert low cut ((relativeStrip reg sub _).trans size)
  intro x y den small cp
  apply moore col reg (by omega) den (by rw [mul_comm _ x];exact Nat.mul_le_mul small cp)
  intro m le r
  exact high.not_ge (rankRegular col reg no le (ring_mono inter_subset_right r))
set_option maxHeartbeats 1300000 in
lemma seedGrowth (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (start : 1707 ≤ U.card) (sm : U.card < 7600)
    (rank : 12 ≤ rank16 col (sat G U)) :
    6000 ≤ U.card ∧ (14 ≤ rank16 col (sat G U) → 7355 ≤ U.card) := by
  have cap : boundary G U ≤ 106 := by
    refine s.cut.trans ?_
    have := lowRange U.card
    unfold price16 offer fee
    split_ifs <;> omega
  obtain ⟨R,sub,high,e⟩ := seedCore s reg start sm rank
  have room {v h cap budget : ℕ} := layerRoom (v:=v) (h:=h) (cap:=cap) (budget:=budget) col reg no sub (show 11 < rank16 col R from high)
  have cut := relativeStrip reg sub 3
  have dep : level 11 = 3 := by decide
  rw [dep] at room
  have big : 6000 ≤ U.card := by
    by_contra! h
    have := room (v:=1294) (h:=5999) (cap:=472) (budget:=6105)
      [1296,1300,1307,1321,1353,1430,1601,1933,2522,3443,4322,5096,5581,5814,6801]
      (by decide) (by omega) (by omega) (by omega)
    omega
  refine ⟨big,?_⟩
  intro hi
  have lim : 13 < rank16 col U := hi.trans (rankAnti reg col subSat)
  have compare {l b : ℕ} (w : List ℕ) (low : l ≤ U.card) (non : (2^4-1)*b < l)
      (test : Canopy.jumps 13 (2^4*b) (7599+b) 7599 (l-(2^4-1)*b) w = true) :
      b < boundary G U := by
    by_contra! h
    obtain ⟨i,le,cy⟩ := interval col reg (checkedRange16 non test) low (by omega) h
    exact lim.not_ge (rankRegular col reg no le cy)
  have a := compare (b:=93) [4702,4906,5385,6512,11965] big (by decide) (by decide)
  have l : 6925 ≤ U.card := by
    by_contra! h
    have := room (v:=5778) (h:=6924) (cap:=316) (budget:=7030) [6669,6876,7574]
      (by decide) (by omega) (by omega) (by omega)
    omega
  have d := compare (b:=102) [5418,5471,5593,5867,6435,10796] l (by decide) (by decide)
  have j : 7263 ≤ U.card := by
    by_contra! h
    have := room (v:=6784) (h:=7262) (cap:=244) (budget:=7368) [7196,7533]
      (by decide) (by omega) (by omega) (by omega)
    omega
  have f := compare (b:=105) [5717,5780,5914,6190,7895] j (by decide) (by decide)
  by_contra! h
  have := room (v:=7149) (h:=7354) (cap:=220) (budget:=7460) [7341,7745]
    (by decide) (by omega) (by omega) (by omega)
  omega
end Alpine

-- Shift16
namespace Alpine
open Grove
variable {m k h b : ℕ}
lemma lowPrev (m : ℕ) : low16 m ≤ low16 (m-1)+1 := by
  unfold low16
  split_ifs <;> omega
lemma basePrev (size : 386 ≤ m) : base16 m ≤ base16 (m-1)+1 := by
  have step {j : ℕ} (check : 386^j ≤ 2^1 * 385^j) :
      Nat.log 2 (m^j) ≤ Nat.log 2 ((m-1)^j) + 1 :=
    ratio (by omega) (by decide : 0 < 385) (by omega : 385*m ≤ 386*(m-1)) check
  have r := step (j:=28) (by decide)
  have old : price18 m ≤ price18 (m-1)+1 := by
    have := step (j:=12) (by decide)
    have := step (j:=16) (by decide)
    unfold price18 fee18
    omega
  unfold base16
  omega
lemma feePrev (size : 386 ≤ m) (a1 : 10 ≤ k → m ≠ 760)
    (a2 : 12 ≤ k → m ≠ 1707) (a3 : 19 ≤ k → m ≠ 7600) : fee k m b ≤ fee k (m-1) b + 1 := by
  have low := lowPrev m
  by_cases sm : k ≤ 8
  · simp [fee,sm]
  by_cases nine : k = 9
  · simpa [fee,nine] using low
  specialize a1 (by omega)
  have c1 : m-1 < 760 ↔ m < 760 := by omega
  by_cases ten : k = 10
  · simp [fee,ten,c1]; split <;> omega
  by_cases eleven : k = 11
  · simp [fee,eleven,c1]; split <;> omega
  specialize a2 (by omega)
  have c2 : m-1 < 1707 ↔ m < 1707 := by omega
  have c3 : (k ≤ 18 ∨ m-1 < 7600) ↔ (k ≤ 18 ∨ m < 7600) := by omega
  simp only [fee,sm,nine,ten,eleven,if_false,false_or,c1,c2,c3]
  have := basePrev size
  split_ifs <;> omega
end Alpine

-- Degree16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D U V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
lemma Seed.cap (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3) :
    boundary G (sat G U) ≤ upperFee16 (sat G U).card := by
  have sub : U.card ≤ (sat G U).card := card_le_card subSat
  have bound : price16 col U ≤ max 106 (price18 U.card) := topFee
  have := price18Mono16 sub
  have := s.budget reg
  unfold upperFee16
  omega
lemma Seed.next (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (lo : 1707 ≤ U.card) (hi : 12 ≤ rank16 col (sat G U)) :
    6000 ≤ U.card ∧ (14 ≤ rank16 col (sat G U) → 21000 ≤ (sat G U).card) := by
  have sub : U.card ≤ (sat G U).card := card_le_card subSat
  have c : 6000 ≤ U.card ∧ (14 ≤ rank16 col (sat G U) → 7355 ≤ U.card) := by
    by_cases sm : U.card < 7600
    · exact seedGrowth s reg no lo sm hi
    omega
  refine ⟨c.1,fun k => ?_⟩
  by_contra! h
  have := ordinaryUpper13 col reg no (s.cap reg) ((c.2 k).trans sub) h
  omega
lemma Seed.prev (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (V : Finset (Fin n)) (sub : V ⊆ U) (len : V.card+1 = U.card) :
    price16 col U ≤ offer col (rank16 col (sat G U)) V + 1 := by
  have a1 (k : 10 ≤ rank16 col (sat G U)) : U.card ≠ 760 := by
    have := (s.early reg no k).2
    omega
  have a2 (k : 12 ≤ rank16 col (sat G U)) : U.card ≠ 1707 := by
    intro h
    have := (s.next reg no h.ge k).1
    omega
  have a3 (k : 19 ≤ rank16 col (sat G U)) : U.card ≠ 7600 := by
    intro h
    have := (s.next reg no (by omega) (by omega)).2 (by omega)
    have := s.budget reg
    have := s.half
    omega
  have cost : q16 col V ≤ q16 col U := Q_mono G _ sub
  unfold price16 offer
  refine (feePrev (s.size reg no) a1 a2 a3).trans ?_
  rw [show U.card - 1 = V.card by omega]
  exact Nat.add_le_add_right (feeScore (by omega)) _
theorem Seed.degree (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) : ∀ x ∈ U, 2 ≤ (nbr G U x).card := by
  intro x hx
  by_contra! low
  have drop := delete reg hx (by omega)
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at drop
  have size := s.size reg no
  have len := card_erase_add_one hx
  have es := erase_subset x U
  have := s.prev reg no _ es len
  have := s.cut
  have := s.compare reg (es.trans subSat) (by omega) (by omega)
  omega
theorem Seed.closedDegree (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) : ∀ x ∈ sat G U, 2 ≤ (nbr G (sat G U) x).card :=
  satDegree (s.degree reg no)
lemma Seed.qBound (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (lo : 12 ≤ rank16 col (sat G U)) :
    q16 col U ≤ 4 * boundary G (sat G U) :=
  Q_bound G _ reg (show ok16 col (sat G U) from ⟨satClosed,s.closedDegree reg no,lo⟩)
end Alpine
end

-- Flank16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
theorem flank16 (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (cut : boundary G D ≤ 59) :
    ∃ E ⊆ inner G D, boundary G E ≤ 118 ∧ D.card ≤ E.card + 118 ∧
      boundary G E + E.card ≤ D.card + 59 ∧
      D.card + boundary G E ≤ E.card + 177 ∧
      (∀ x ∈ inner G E, ∀ y, G.Adj x y → 2 ≤ (nbr G (inner G D) y).card) := by
  let I := inner G D
  let L := I.filter fun x => (nbr G I x).card ≤ 1
  have sub : L ⊆ I := filter_subset _ _
  have low : ∀ x ∈ L, (nbr G I x).card ≤ 1 := fun _ h => (mem_filter.mp h).2
  have count : 2*L.card ≤ boundary G I := by
    rw [outsideEdges]
    refine le_trans (b:=cross G L Iᶜ) ?_ (crossSub G sub Subset.rfl)
    rw [mul_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x h
    have := degreeSplit reg I x
    have := low x h
    omega
  have h := peel reg sub low
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at h
  obtain ⟨_,u,w,r⟩ := layer reg D
  have len := card_sdiff_add_card_eq_card sub
  change D.card ≤ I.card + boundary G D at u
  change boundary G I ≤ 2*boundary G D at w
  change boundary G I + I.card ≤ boundary G D + D.card at r
  refine ⟨I \ L,sdiff_subset,by omega,by omega,by omega,by omega,?_⟩
  intro x hx y edge
  have hy : y ∈ I \ L := depthStep (i:=0) (D:=I \ L) reg hx edge
  obtain ⟨inside,out⟩ := mem_sdiff.mp hy
  change 2 ≤ (nbr G I y).card
  by_contra! h
  exact out (mem_filter.mpr ⟨inside,by omega⟩)
end Alpine
end

-- Window16
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n m b : ℕ} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
lemma tenWindow (hi : b ≤ 118) (slots : m+b ≤ 1824) (den : b+1363 ≤ m) :
    window m b 10 := by
  intro x y pos freq
  have one : 2 * ∑ i ∈ range 11, 2^i = 4094 := by decide
  have two : ∑ i ∈ range 11, i*2^i = 18434 := by decide
  change (m+b)*y + (∑ i ∈ range 11, i*2^i)*x < (2*∑ i ∈ range 11, 2^i)*y
  rw [one,two]
  have low : 3853 ≤ 3*m-5*b := by omega
  have l := Nat.mul_le_mul_left x low
  have r := Nat.mul_le_mul_right y (show 4*b ≤ 472 by omega)
  have := Nat.mul_le_mul_right y slots
  omega
theorem throughTen (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (lo : 1540 ≤ D.card) (hi : D.card ≤ 1765) (cut : boundary G D ≤ 59) :
    rank16 col D ≤ 10 := by
  obtain ⟨E,ed,cap,_,slots,den,flank⟩ := flank16 reg cut
  have proof := markedCycle col reg (by omega) (le_refl (boundary G E))
    (tenWindow cap (by omega) (by omega)) (fun l h => no E l (by omega))
  obtain ⟨B,sub,marksB,l,high,⟨j,eq⟩,cy⟩ := proof
  have large : 8 ≤ j := by
    by_contra! h
    exact no _ _ (by omega) cy
  rw [show l = 2*j by omega] at cy
  obtain ⟨_,f,mem,adj⟩ := cy
  have inside : univ.image f ⊆ B := by
    intro x h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact mem a
  have deep : inner G E ⊆ depths G D 2 := depthLarger reg ed 1
  have d := inside.trans (sub.trans deep)
  refine le_trans (rankMin ⟨large,f,adj,.inl ?_⟩) (by omega)
  by_cases sm : j ≤ 9
  · have u : level j ≤ 2 := (levelMono sm).trans (by decide)
    exact .inl (d.trans (depth_mono reg D u))
  refine .inr (.inr ⟨by omega,by omega,d,?_,.inr ⟨by omega,fun x h => flank _ (sub (inside h))⟩⟩)
  apply le_trans _ ((mark_sub reg deep B).trans marksB)
  apply card_le_card
  intro x hx
  obtain ⟨a,z⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨inside a,fun e => z (mem_filter.mpr ⟨d a,e⟩)⟩
end Alpine

-- Select16
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} (s : Seed col U)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (no : long G 7)
include s reg no
lemma Seed.eleven (hi : 11 ≤ rank16 col (sat G U)) : 1707 ≤ U.card := by
  by_contra! h
  have cap : price16 col U ≤ 59 := through59 h
  have l := (s.early reg no (by omega)).1
  have sub : U.card ≤ (sat G U).card := card_le_card subSat
  have := s.budget reg
  have := throughTen col reg no l (by omega) (by omega)
  omega
lemma Seed.twelve (hi : 12 ≤ rank16 col (sat G U)) : 6000 ≤ U.card :=
  (s.next reg no (s.eleven reg no (by omega)) hi).1
lemma Seed.fourteen (hi : 14 ≤ rank16 col (sat G U)) : 21000 ≤ (sat G U).card :=
  (s.next reg no (s.eleven reg no (by omega)) (by omega)).2 hi
lemma Seed.levels (hi : 14 ≤ rank16 col (sat G U)) :
    rank16 col (sat G U) ≤ rankLimit (sat G U).card :=
  ordinaryUpper col reg no (s.cap reg) ((show 7355 ≤ 21000 by decide).trans (s.fourteen reg no hi))
theorem Seed.cycle : candidate G col (sat G U) (rank16 col (sat G U)) := by
  rcases rankSpec col (sat G U) with c|e
  · exact c
  have hi := s.fourteen reg no (by omega)
  have := finiteRank16 col reg no (s.cap reg) (by omega)
  omega
theorem Seed.priceCredit (lo : 12 ≤ rank16 col (sat G U))
    (hi : rank16 col (sat G U) ≤ 18) : boundary G U + q16 col U / 5 ≤ 106 := by
  have size := s.twelve reg no lo
  have cap : boundary G U ≤ max 59 (106 - q16 col U/5) := by
    refine s.cut.trans ?_
    unfold price16 offer fee
    split_ifs <;> omega
  have := s.qBound reg no lo
  have := satCost reg U
  have sub : U.card ≤ (sat G U).card := card_le_card subSat
  omega
end Alpine

-- Debit16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {U A V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} (s : Seed col U)
    (reg : ∀ v, (G.neighborSet v).ncard = 3) (no : long G 7)
    (lo : 12 ≤ rank16 col (sat G U)) (hi : rank16 col (sat G U) ≤ 18)
include s reg lo hi in
lemma Seed.above (sub : V ⊆ sat G U) (low : 1707 ≤ V.card) (sm : V.card < U.card) :
    106 < boundary G V + q16 col V / 5 := by
  have cmp := s.compare reg sub (by omega) sm
  unfold offer fee at cmp
  split_ifs at cmp <;> omega
include s reg no lo hi
theorem Seed.lowCredit (sub : A ⊆ sat G U) (pos : 0 < A.card)
    (keep : 1707 ≤ (U \ A).card) :
    ∃ R, sat G U ⊆ R ∧ ok16 col R ∧
      credit16 G R A + 5*cross G A (sat G U)ᶜ < 5*cross G A (sat G U \ A) := by
  have good : ok16 col (sat G U) := ⟨satClosed,s.closedDegree reg no,lo⟩
  have dec := deltaCut reg (D:=sat G U) rfl sub
  by_cases sm : (U \ A).card < U.card
  · have old := s.priceCredit reg no lo hi
    have recent := s.above reg lo hi (sdiff_subset.trans subSat) keep sm
    by_contra! h
    let u := 5*cross G A (sat G U \ A) - 5*cross G A (sat G U)ᶜ
    have need (R) (inc : sat G U ⊆ R) (ok : ok16 col R) : u ≤ credit16 G R A := by
      have := h R inc ok
      unfold u
      omega
    have bound := Q_delete_item G (ok16 col) U A
      ((need _ Subset.rfl good).trans (credit16_le G _ _)) need
    unfold q16 at old recent
    unfold u at bound
    omega
  have eq := eq_of_subset_of_card_le (show U \ A ⊆ U from sdiff_subset) (le_of_not_gt sm)
  have off : A \ U = A := by
    ext x
    have f (m : x ∈ U) : x ∉ A :=
      (mem_sdiff.mp (show x ∈ U \ A by rwa [eq])).2
    simp;tauto
  rw [eq,off] at dec
  exact ⟨_,Subset.rfl,good,by have := credit16_le G (sat G U) A; omega⟩
theorem Seed.shortShore (sub : A ⊆ sat G U) (pos : 0 < A.card)
    (half : 2*A.card ≤ (sat G U).card) (cap : cross G A (sat G U \ A) ≤ 51) :
    A.card < 1707 ∧ ∃ R, sat G U ⊆ R ∧ ok16 col R ∧
      credit16 G R A + 5*cross G A (sat G U)ᶜ < 5*cross G A (sat G U \ A) := by
  have old := s.priceCredit reg no lo hi
  have := s.twelve reg no lo
  have := satCost reg U
  have room : 1707 ≤ (U \ A).card := by
    have := card_sdiff_add_card_inter U A
    have := card_le_card (show U ∩ A ⊆ A from inter_subset_right)
    omega
  obtain ⟨R,inc,good,low⟩ := s.lowCredit reg no lo hi sub pos room
  refine ⟨?_,R,inc,good,low⟩
  by_contra! h
  have z : q16 col A ≤ credit16 G R A :=
    Q_credit G (ok16 col) ((satLeast sub satClosed).trans inc) good
  have := s.above reg lo hi sub h (by omega)
  have e : (Aᶜ : Finset (Fin n)) = (sat G U \ A) ∪ (sat G U)ᶜ := by
    ext x; simp; specialize @sub x;tauto
  have a : boundary G A = cross G A (sat G U \ A) + cross G A (sat G U)ᶜ := by
    rw [outsideEdges,e,splitCross G A (disjoint_compl_right.mono_left sdiff_subset)]
  omega
end Alpine
end

-- Extract16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k d j : ℕ} {G : SimpleGraph (Fin n)} {D S T R L K A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
theorem collect16 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S k) (deg : ∀ x ∈ D, 2 ≤ (nbr G D x).card)
    (risk : shallow G col D S i 1 + shallow G col D S i 2 ≤ 2 ∧
       (12 ≤ k → shallow G col D S i 1 + shallow G col D S i 2 = 0)) (b : Shore G col D S T i k d) :
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let F := farLinks G col i S T
    let p := cross G R (D ∩ T)
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    Data G D A k d F p r (p+F-r) ∧
      (12 ≤ k → p = 3*(k-d)+F) ∧
      3*(k-d)+F ≤ p + (poor G D (roots G col i S) 0).card + (poor G D (roots G col i S) 1).card := by
  intro R L F p r A
  let Q := roots G col i S
  have cap := b.surplus
  have mr : Q.card = k := b.number
  have sub : Q ⊆ T := b.contains
  have rq : R ⊆ Q := inter_subset_left
  have e : cross G Q T = 3*(k-d)+F := b.firstSteps reg rfl
  have size : cross G Q T ≤ 2*k := by
    have low : (∑ _x ∈ Q, (2:ℕ)) = 2*k := by simp [mr,mul_comm]
    rw [← low]
    exact sum_le_sum (fun x hx => forward reg (i:=i) (col:=col) rfl b.off x hx)
  obtain ⟨le,lo⟩ := fewStarts reg (col:=col) (S:=S) (i:=i) (R:=Q) (L:=L) rfl rfl
    deg b.off
  have one := poorBound reg anc (i:=i) (R:=Q) rfl D 0
  have two := poorBound reg anc (i:=i) (R:=Q) rfl D 1
  norm_num at one two
  have lost := (Nat.add_le_add one two).trans risk.1
  change (poor G D Q 0).card + (poor G D Q 1).card ≤ 2 at lost
  obtain ⟨u,v⟩ : 2*r ≤ cross G R L ∧ cross G R L ≤ R.card+r :=
    kept reg (sdiff_subset.trans inter_subset_right) rfl rq b.off
  obtain ⟨subA,a⟩ : A ⊆ D ∩ T ∧ inward G D A + r ≤ cross G R L+F :=
    trim18 reg (L:=L) (K:=doubleRoot G R L) rfl rfl rfl sub
  have eq : cross G R L = p := rootsCross rq (middleEq rfl)
  have := card_le_card rq
  change cross G Q T ≤ cross G R L + (poor G D Q 0).card + (poor G D Q 1).card at lo
  change cross G R L ≤ cross G Q T at le
  have pos : 0 < A.card := by
    by_contra! h
    have ll : L ⊆ A := subset_union_left
    have z := (card_le_card ll).trans h
    have ze : cross G R L = 0 := by
      rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero z)]
      simp [cross,nbr]
    omega
  have half := (Nat.mul_le_mul_left 2 (card_le_card subA)).trans b.half
  have data : Data G D A k d F p r (p+F-r) :=
    ⟨subA.trans inter_subset_left,pos,half,by omega,by omega,by omega,by omega,
     by omega,by omega,by omega,by omega,by omega,by omega⟩
  refine ⟨data,?_,by rw [← e,← eq]; exact lo⟩
  intro hi
  have := risk.2 hi
  omega
end Alpine
end

-- Small16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ} {G : SimpleGraph (Fin n)} {U A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
private lemma smallFlat_Small16 (k u b : ℕ) (lo : 8 ≤ k) (hi : k ≤ 11) (size : 760 ≤ u) :
    fee k u b = fee k 760 0 := by
  unfold fee low16
  split_ifs <;> omega
theorem Seed.smallShore (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (lo : 8 ≤ rank16 col (sat G U)) (hi : rank16 col (sat G U) ≤ 11)
    (sub : A ⊆ sat G U) (half : 2*A.card ≤ (sat G U).card)
    (cap : cross G A (sat G U \ A) ≤ 3*rank16 col (sat G U)-3) : A.card < 760 := by
  by_contra! h
  let k := rank16 col (sat G U)
  change 8 ≤ k at lo
  change k ≤ 11 at hi
  change _ ≤ 3*k-3 at cap
  have := s.half
  have := s.budget reg
  have e := card_sdiff_add_card_eq_card sub
  have sm : 760 ≤ (sat G U \ A).card := by omega
  have pc : price16 col U = fee k 760 0 := smallFlat_Small16 k _ _ lo hi (by omega)
  have lim : fee k 760 0 ≤ 59 ∧ 2*(3*k-3) < fee k 760 0 + 2 := by
    interval_cases k <;> decide
  have l := s.compare reg sub (by omega) (by omega)
  have r := s.compare reg (show sat G U \ A ⊆ sat G U from sdiff_subset) (by omega) (by omega)
  unfold offer at l r
  rw [smallFlat_Small16 _ _ _ lo hi h] at l
  rw [smallFlat_Small16 _ _ _ lo hi sm] at r
  have := splitCut reg sub
  have : U.card ≤ (sat G U).card := card_le_card subSat
  omega
end Alpine
end

-- Result16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)}
def ranges16 (col : G.Coloring (Fin 2)) (D A : Finset (Fin n)) (k : ℕ) :=
  (8 ≤ k ∧ k ≤ 11 ∧ A.card < 760) ∨
  (12 ≤ k ∧ k ≤ 18 ∧ A.card < 1707 ∧ ∃ R, D ⊆ R ∧ ok16 col R ∧
    credit16 G R A + 5*cross G A Dᶜ < 5*cross G A (D \ A)) ∨
  (19 ≤ k ∧ 480000 ≤ D.card ∧ k ≤ rankLimit D.card)
def remaining16 (col : G.Coloring (Fin 2)) (U S T : Finset (Fin n))
    (i : Fin 2) (k d : ℕ) :=
  let D := sat G U
  let R := localRoots G col i D S
  let L := middle G col i D S T
  let F := farLinks G col i S T
  let p := cross G R (D ∩ T)
  let r := (doubleRoot G R L).card
  let A := core18 G col i D S T
  Seed col U ∧ rank16 col D = k ∧ Anchored G S k ∧
    (∃ f : Fin (2*k) ↪ Fin n, S = univ.image f ∧
      (∀ a b, (a.val+1=b.val ∨ a.val+1=2*k ∧ b.val=0) → G.Adj (f a) (f b)) ∧
      (plain G col D S k ∨ centered G D k f)) ∧
    (ordinary16 G D k → S ⊆ depths G D (level k)) ∧
    Shore G col D S T i k d ∧ Data G D A k d F p r (p+F-r) ∧
    (12 ≤ k → p = 3*(k-d)+F) ∧
    3*(k-d)+F ≤ p + (poor G D (roots G col i S) 0).card + (poor G D (roots G col i S) 1).card ∧
    ranges16 col D A k
lemma highSize16 {k m : ℕ} (hi : 18 < k) (lim : k ≤ rankLimit m) : 480000 ≤ m := by
  by_contra! h
  unfold rankLimit at lim
  by_cases e0 : m < 21000
  · rw [if_pos e0] at lim
    omega
  rw [if_neg e0] at lim
  by_cases e1 : m < 105000
  · rw [if_pos e1] at lim
    omega
  rw [if_neg e1] at lim
  by_cases e2 : m < 198000
  · rw [if_pos e2] at lim
    omega
  rw [if_neg e2] at lim
  by_cases e3 : m < 340000
  · rw [if_pos e3] at lim
    omega
  rw [if_neg e3] at lim
  rw [if_pos h] at lim
  omega
end Alpine
end

-- Extremes16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k d f p r c : ℕ} {G : SimpleGraph (Fin n)} {A D U : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
theorem Seed.firstTwo (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (eq : rank16 col (sat G U) = k) (lo : 8 ≤ k) (hi : k ≤ 9)
    (sub : A ⊆ sat G U) (half : 2*A.card ≤ (sat G U).card)
    (cap : cross G A (sat G U \ A) ≤ 3*k-3) :
    (k = 8 → A.card < 165) ∧ A.card < 731 := by
  by_contra! h
  have a : 165 ≤ A.card := by omega
  have bound : price16 col U ≤ (if k = 8 then 42 else 47) := by
    unfold price16 offer
    rw [eq]
    unfold fee low16
    split_ifs <;> omega
  have := s.budget reg
  have := card_sdiff_add_card_eq_card sub
  have : U.card ≤ (sat G U).card := card_le_card subSat
  have l := s.compare reg sub a (by split_ifs at bound <;> omega)
  have r := s.compare reg (show sat G U \ A ⊆ sat G U from sdiff_subset) (by omega)
    (by split_ifs at bound <;> omega)
  have := splitCut reg sub
  unfold offer at l r
  rw [eq] at l r
  by_cases e : k = 8
  · simp [e,fee] at l r bound
    omega
  have big : 731 ≤ A.card := by omega
  have other : 731 ≤ (sat G U \ A).card := by omega
  have flat (m b : ℕ) (large : 731 ≤ m) : fee k m b = 47 := by
    unfold fee low16
    split_ifs <;> omega
  rw [flat _ _ big] at l
  rw [flat _ _ other] at r
  rw [if_neg e] at bound
  omega
end Alpine
end

-- ShortTree
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v : Fin n}
    [Nonempty (Fin n)]
structure ShortTree (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (S R T : Finset (Fin n)) (i : Fin 2) (k : ℕ) [NeZero (2*k)]
    (f : Fin (2*k) ↪ Fin n) : Prop where
  reg : ∀ x, (G.neighborSet x).ncard = 3
  no : long G 7
  anchor : Anchored G S k
  image : S = univ.image f
  cyc : ∀ a, G.Adj (f a) (f (a+1))
  off : Disjoint T S
  sub : R ⊆ T
  eq : R ⊆ roots G col i S
  lo : 8 ≤ k
  hi : k ≤ 9
variable (b : ShortTree G col S R T i k f)
include b
omit [Nonempty (Fin n)] in
lemma ShortTree.mem (a) : f a ∈ S := b.image ▸ mem_image_of_mem f (mem_univ _)
omit [Nonempty (Fin n)] in
lemma ShortTree.out (a) : f a ∉ T := fun m => disjoint_left.mp b.off m (b.mem a)
omit [Nonempty (Fin n)] in
lemma ShortTree.source (m : v ∈ R) : ∃ a, G.Adj (f a) v := by
  have m := b.eq m
  obtain ⟨_,_,u,us,e⟩ := root_mem m
  rw [b.image] at us
  obtain ⟨a,_,rfl⟩ := mem_image.mp us
  exact ⟨a,e.symm⟩
omit [Nonempty (Fin n)] in
lemma ShortTree.color (m : v ∈ R) : col v = i := by
  have m := b.eq m
  exact (root_mem m).2.1
omit [Nonempty (Fin n)] in
lemma ShortTree.word {h : ℕ} (m : p ∈ pool G R T h) : fromRoot G R T f p := by
  obtain ⟨pos,_,y,hy,r⟩ := poolInfo b.sub m
  obtain ⟨a,e⟩ := b.source hy
  refine ⟨a,y,hy,e,?_⟩
  generalize steps p = j at r pos ⊢
  cases j with
  | zero => omega
  | succ j => exact useSpoke (b.out a) r
lemma ShortTree.collision (a : fromRoot G R T f p) (c : fromRoot G R T f q)
    (lp : steps p ≤ 4) (lq : steps q ≤ 4) (eq : tip p = tip q) (ne : p ≠ q) :
    14 ≤ k + steps p + steps q ∧ Even (steps p + steps q) := by
  obtain ⟨u,y,m,e,hp⟩ := a
  obtain ⟨w,z,t,g,hq⟩ := c
  have ends := (tipSpec hp).trans ((congrArg some eq).trans (tipSpec hq).symm)
  by_cases diff : u = w
  · subst w
    have sameY := b.anchor.indep e g (fun h => disjoint_left.mp b.off (b.sub m) (h.mp (b.mem u)))
      (fun h => disjoint_left.mp b.off (b.sub t) (h.mp (b.mem u)))
    subst z
    have inj := same (forest_of_no_ring col (b.no univ)) (mem_univ _) e
      (globalRoutes hp |> fun h => toBall h (by omega : steps p ≤ 7))
      (globalRoutes hq |> fun h => toBall h (by omega : steps q ≤ 7)) ends
    contradiction
  have h : Meeting G T f u w y z p q (steps p) (steps q) :=
    ⟨b.cyc,diff,b.out,b.sub m,b.sub t,e,g,hp,hq,ends⟩
  have := h.girth col b.no
  have := h.swap.girth col b.no
  have := gaps u w diff
  exact ⟨by omega,h.parity col ((b.color m).trans (b.color t).symm)⟩
lemma ShortTree.middle (hp : p ∈ pool G R T 4) : tip p ∈ T \ R := by
  obtain ⟨pos,le,y,m,r⟩ := poolInfo b.sub hp
  refine mem_sdiff.mpr ⟨(shape r (b.sub m)).2 (tipMem (tipSpec r)),?_⟩
  intro t
  obtain ⟨u,g⟩ := b.source t
  have z : fromRoot G R T f [tip p] := ⟨u,tip p,t,g,mem_singleton_self _⟩
  have zero : steps [tip p] = 0 := rfl
  have ne : p ≠ [tip p] := fun e => by have := congrArg steps e;omega
  have h := (b.collision (b.word hp) z le (by omega) (by simp [tip]) ne).1
  have := b.hi
  omega
theorem ShortTree.unique (hp : p ∈ pool G R T 4) (hq : q ∈ pool G R T 4)
    (len : steps p + steps q ≤ 5)
    (eq : tip p = tip q) : p = q := by
  by_contra ne
  obtain ⟨lim,⟨t,a⟩⟩ := b.collision (b.word hp) (b.word hq)
    (poolInfo b.sub hp).2.1 (poolInfo b.sub hq).2.1 eq ne
  have := b.hi
  omega
lemma ShortTree.sitesIn (low : j < 4) : sites G R T j ⊆ T \ R := by
  intro v hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  exact b.middle (inPool low hp)
lemma ShortTree.apart {a : ℕ} (diff : a ≠ j) (low : a+j ≤ 3) :
    Disjoint (sites G R T a) (sites G R T j) := by
  apply Finset.disjoint_left.mpr
  intro v ha hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,e⟩ := mem_image.mp hj
  have lp := (stageInfo b.sub hp).1
  have lq := (stageInfo b.sub hq).1
  have eq := b.unique (inPool (by omega) hq) (inPool (by omega) hp) (by omega) e
  subst q;omega
lemma ShortTree.injectSite (low : j ≤ 1) :
    Set.InjOn tip (↑(stage G R T j) : Set (List (Fin n))) := by
  intro p hp q hq same
  have := (stageInfo b.sub hp).1
  have := (stageInfo b.sub hq).1
  exact b.unique (inPool (by omega) hp) (inPool (by omega) hq) (by omega) same
lemma ShortTree.siteCount (low : j ≤ 1) :
    (sites G R T j).card = (stage G R T j).card :=
  card_image_of_injOn (b.injectSite low)
lemma ShortTree.exactStep (low : j ≤ 1) :
    (stage G R T (j+1)).card + cross G (sites G R T j) Tᶜ = 2*(stage G R T j).card := by
  rw [← stageDouble b.reg b.sub]
  congr 1
  unfold cross sites
  rw [sum_image (b.injectSite low)]
  refine sum_congr rfl fun p _ => ?_
  have := degreeSplit b.reg T (tip p)
  unfold escapes
  omega
lemma ShortTree.other
    (odd : j = 0 ∨ j = 2) (m : v ∈ sites G R T j) : col v ≠ i := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp m
  obtain ⟨_,u,hu,r⟩ := stageInfo b.sub hp
  have co := b.color hu
  have h := colorRoute col r (tipSpec r)
  rw [co] at h
  omega
end Alpine
end

-- Layers8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (b : ShortTree G col S R T i k f)
variable (eight : k = 8)
include b eight
omit eight in
lemma ShortTree.parentCount (vz : v ∈ sites G R T 2) :
    (nbr G (sites G R T 1) v).card = (wordsAt G R T 2 v).card := by
  have vt := (mem_sdiff.mp (b.sitesIn (by decide) vz)).1
  apply Nat.le_antisymm
  · have off := disjoint_right.mp (b.apart (by decide : 0 ≠ 2) (by decide)) vz
    refine le_trans ?_ (grow (U:=sites G R T 1) vt off)
    simpa using sum_le_sum (s:=nbr G (sites G R T 1) v)
      (fun z hz => hasWord (G:=G) (R:=R) (T:=T) (j:=1) (v:=z) (mem_filter.mp hz).1)
  let W := wordsAt G R T 2 v
  have prev (p) (hp : p ∈ W) :
      ∃ q ∈ stage G R T 1, G.Adj v (tip q) ∧ p = q ++ [v] := by
    obtain ⟨h,e⟩ := mem_filter.mp hp
    obtain ⟨y,yr,g⟩ := inStage.mp h
    obtain ⟨x,z,t,rfl,xt,zt,_,yx,xz,zt',zy,_⟩ := triple g
    have tv : t = v := by simpa [tip] using e
    subst t
    exact ⟨[y,x,z],inStage.mpr ⟨y,yr,prepend yx xt yx.ne.symm
      (prepend xz zt zy (mem_singleton_self _))⟩,zt'.symm,rfl⟩
  choose! a m e using prev
  refine card_le_card_of_injOn (fun p => tip (a p)) (fun p hp =>
    mem_filter.mpr ⟨mem_image_of_mem _ (m p hp),(e p hp).1⟩) ?_
  intro p hp q hq same
  have := b.injectSite le_rfl (m p hp) (m q hq) same
  exact (e p hp).2.trans ((congrArg (fun t => t ++ [v]) this).trans (e q hq).2.symm)
end Alpine
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (b : ShortTree G col S R T i k f)
variable (eight : k = 8)
include b eight
end Alpine
end
end

-- Delete8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D U : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
theorem independentExits (reg : ∀ v, (G.neighborSet v).ncard = 3) {x y : Fin n}
    (hx : x ∈ D) (hy : y ∈ D) (edge : G.Adj x y)
    (strict : cross G {x,y} Dᶜ < cross G {x,y} (D \ {x,y}))
    (out : 0 < (nbr G Dᶜ x).card) : (nbr G Dᶜ y).card = 0 := by
  have sub : ({x,y} : Finset (Fin n)) ⊆ D := insert_subset hx (singleton_subset_iff.mpr hy)
  have all := splitCross G {x,y} (T:=D) (R:=Dᶜ) disjoint_compl_right
  rw [union_compl] at all
  have part := splitCross G {x,y} (T:={x,y}) (R:=D \ {x,y}) disjoint_sdiff_self_right
  rw [union_sdiff_of_subset sub] at part
  have l : 0 < (nbr G {x,y} x).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨by simp,edge⟩⟩
  have r : 0 < (nbr G {x,y} y).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨by simp,edge.symm⟩⟩
  simp [cross,edge.ne,degree reg] at strict part all
  omega
end Alpine
end

-- Walk8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T D U : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} [Nonempty (Fin n)]
theorem firstPair8 (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (tree : ShortTree G col S R T i k f) (td : T ⊆ D)
    (one : ∀ v ∈ D, 2 ≤ (nbr G D v).card)
    (indep : ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → 0 < (nbr G Dᶜ x).card → (nbr G Dᶜ y).card = 0) :
    cross G (sites G R T 1) Dᶜ + 2*cross G (sites G R T 0) Dᶜ ≤ 2*cross G R T := by
  let F (p : List (Fin n)) := (nbr G Dᶜ (tip p)).card
  have sub := tree.sub
  have cmp (j : ℕ) (sm : j ≤ 1) : cross G (sites G R T j) Dᶜ ≤ ∑ p ∈ stage G R T j, F p :=
    by rw [cross,sites,sum_image (tree.injectSite sm)]
  apply le_trans (Nat.add_le_add (cmp 1 le_rfl) (Nat.mul_le_mul_left 2 (cmp 0 (by decide))))
  rw [sumStage,sumStage,mul_sum,← sum_add_distrib]
  unfold cross
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
  have miss : u ∉ nbr G T u := fun h => (mem_filter.mp h).2.ne rfl
  rw [sum_routes,sum_routes (i:=0) (x:=u) (y:=u),de,erase_eq_of_notMem miss,mul_sum,← sum_add_distrib]
  apply le_trans (b:=(nbr G T u).card * 2) _ (mul_comm _ _).le
  apply sum_le_card_nsmul
  intro v hv
  obtain ⟨vt,uv⟩ := mem_filter.mp hv
  have vd := td vt
  have := one v vd
  have := degreeSplit reg D v
  have e := card_erase_add_one (show u ∈ nbr G T v from mem_filter.mpr ⟨sub hu,uv.symm⟩)
  have := smallNbr reg T v
  rw [sum_routes,de]
  simp [routes,F,tip]
  by_cases out : 0 < (nbr G Dᶜ v).card
  · have z : ∑ w ∈ (nbr G T v).erase u, (nbr G Dᶜ w).card = 0 := by
      apply sum_eq_zero
      intro w hw
      obtain ⟨wt,a⟩ := mem_filter.mp (mem_erase.mp hw).2
      exact indep v vd w (td wt) a out
    omega
  have b : ∑ w ∈ (nbr G T v).erase u, (nbr G Dᶜ w).card ≤ ((nbr G T v).erase u).card * 1 := by
    apply sum_le_card_nsmul
    intro w hw
    have := one w (td (mem_filter.mp (mem_erase.mp hw).2).1)
    have := degreeSplit reg D w
    omega
  omega
variable (b : ShortTree G col S R T i k f)
include b
end Alpine
end

-- Layout8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k i d : ℕ} [NeZero (2*k)] [Nonempty (Fin n)]
    {G : SimpleGraph (Fin n)} {col : G.Coloring (Fin 2)} {color : Fin 2}
    {U D S R L T J : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n}
omit [Nonempty (Fin n)] in
lemma tailForest8 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) {C : Finset (Fin n)} (sm : C.card < 16) :
    C.card = 0 ∨ C.card+2 ≤ boundary G C := by
  by_cases h : C.card = 0
  · exact .inl h
  have ac : clear G C 10 := by
    intro B sub _
    have := card_le_card sub
    by_contra bad
    obtain ⟨m,le,⟨j,eq⟩,ring⟩ := cycle col bad
    exact no B m (by omega) ring
  exact .inr (forest_cut reg (by omega) (by omega) ac)
end Alpine
end

-- AddCycle16
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T R L A B : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma joinCut16 (reg : ∀ x, (G.neighborSet x).ncard = 3) (off : Disjoint A B) :
    boundary G (A ∪ B) + 2*cross G A B = boundary G A + boundary G B := by
  have h := splitCut reg (show A ⊆ A ∪ B from subset_union_left)
  have e : (A ∪ B) \ A = B := by
    ext x
    have f (m : x ∈ A) : x ∉ B := Finset.disjoint_left.mp off m
    simp;tauto
  rw [e] at h
  exact h.symm
lemma rootCut16 (sub : R ⊆ roots G col i S) : R.card ≤ cross G R S := by
  have e : (∑ _x ∈ R, (1:ℕ)) = R.card := by simp
  rw [← e]
  apply sum_le_sum
  intro x hx
  obtain ⟨_,_,u,m,edge⟩ := root_mem (sub hx)
  exact card_pos.mpr ⟨u,mem_filter.mpr ⟨m,edge⟩⟩
lemma anchorCut16 (anc : Anchored G S k) : boundary G S = 2*k := by
  rw [outsideEdges,cross]
  have e (x) (hx : x ∈ S) : (nbr G Sᶜ x).card = 1 := by
    rw [← Set.ncard_coe_finset]
    have a : (↑(nbr G Sᶜ x) : Set (Fin n)) = G.neighborSet x \ (S : Set (Fin n)) := by
      ext; simp [nbr,and_comm]
    rw [a,anc.out x hx]
  rw [sum_const_nat e,mul_one,anc.size]
theorem addCycleOnly16 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S k) (b : Shore G col D S T i k d) :
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    (A ∪ S).card = A.card + 2*k ∧
    boundary G (A ∪ S) + 2*r ≤ boundary G A + 2*k := by
  intro R L r A
  let K := doubleRoot G R L
  have kr : K ⊆ roots G col i S := (filter_subset _ R).trans inter_subset_left
  have lt : L ⊆ T := sdiff_subset.trans inter_subset_right
  have at' : A ⊆ T := union_subset lt (kr.trans b.contains)
  have off : Disjoint A S := b.off.mono_left at'
  have low : r ≤ cross G A S :=
    (rootCut16 kr).trans (crossSub G subset_union_right Subset.rfl)
  have := joinCut16 reg off
  have := anchorCut16 anc
  exact ⟨by rw [card_union_of_disjoint off,anc.size],by omega⟩
lemma singleRoots16 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : R ⊆ roots G col i S) (off : Disjoint L S) :
    (R.filter (fun v => (nbr G L v).card = 1)).card + 2*(doubleRoot G R L).card =
      cross G R L := by
  unfold doubleRoot cross
  rw [card_filter,card_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro v hv
  have := forward reg (col:=col) (i:=i) rfl off v (sub hv)
  split_ifs <;> omega
theorem addCycle16 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (anc : Anchored G S k) (b : Shore G col D S T i k d) :
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let p := cross G R (D ∩ T)
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    (A ∪ S).card = A.card + 2*k ∧
    boundary G (A ∪ S) + 2*r ≤ boundary G A + 2*k ∧
    ∃ B, A ∪ S ⊆ B ∧ B ⊆ D ∪ S ∧ B.card + 2*r = A.card + 2*k + p ∧
      boundary G B + p ≤ boundary G A + 2*k := by
  intro R L p r A
  obtain ⟨size,cut⟩ : (A ∪ S).card = A.card + 2*k ∧
      boundary G (A ∪ S) + 2*r ≤ boundary G A + 2*k := addCycleOnly16 reg anc b
  let J := R.filter (fun v => (nbr G L v).card = 1)
  have jr : J ⊆ R := filter_subset _ _
  have rq : R ⊆ roots G col i S := inter_subset_left
  have rd : R ⊆ D := inter_subset_right
  have le : L = (D ∩ T) \ R := middleEq rfl
  have lt : L ⊆ T := sdiff_subset.trans inter_subset_right
  have ls : Disjoint L S := b.off.mono_left lt
  have ad : A ⊆ D := union_subset (sdiff_subset.trans inter_subset_left)
    ((filter_subset _ R).trans rd)
  have cnt : J.card + 2*r = p := (singleRoots16 reg rq ls).trans (rootsCross rq le)
  have jl : Disjoint L J := by
    rw [le]
    exact disjoint_sdiff_self_left.mono_right jr
  have jk : Disjoint (doubleRoot G R L) J := by
    apply Finset.disjoint_left.mpr
    intro v h j
    have : (nbr G L v).card = 2 := (mem_filter.mp h).2
    have : (nbr G L v).card = 1 := (mem_filter.mp j).2
    omega
  have off : Disjoint (A ∪ S) J :=
    disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨jl,jk⟩,
      b.off.symm.mono_right (jr.trans (rq.trans b.contains))⟩
  have one : cross G J L = J.card := by
    have h (v) (hv : v ∈ J) : (nbr G L v).card = 1 := (mem_filter.mp hv).2
    rw [cross,sum_const_nat h,mul_one]
  have two : 2*J.card ≤ cross G (A ∪ S) J := by
    rw [swapCross]
    have sub : L ∪ S ⊆ A ∪ S := union_subset_union subset_union_left Subset.rfl
    refine le_trans ?_ (crossSub G Subset.rfl sub)
    rw [splitCross _ _ ls,one]
    have := rootCut16 (jr.trans rq)
    omega
  refine ⟨size,cut,(A ∪ S) ∪ J,subset_union_left,union_subset
    (union_subset_union ad Subset.rfl) ((jr.trans rd).trans subset_union_left),?_,?_⟩
  · rw [card_union_of_disjoint off]
    omega
  · have := boundary_eq reg J
    have := joinCut16 reg off
    omega
end Alpine
end

-- Active8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {D S T U A J : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma splitOuter16 (G : SimpleGraph (Fin n)) (sub : A ⊆ D) :
    boundary G A = cross G A (D \ A) + cross G A Dᶜ := by
  have e : Aᶜ = D \ A ∪ Dᶜ := by ext x; simp; specialize @sub x; tauto
  rw [outsideEdges,e,splitCross G A (disjoint_compl_right.mono_left sdiff_subset)]
end Alpine
end

-- Mark9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D A : Finset (Fin n)} {C e : ℕ}
lemma prunedPart (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ D) (den : C + 2*e < A.card) (cut : boundary G A ≤ C)
    (out : cross G A Dᶜ ≤ e) :
    ∃ T ⊆ inner G D, core G T ∧ 0 < darts G T ∧
      T.card + marks G T T ≤ A.card+C ∧
      2*boundary G T*(3*A.card-4*e-C) ≤ 2*(C+e)*darts G T := by
  let S := A ∩ inner G D
  have r : boundary G S + S.card ≤ boundary G A + A.card := relativeStrip reg sub 1
  have u := erosion reg sub 0 out (le_refl _)
  change A.card ≤ S.card + 1*e + 0*_ at u
  have eq := boundary_eq reg S
  have den : boundary G S < S.card := by omega
  have avg : (3*S.card-boundary G S)*S.card ≤ S.card*darts G S := by
    rw [show 3*S.card-boundary G S = darts G S by omega,mul_comm]
  obtain ⟨T,ts,c,p,ratio⟩ := trim (show subcubic G S from fun x _ => smallNbr reg S x)
    den (by omega) avg
  rw [show 3*S.card-boundary G S = darts G S by omega] at ratio
  have a := boundary_eq reg T
  have gt : 0 < darts G S := by omega
  have pos := (Nat.mul_pos gt p).trans_le ratio
  have frac : boundary G T*S.card ≤ boundary G S*T.card := by
    linarith only [ratio,congrArg (fun t => t*T.card) eq,congrArg (fun t => t*S.card) a]
  have sub := card_le_card ts
  have less : boundary G T ≤ boundary G S := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card by omega)
    exact frac.trans (Nat.mul_le_mul_left _ sub)
  refine ⟨T,ts.trans inter_subset_right,c,Nat.pos_of_mul_pos_left pos,?_,?_⟩
  · have := outside_count reg T
    omega
  have extra : boundary G T*darts G S ≤ boundary G S*darts G T := by
    linarith only [frac,congrArg (fun t => t*boundary G T) eq,
      congrArg (fun t => t*boundary G S) a]
  have step : 3*A.card-4*e-C ≤ darts G S := by omega
  have last : boundary G S ≤ C+e := by omega
  linarith only [extra,Nat.mul_le_mul_left (boundary G T) step,
    Nat.mul_le_mul_right (darts G T) last]
lemma markPart (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (sub : A ⊆ D) (den : C + 2*e < A.card)
    (cut : boundary G A ≤ C) (out : cross G A Dᶜ ≤ e) (hk : k ≤ 9)
    (win : ∀ x y : ℕ, 0 < y → x*(3*A.card-4*e-C) ≤ 2*(C+e)*y →
    (A.card+C)*y + (∑ i ∈ range (k+1), i*2^i)*x < (2*∑ i ∈ range (k+1), 2^i)*y) :
    rank16 col D ≤ k := by
  obtain ⟨T,ts,c,p,cap,frac⟩ := prunedPart reg sub den cut out
  suffices h : sheltered G D k by
    obtain ⟨B,sub,marksB,l,hi,⟨j,eq⟩,cy⟩ := h
    have large : 8 ≤ j := by
      by_contra! small
      exact no _ _ (by omega) cy
    rw [show l = 2*j by omega] at cy
    obtain ⟨_,f,mem,adj⟩ := cy
    have inside : univ.image f ⊆ B := by
      intro x h
      obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact mem a
    refine le_trans (rankMin ⟨large,f,adj,.inl (.inr (.inl ⟨by omega,inside.trans sub,?_⟩))⟩)
      (by omega)
    intro c
    refine le_trans (card_le_card ?_) marksB
    intro x h
    obtain ⟨m,_,off⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨inside m,fun e => off (mem_filter.mpr ⟨sub (inside m),e⟩)⟩
  by_contra fail
  have ac : safe G T k := by
    intro B bs sz weak
    by_contra bad
    obtain ⟨n,le,ev,lo,f,mem,adj⟩ := cycle col bad
    rcases weak with small|few
    · have sd := (bs.trans ts).trans (layer reg D).1
      exact no D n (by omega) ⟨lo,f,fun i => sd (mem i),adj⟩
    · have bound : n ≤ 2*k := by obtain ⟨j,e⟩ := ev; omega
      exact fail ⟨B,bs.trans ts,(mark_sub reg ts B).trans few,n,bound,ev,lo,f,mem,adj⟩
  have count := markedCount (k:=k) (cap:=A.card+C) c
    (fun x hx y hy => (markedCapacity ac c x hx y hy).trans cap)
  have miss : rich G T + 2*boundary G T = darts G T := by
    have := rich_eq c
    have := boundary_eq reg T
    omega
  have big := win _ _ p frac
  linarith only [big,count,congrArg (fun t => (∑ i ∈ range (k+1), i*2^i)*t) miss]
lemma mark8 (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) {A D : Finset (Fin n)} {C e : ℕ} (sub : A ⊆ D)
    (den : C + 2*e < A.card) (cut : boundary G A ≤ C) (out : cross G A Dᶜ ≤ e)
    (win : (A.card+C)*(3*A.card-4*e-C)+7172*(C+e)<1022*(3*A.card-4*e-C)) :
    rank16 col D ≤ 8 := by
  apply markPart col reg no sub den cut out (by decide)
  intro x y pos freq
  have a : (∑ i ∈ range (8+1), i*2^i) = 3586 := by decide
  have b : 2*∑ i ∈ range (8+1), 2^i = 1022 := by decide
  rw [a,b]
  have lt := Nat.mul_lt_mul_of_pos_right win pos
  by_contra! h
  linarith only [lt,Nat.mul_le_mul_right (3*A.card-4*e-C) h,Nat.mul_le_mul_left 3586 freq]
end Alpine
end

-- Medium9
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D U : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
private lemma medium_Medium9 (reg : ∀ v, (G.neighborSet v).ncard = 3) (no : long G 7)
    (eq : rank16 col D = 9) (sub : A ⊆ D) (lo : 165 ≤ A.card)
    (hi : A.card ≤ 730) (cut : boundary G A ≤ 49)
    (out : cross G A Dᶜ ≤ 25)
    (mid : 702 ≤ A.card → boundary G A ≤ 48 ∧ cross G A Dᶜ ≤ 24)
    (big : 717 ≤ A.card → boundary G A ≤ 47 ∧ cross G A Dᶜ ≤ 23) : False := by
  have large : 367 ≤ A.card := by
    by_contra! h
    have cert : jumps 7 49 (366+49) 366 165 [219,271,313,341,356,363,366,367] = true := by decide
    have f : 366 < A.card := by
      apply jumps.sound cert lo cut (by omega)
      intro x y den small cap
      apply moore col reg (by omega) den (by rw [mul_comm _ x];exact Nat.mul_le_mul small cap) (no A)
    omega
  suffices rank16 col D ≤ 8 by omega
  by_cases m701 : A.card ≤ 701
  · apply mark8 col reg no sub (by omega) cut out
    have z : ((3*A.card-4*25-49 : ℕ) : ℤ) = 3*(A.card:ℤ)-4*25-49 := by omega
    zify
    rw [z]
    have t : 0 ≤ (A.card-367 : ℤ)*(701-A.card) := mul_nonneg (by omega) (by omega)
    linarith only [t,show (A.card:ℤ) ≤ 701 by omega]
  by_cases m716 : A.card ≤ 716
  · apply mark8 col reg no sub (by omega) (mid (by omega)).1 (mid (by omega)).2
    have z : ((3*A.card-4*24-48 : ℕ) : ℤ) = 3*(A.card:ℤ)-4*24-48 := by omega
    zify
    rw [z]
    have t : 0 ≤ (A.card-702 : ℤ)*(716-A.card) := mul_nonneg (by omega) (by omega)
    linarith only [t,show (A.card:ℤ) ≤ 716 by omega]
  by_cases m730 : A.card ≤ 730
  · apply mark8 col reg no sub (by omega) (big (by omega)).1 (big (by omega)).2
    have z : ((3*A.card-4*23-47 : ℕ) : ℤ) = 3*(A.card:ℤ)-4*23-47 := by omega
    zify
    rw [z]
    have t : 0 ≤ (A.card-717 : ℤ)*(730-A.card) := mul_nonneg (by omega) (by omega)
    linarith only [t,show (A.card:ℤ) ≤ 730 by omega]
  omega
set_option maxHeartbeats 600000 in
theorem Seed.short9 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 9)
    (sub : A ⊆ sat G U) (half : 2*A.card ≤ (sat G U).card)
    (cap : cross G A (sat G U \ A) ≤ 24) : A.card < 165 := by
  by_contra! a
  let D := sat G U
  let B := D \ A
  have b : B ⊆ D := sdiff_subset
  have sz : B.card + A.card = D.card := card_sdiff_add_card_eq_card sub
  have hi := (s.firstTwo reg eq (by decide) (by decide) sub half cap).2
  have pay : price16 col U ≤ 47 := by simp [price16,offer,eq,fee];exact (lowRange _).2
  have bud := s.budget reg
  have su : U.card ≤ (sat G U).card := card_le_card subSat
  have l := s.compare reg sub a (by unfold B D at *;omega)
  have r := s.compare reg b (by unfold B D at *;omega) (by unfold B D at *;omega)
  simp only [offer,eq,fee,show ¬9 ≤ 8 by decide,if_false,true_or,if_true] at l r
  have h : boundary G A + boundary G B ≤ 95 := by
    have := splitCut reg sub
    unfold B D at *;omega
  have ex (X : Finset (Fin n)) (xs : X ⊆ D) (lim : 165 ≤ X.card)
      (up : X.card ≤ 730) (v : boundary G X ≤ 49) (o : cross G X Dᶜ ≤ 25)
      (m : 702 ≤ X.card → boundary G X ≤ 48 ∧ cross G X Dᶜ ≤ 24) :
      717 ≤ X.card ∧ (47 < boundary G X ∨ 23 < cross G X Dᶜ) := by
    by_contra! j
    apply medium_Medium9 reg no eq xs lim up v o m
    intro w
    specialize j w
    omega
  have x : boundary G A = cross G A B + cross G A Dᶜ := by
    have t := exitEq G sub
    unfold inward at t
    have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [de] at t
    exact t
  have y : boundary G B = cross G A B + cross G B Dᶜ := by
    have t := exitEq G b
    unfold inward at t
    have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [de,show D \ B = A by exact Finset.sdiff_sdiff_eq_self sub, swapCross] at t
    exact t
  change low16 B.card < boundary G B at r
  change low16 A.card < boundary G A at l
  change 2*A.card ≤ D.card at half
  change cross G A B ≤ 24 at cap
  have sum : boundary G A + boundary G B ≤ 47 + 2*cross G A B := by
    have := splitCut reg sub
    unfold B D at *;omega
  have j := ex A sub a (by omega) (by have := lowRange B.card;omega)
    (by have := lowRange B.card;omega) (by intro lg;unfold low16 at r;split_ifs at r <;> omega)
  unfold low16 at r
  split_ifs at r <;> try omega
  have z := ex B b (by omega) (by omega) (by omega) (by omega) (by intro;omega)
  omega
end Alpine

-- Layers9
noncomputable section
open Classical
lemma stagePool9 {V : Type} {G : SimpleGraph V} {R T : Finset V} {j h : ℕ} {p : List V} (small : j < h) (m : p ∈ Grove.stage G R T j) : p ∈ Grove.pool G R T h := Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr small,m⟩
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (b : ShortTree G col S R T i k f)
variable (nine : k = 9)
include b nine
lemma ShortTree.short9 {U : Finset (List (Fin n))} (sub : U ⊆ pool G R T j)
    (endp : ∀ p ∈ U, tip p = v) (size : j ≤ 5) : U.card * (7-j) ≤ k := by
  have data (w : ↥U) := b.word (sub w.property)
  unfold fromRoot at data
  choose pos root m e path using data
  have len (w : ↥U) := (poolInfo b.sub (sub w.property)).2.1
  have last (w : ↥U) : w.val.getLast? = some v :=
    (tipSpec (path w)).trans (congrArg some (endp _ w.property))
  let a : Arrivals G T f col (↥U) j :=
    ⟨pos,root,fun w => w.val,b.cyc,b.out,fun w => b.sub (m w),e,
     fun u w => (b.color (m u)).trans (b.color (m w)).symm,
     fun w => toBall (path w) (len w),fun u w => (last u).trans (last w).symm,
     fun _ _ _ eq => Subtype.ext eq⟩
  have := b.hi
  have := b.lo
  have m := a.shortBound b.no b.anchor b.mem b.off (by omega) (by omega)
  rw [Fintype.card_coe] at m
  omega
lemma ShortTree.atThird9 (v : Fin n) : (wordsAt G R T 2 v).card ≤ 2 := by
  have sm : wordsAt G R T 2 v ⊆ pool G R T 3 := by
    intro w hw
    exact stagePool9 (by decide : 2 < 3) (mem_filter.mp hw).1
  have := b.short9 nine sm (fun _ m => (mem_filter.mp m).2) (by decide)
  omega
lemma ShortTree.four9 (v : Fin n) : (wordsAt G R T 3 v).card ≤ 3 := by
  have := b.short9 nine (U:=wordsAt G R T 3 v)
    (fun _ m => inPool (by decide : 3 < 4) (mem_filter.mp m).1)
    (fun _ m => (mem_filter.mp m).2) (by decide)
  omega
lemma ShortTree.fiveCap9 (v : Fin n) : (wordsAt G R T 4 v).card ≤ 4 := by
  have := b.short9 nine (U:=wordsAt G R T 4 v)
    (fun _ m => pool5 (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2) (by decide)
  omega
end Alpine
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (b : ShortTree G col S R T i k f)
variable (nine : k = 9)
include b nine
lemma ShortTree.paths9 (vz : v ∈ sites G R T 2) :
    (wordsAt G R T 2 v).card = 1 + flag (doubles G R T) v := by
  have := hasWord vz
  have := b.atThird9 nine v
  have e : v ∈ doubles G R T ↔ (wordsAt G R T 2 v).card = 2 := by
    simp [doubles,wordsAt,vz]
  unfold flag
  simp only [e]
  split <;> omega
lemma ShortTree.totalPaths9 :
    (stage G R T 2).card = (sites G R T 2).card + (doubles G R T).card := by
  have inc : ∀ p ∈ stage G R T 2, tip p ∈ sites G R T 2 :=
    fun _ h => mem_image_of_mem _ h
  have e := sum_fiberwise_of_maps_to inc (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [← e]
  change ∑ x ∈ sites G R T 2, (wordsAt G R T 2 x).card = _
  rw [sum_congr rfl (fun _ h => b.paths9 nine h), sum_add_distrib,
      sumFlag (show doubles G R T ⊆ sites G R T 2 from filter_subset _ _)]
  simp
lemma ShortTree.neighbors9 (be : B = ((T \ R) \ sites G R T 0) \ sites G R T 1)
    (we : W = B.filter fun x => col x = i) (vz : v ∈ sites G R T 2) :
    (nbr G W v).card = (nbr G B v).card ∧
    (nbr G B v).card + (nbr G Tᶜ v).card + flag (doubles G R T) v = 2 := by
  have vi := b.other (.inr rfl) vz
  have eq : nbr G W v = nbr G B v := by
    ext x
    simp only [we,nbr,mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    have := col.valid h.2
    omega
  refine ⟨congrArg card eq,?_⟩
  let Y := sites G R T 1
  have dj : Disjoint B Y := by rw [be];exact disjoint_sdiff_self_left
  have e : nbr G (B ∪ Y) v = nbr G T v := by
    have vt := (mem_sdiff.mp (b.sitesIn (by decide) vz)).1
    have yt : Y ⊆ T := (b.sitesIn (by decide : 1 < 4)).trans sdiff_subset
    have bt : B ⊆ T := by rw [be]; exact sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
    refine Subset.antisymm (filter_subset_filter _ (union_subset bt yt)) ?_
    intro x h
    obtain ⟨xt,vx⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem_union.mpr ?_,vx⟩
    by_cases xy : x ∈ Y
    · exact .inr xy
    left
    rw [be]
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨xt,?_⟩,?_⟩,xy⟩
    · intro xr
      exact disjoint_right.mp (b.apart (by decide : 0 ≠ 2) (by decide)) vz
        (mem_image.mpr ⟨[x,v],inStage.mpr ⟨x,xr,prepend vx.symm vt vx.ne
          (mem_singleton_self _)⟩,rfl⟩)
    intro xx
    have := b.other (.inl rfl) xx
    have := col.valid vx
    omega
  have t := degreeSplit b.reg T v
  rw [← e,nb_union G v dj] at t
  have h : (nbr G Y v).card = 1 + flag (doubles G R T) v :=
    (b.parentCount vz).trans (b.paths9 nine vz)
  omega
end Alpine
end
end

-- Trace9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k h l : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v x : Fin n}
    {a c : Fin (2*k)} [Nonempty (Fin n)]
def trace9 (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) (f : Fin (2*k) ↪ Fin n)
    (a : Fin (2*k)) (l : ℕ) (p : List (Fin n)) :=
  ∃ u ∈ R, G.Adj (f a) u ∧ p ∈ routes G T l (f a) u
omit [NeZero (2*k)] in
lemma trace9.prev (hp : trace9 G R T f a (l+1) p) :
    trace9 G R T f a l p.dropLast ∧ G.Adj (tip p) (tip p.dropLast) ∧
    p.dropLast ++ [tip p] = p := by
  obtain ⟨u,ur,e,r⟩ := hp
  obtain ⟨s,w,z,t,b,ad⟩ := Grove.shorten r
  refine ⟨⟨u,ur,e,s⟩,by simpa [tip,t,b] using ad,?_⟩
  obtain ⟨r',rfl⟩ := List.getLast?_eq_some_iff.mp t
  simp [tip]
omit [NeZero (2*k)] in
lemma trace9.extend (hp : trace9 G R T f a (l+1) p) (xt : x ∈ T)
    (adj : G.Adj (tip p) x) (ok : tip p.dropLast ≠ x) :
    trace9 G R T f a (l+2) (p ++ [x]) := by
  obtain ⟨u,ur,e,r⟩ := hp
  refine ⟨u,ur,e,extendWord r xt adj ?_⟩
  intro q _ eq
  have t := congrArg List.dropLast eq
  simp only [List.dropLast_concat] at t
  rwa [t]
variable (b : ShortTree G col S R T i k f)
include b
omit [Nonempty (Fin n)] in
lemma ShortTree.trace (m : p ∈ stage G R T h) : ∃ a, trace9 G R T f a (h+1) p := by
  obtain ⟨u,ur,r⟩ := inStage.mp m
  obtain ⟨a,e⟩ := b.source ur
  exact ⟨a,u,ur,e,useSpoke (b.out a) r⟩
lemma ShortTree.tipIn (m : trace9 G R T f a h p) : tip p ∈ T := by
  obtain ⟨u,ur,_,r⟩ := m
  exact (shape r (b.sub ur)).2 (tipMem (tipSpec r))
omit [Nonempty (Fin n)] in
lemma ShortTree.position (hp : trace9 G R T f a h p) (hq : trace9 G R T f c l p) :
    a = c := by
  obtain ⟨u,ur,e,r⟩ := hp
  obtain ⟨v,vr,g,t⟩ := hq
  obtain ⟨w,rfl⟩ := starts r
  obtain ⟨z,eq⟩ := starts t
  have uv := (List.cons.inj eq).1
  subst v
  have free := disjoint_left.mp b.off (b.sub ur)
  exact f.injective (b.anchor.indep e.symm g.symm (fun h => free (h.mpr (b.mem a)))
    (fun h => free (h.mpr (b.mem c))))
lemma ShortTree.separate (hp : trace9 G R T f a h p) (hq : trace9 G R T f c l q)
    (sm : h ≤ 7) (low : l ≤ 7) (eq : tip p = tip q) (ne : p ≠ q) :
    14 ≤ (c-a).val+h+l ∧ (c-a).val+h+l+14 ≤ 2*k+2*(h+l) := by
  obtain ⟨u,ur,e,r⟩ := hp
  obtain ⟨v,vr,g,t⟩ := hq
  have last := (tipSpec r).trans ((congrArg some eq).trans (tipSpec t).symm)
  have diff : a ≠ c := by
    rintro rfl
    have sameY := b.anchor.indep e g (fun h => disjoint_left.mp b.off (b.sub ur) (h.mp (b.mem a)))
      (fun h => disjoint_left.mp b.off (b.sub vr) (h.mp (b.mem a)))
    subst v
    exact ne (same (forest_of_no_ring col (b.no univ)) (mem_univ _) e
      (globalBall (toBall r le_rfl) sm) (globalBall (toBall t le_rfl) low) last)
  have hit : Meeting G T f a c u v p q h l :=
    ⟨b.cyc,diff,b.out,b.sub ur,b.sub vr,e,g,r,t,last⟩
  have := hit.girth col b.no
  have := hit.swap.girth col b.no
  have := gaps a c diff
  omega
end Alpine
end

-- Triple9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k h l : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v x : Fin n}
    {a c : Fin (2*k)} [Nonempty (Fin n)]
variable {d : Fin (2*k)} {r : List (Fin n)}
variable (b : ShortTree G col S R T i k f) (nine : k = 9)
include b nine
lemma ShortTree.offset (hp : trace9 G R T f a 4 p) (hq : trace9 G R T f c 4 q)
    (hr : trace9 G R T f d 4 r) (eq : tip p = tip q) (e : tip p = tip r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    (c-a).val = 6 ∧ (d-a).val = 12 ∨ (c-a).val = 12 ∧ (d-a).val = 6 := by
  have := b.separate hp hq (by decide) (by decide) eq pq
  have := b.separate hp hr (by decide) (by decide) e pr
  rcases le_total (c-a) (d-a) with h|h
  · have u := b.separate hq hr (by decide) (by decide) (eq.symm.trans e) qr
    rw [show d-c = (d-a)-(c-a) from (sub_sub_sub_cancel_right _ _ _).symm,Fin.sub_val_of_le h] at u
    omega
  have u := b.separate hr hq (by decide) (by decide) (e.symm.trans eq) qr.symm
  rw [show c-d = (c-a)-(d-a) from (sub_sub_sub_cancel_right _ _ _).symm,Fin.sub_val_of_le h] at u
  omega
lemma ShortTree.carry (hp : trace9 G R T f a 4 p) (m : p ∈ wordsAt G R T 3 v)
    (large : 3 ≤ (wordsAt G R T 3 v).card) (o : ℕ) (oo : o = 6 ∨ o = 12) :
    ∃ (c : Fin (2*k)) (q : List (Fin n)), (c-a).val = o ∧
      trace9 G R T f c 6 (q ++ [tip p.dropLast,tip p.dropLast.dropLast]) ∧ tip q = tip p := by
  obtain ⟨q,hq,nq⟩ := exists_mem_ne (show 1 < (wordsAt G R T 3 v).card by omega) p
  obtain ⟨r,rr,no⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset _).card < (wordsAt G R T 3 v).card by
      rw [card_pair nq.symm];omega)
  simp at no
  obtain ⟨c,hc⟩ := b.trace (mem_filter.mp hq).1
  obtain ⟨d,hd⟩ := b.trace (mem_filter.mp rr).1
  have eq := (mem_filter.mp m).2.trans (mem_filter.mp hq).2.symm
  have e := (mem_filter.mp m).2.trans (mem_filter.mp rr).2.symm
  suffices h : ∀ {w : Fin (2*k)} {s : List (Fin n)}, trace9 G R T f w 4 s →
      tip p = tip s → (w-a).val = o → ∃ (c : Fin (2*k)) (q : List (Fin n)), (c-a).val = o ∧
      trace9 G R T f c 6 (q ++ [tip p.dropLast,tip p.dropLast.dropLast]) ∧ tip q = tip p by
    have j := b.offset nine hp hc hd eq e nq.symm (Ne.symm no.1) (Ne.symm no.2)
    by_cases z : (c-a).val = o
    · exact h hc eq z
    exact h hd e (by omega)
  intro w s hs same six
  obtain ⟨p3,pz,ep⟩ := hp.prev
  obtain ⟨p2,zy,ez⟩ := p3.prev
  have diff : tip s.dropLast ≠ tip p.dropLast := by
    intro t
    have ne : p.dropLast ≠ s.dropLast := by
      intro id
      have := b.position (id ▸ p3) hs.prev.1
      rw [this,sub_self] at six
      simp at six
      omega
    have := b.separate p3 hs.prev.1 (by decide) (by decide) t.symm ne
    omega
  have fwd := hs.extend (b.tipIn p3) (same ▸ pz) diff
  refine ⟨w,s,six,?_,same.symm⟩
  have ne : tip p ≠ tip p.dropLast.dropLast := by
    intro t
    have h := b.separate hp p2 (by decide) (by decide) t (by
      intro id
      obtain ⟨x,u,_,ax⟩ := hp
      obtain ⟨y,v,_,ay⟩ := p2
      have lx := (shape ax (b.sub u)).1
      have ly := (shape ay (b.sub v)).1
      rw [id] at lx
      omega)
    simp [sub_self] at h
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using fwd.extend (b.tipIn p2) (by simpa [tip] using zy) (by simpa [← same] using ne)
end Alpine
end

-- Debit9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k h l : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v x : Fin n}
    {a c : Fin (2*k)} [Nonempty (Fin n)]
variable {d : Fin (2*k)} {r : List (Fin n)}
variable (b : ShortTree G col S R T i k f) (nine : k = 9)
omit [NeZero (2*k)] [Nonempty (Fin n)] in
lemma priorStage (hp : p ∈ stage G R T (h+1)) : p.dropLast ∈ stage G R T h := by
  obtain ⟨u,ur,t⟩ := inStage.mp hp
  exact inStage.mpr ⟨u,ur,(Grove.shorten t).1⟩
include b nine
lemma ShortTree.noRepeat (hp : p ∈ wordsAt G R T 3 v)
    (hx : 3 ≤ (wordsAt G R T 3 v).card) (hq : q ∈ wordsAt G R T 3 x)
    (hy : 3 ≤ (wordsAt G R T 3 x).card) (eq : p.dropLast.dropLast = q.dropLast.dropLast) :
    p = q := by
  obtain ⟨a,ap⟩ := b.trace (mem_filter.mp hp).1
  obtain ⟨c,cq⟩ := b.trace (mem_filter.mp hq).1
  have same := b.position (eq ▸ ap.prev.1.prev.1) cq.prev.1.prev.1
  subst c
  obtain ⟨d,r,dr,ar,er⟩ := b.carry nine ap hp hx 6 (.inl rfl)
  obtain ⟨g,s,gs,as',es⟩ := b.carry nine cq hq hy 6 (.inl rfl)
  have sg := sub_left_inj.mp (show d-a = g-a from Fin.ext (dr.trans gs.symm))
  subst g
  rw [eq] at ar
  have id : r ++ [tip p.dropLast,tip q.dropLast.dropLast] =
      s ++ [tip q.dropLast,tip q.dropLast.dropLast] := by
    by_contra neq
    have := b.separate ar as' (by decide) (by decide) (by simp [tip]) neq
    simp at this
  have h : r = s ∧ tip p.dropLast = tip q.dropLast := by
    have := congrArg List.reverse id
    simpa [and_comm] using this
  have z := ap.prev.2.2
  rw [← ap.prev.1.prev.2.2,eq,h.2,← er,h.1,es,cq.prev.1.prev.2.2,cq.prev.2.2] at z
  exact z.symm
lemma ShortTree.noMix (hp : p ∈ wordsAt G R T 3 v)
    (hx : 3 ≤ (wordsAt G R T 3 v).card) (hq : q ∈ stage G R T 2)
    (dbl : doubledAt G R T q) (eq : p.dropLast.dropLast = q.dropLast) : False := by
  obtain ⟨a,ap⟩ := b.trace (mem_filter.mp hp).1
  obtain ⟨c,cq⟩ := b.trace hq
  have same := b.position (eq ▸ ap.prev.1.prev.1) cq.prev.1
  subst c
  obtain ⟨r,m,ne,t⟩ := dbl
  obtain ⟨g,gr⟩ := b.trace m
  have sep := b.separate cq gr (by decide) (by decide) t.symm ne.symm
  obtain ⟨d,s,sd,ds,es⟩ := b.carry nine ap hp hx (if (g-a).val ≤ 9 then 6 else 12) (by split <;> simp)
  have far : tip r.dropLast ≠ tip q.dropLast := by
    intro e
    have z := b.injectSite le_rfl (priorStage m) (priorStage hq) e
    apply ne
    exact (gr.prev.2.2.symm.trans (by rw [z,t])).trans cq.prev.2.2
  have ret := gr.extend (b.tipIn cq.prev.1) (t.symm ▸ cq.prev.2.1) far
  have neq : s ++ [tip p.dropLast,tip p.dropLast.dropLast] ≠ r ++ [tip q.dropLast] := by
    intro id
    obtain ⟨u,ur,_,l⟩ := ds
    obtain ⟨w,wr,_,j⟩ := ret
    have ll := (shape l (b.sub ur)).1
    rw [id] at ll
    have lj := (shape j (b.sub wr)).1
    omega
  have gap := b.separate ds ret (by decide) (by decide) (by simp [tip,eq]) neq
  rw [show g-d = (g-a)-(d-a) from (sub_sub_sub_cancel_right _ _ _).symm] at gap
  rcases le_total (d-a) (g-a) with h|h
  · rw [Fin.sub_val_of_le h] at gap
    split at sd <;> omega
  have back := b.separate ret ds (by decide) (by decide) (by simp [tip,eq]) neq.symm
  rw [show d-g = (d-a)-(g-a) from (sub_sub_sub_cancel_right _ _ _).symm,Fin.sub_val_of_le h] at back
  split at sd <;> omega
end Alpine
end

-- Partners9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (b : ShortTree G col S R T i k f)
include b
lemma ShortTree.partner9 (nine : k = 9) {a : Fin (2*k)} (ur : u ∈ R) (au : G.Adj (f a) u)
    (hp : p ∈ routes G T 3 u u) (dbl : doubledAt G R T p) :
    ∃ (l : Fin (2*k)) (v : Fin n) (s : List (Fin n)), v ∈ R ∧ G.Adj (f l) v ∧
      8 ≤ (l-a).val ∧ (l-a).val ≤ 10 ∧ s ∈ routes G T 5 (f l) v ∧
      s.getLast? = p[1]? ∧ u :: s.reverse.take 3 = p := by
  obtain ⟨q,hq,ne,eq⟩ := dbl
  obtain ⟨v,vr,pq⟩ := inStage.mp hq
  obtain ⟨l,lv⟩ := b.source vr
  have lp : p ∈ routes G T 3 (f a) u := useSpoke (b.out a) hp
  have lq : q ∈ routes G T 3 (f l) v := useSpoke (b.out l) pq
  have last := (tipSpec lp).trans ((congrArg some eq.symm).trans (tipSpec lq).symm)
  have diff : a ≠ l := by
    rintro rfl
    have e := b.anchor.indep au lv (fun h => disjoint_left.mp b.off (b.sub ur) (h.mp (b.mem a)))
      (fun h => disjoint_left.mp b.off (b.sub vr) (h.mp (b.mem a)))
    subst v
    exact ne (same (forest_of_no_ring col (b.no univ)) (mem_univ _) au
      (globalBall (toBall lq le_rfl) (by decide)) (globalBall (toBall lp le_rfl) (by decide)) last.symm)
  have meet : Meeting G T f a l u v p q 3 3 := ⟨b.cyc,diff,b.out,b.sub ur,b.sub vr,au,lv,lp,lq,last⟩
  have := meet.girth col b.no
  have := meet.swap.girth col b.no
  have := gaps a l diff
  have := b.hi
  obtain ⟨x,y,z,rfl,xt,yt,zt,ux,xy,yz,yu,zx⟩ := triple hp
  obtain ⟨r,s,t,rfl,rt,st,_,vr',rs,st',sv,tr⟩ := triple pq
  have tz : t = z := by simpa [tip] using eq
  subst t
  have neq : y ≠ s := by
    intro same'
    subst s
    have left : [u,x,y] ∈ stage G R T 1 := inStage.mpr
      ⟨u,ur,prepend ux xt ux.ne.symm (prepend xy yt yu (mem_singleton_self _))⟩
    have right : [v,r,y] ∈ stage G R T 1 := inStage.mpr
      ⟨v,vr,prepend vr' rt vr'.ne.symm (prepend rs yt sv (mem_singleton_self _))⟩
    have h := b.injectSite (by decide : 1 ≤ 1) right left (by simp [tip])
    apply ne
    simpa using congrArg (fun w => w ++ [z]) h
  refine ⟨l,v,[v,r,s,z,y,x],vr,lv,by omega,by omega,?_,rfl,rfl⟩
  exact prepend vr' rt (fun h => b.out l (h ▸ rt))
    (prepend rs st sv (prepend st' zt tr (prepend yz.symm yt neq
      (prepend xy.symm xt (Ne.symm zx) (mem_singleton_self _)))))
lemma ShortTree.pairNine (nine : k = 9) (ur : u ∈ R) (hp : p ∈ routes G T 3 u u)
    (hq : q ∈ routes G T 3 u u) (dp : doubledAt G R T p) (dq : doubledAt G R T q)
    (eq : p[1]? = q[1]?) :
    p = q := by
  obtain ⟨a,au⟩ := b.source ur
  obtain ⟨l,v,s,vr,lv,lo,hi,sv,es,p'⟩ := b.partner9 nine ur au hp dp
  obtain ⟨m,w,t,wr,mw,low,high,tw,et,q'⟩ := b.partner9 nine ur au hq dq
  have ends := es.trans (eq.trans et.symm)
  have agree : l = m := by
    by_contra diff
    have meet : Meeting G T f l m v w s t 5 5 :=
      ⟨b.cyc,diff,b.out,b.sub vr,b.sub wr,lv,mw,sv,tw,ends⟩
    have := meet.girth col b.no
    have := meet.swap.girth col b.no
    have left : l-m = (l-a)-(m-a) := (sub_sub_sub_cancel_right _ _ _).symm
    have right : m-l = (m-a)-(l-a) := (sub_sub_sub_cancel_right _ _ _).symm
    rcases le_total (l-a) (m-a) with h|h
    · have h' := meet.girth col b.no
      rw [right,Fin.sub_val_of_le h] at h'
      omega
    have h' := meet.swap.girth col b.no
    rw [left,Fin.sub_val_of_le h] at h'
    omega
  subst m
  have e := b.anchor.indep lv mw (fun h => disjoint_left.mp b.off (b.sub vr) (h.mp (b.mem l)))
    (fun h => disjoint_left.mp b.off (b.sub wr) (h.mp (b.mem l)))
  subst w
  have e := same (forest_of_no_ring col (b.no univ)) (mem_univ _) lv
    (globalBall (toBall sv le_rfl) (by decide)) (globalBall (toBall tw le_rfl) (by decide)) ends
  rw [← p',← q',e]
theorem ShortTree.doubles9 (nine : k = 9) :
    2*(doubles G R T).card ≤ cross G R T := by
  let Z := doubles G R T
  let W := (stage G R T 2).filter fun p => tip p ∈ Z
  have inc : ∀ p ∈ W, tip p ∈ Z := fun _ h => (mem_filter.mp h).2
  have cnt : W.card = 2*Z.card := by
    have e := sum_fiberwise_of_maps_to inc (fun _ => (1:ℕ))
    have cnt (z) (hz : z ∈ Z) : (W.filter fun p => tip p = z).card = 2 := by
      have eq : (W.filter fun p => tip p = z) = (stage G R T 2).filter fun p => tip p = z := by
        ext p
        simp only [W,mem_filter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩⟩
      rw [eq]; exact (mem_filter.mp hz).2
    simp only [sum_const,smul_eq_mul,mul_one] at e
    rw [← e,sum_const_nat cnt,mul_comm]
  have dp (p) (hp : p ∈ W) : doubledAt G R T p := by
    have c := (mem_filter.mp (inc _ hp)).2
    obtain ⟨q,hq,ne⟩ := exists_mem_ne (show 1 <
      ((stage G R T 2).filter fun q => tip q = tip p).card by omega) p
    exact ⟨q,(mem_filter.mp hq).1,ne,(mem_filter.mp hq).2⟩

  have map (p) (hp : p ∈ W) :
      ∃ u ∈ R, ∃ v, p ∈ routes G T 3 u u ∧ p[1]? = some v ∧ [u,v] ∈ stage G R T 0 := by
    obtain ⟨u,ur,h⟩ := inStage.mp (mem_filter.mp hp).1
    obtain ⟨v,a,c,rfl,vt,_,_,uv,_⟩ := triple h
    exact ⟨u,ur,v,h,rfl,inStage.mpr ⟨u,ur,prepend uv vt uv.ne.symm (mem_singleton_self _)⟩⟩
  choose! u ur v t using map
  have le : W.card ≤ (stage G R T 0).card := by
    refine card_le_card_of_injOn (fun p => [u p,v p]) (fun p hp => (t _ hp).2.2) ?_
    intro p hp q hq e
    have r := (List.cons.inj e).1
    have s := (List.cons.inj (List.cons.inj e).2).1
    exact b.pairNine nine (ur _ hp) (t _ hp).1 (r.symm ▸ (t _ hq).1)
      (dp _ hp) (dp _ hq) ((t _ hp).2.1.trans (s.symm ▸ (t _ hq).2.1.symm))
  rw [startCount] at le
  change 2*Z.card ≤ _
  omega
end Alpine
end

-- Charge9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k h l : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v x : Fin n}
    {a c : Fin (2*k)} [Nonempty (Fin n)]
variable {d : Fin (2*k)} {r : List (Fin n)}
omit [NeZero (2*k)] in
lemma chargePaths {V : Finset (Fin n)} (num : ∀ z ∈ V, (wordsAt G R T h z).card = l) :
    ((stage G R T h).filter (fun p => tip p ∈ V)).card = l*V.card := by
  let W := (stage G R T h).filter (fun p => tip p ∈ V)
  have inc : ∀ p ∈ W, tip p ∈ V := fun _ h => (mem_filter.mp h).2
  have e := sum_fiberwise_of_maps_to inc (fun _ => (1:ℕ))
  have cnt (z) (hz : z ∈ V) : (W.filter fun p => tip p = z).card = l := by
    have eq : (W.filter fun p => tip p = z) = wordsAt G R T h z := by
      ext p
      simp only [W,wordsAt,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.symm ▸ hz⟩,h.2⟩⟩
    rw [eq]; exact num z hz
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [← e,sum_const_nat cnt,mul_comm]
omit [NeZero (2*k)] in
lemma dub9 (_hp : p ∈ stage G R T 2) (m : tip p ∈ doubles G R T) :
    doubledAt G R T p := by
  have c := (mem_filter.mp m).2
  obtain ⟨q,hq,ne⟩ := exists_mem_ne (show 1 <
    ((stage G R T 2).filter fun q => tip q = tip p).card by omega) p
  exact ⟨q,(mem_filter.mp hq).1,ne,(mem_filter.mp hq).2⟩
variable (b : ShortTree G col S R T i k f) (nine : k = 9)
include b nine
lemma ShortTree.exclusive9 {W : Finset (Fin n)} (wt : W ⊆ T)
    (off : Disjoint W (sites G R T 1)) (wv : v ∈ W)
    (big : 3 ≤ (wordsAt G R T 3 v).card) (m : x ∈ doubles G R T) (adj : G.Adj v x) :
    False := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp m).1
  obtain ⟨u,ur,t⟩ := inStage.mp hp
  have w : p ++ [v] ∈ wordsAt G R T 3 v := by
    refine mem_filter.mpr ⟨inStage.mpr ⟨u,ur,extendWord t (wt wv) adj.symm ?_⟩,by simp [tip]⟩
    intro q hq _ he
    exact disjoint_left.mp off wv (mem_image.mpr ⟨q,inStage.mpr ⟨u,ur,hq⟩,he⟩)
  exact b.noMix nine w big hp (dub9 hp m) (by simp)
theorem ShortTree.charge9 {V : Finset (Fin n)}
    (num : ∀ z ∈ V, (wordsAt G R T 3 z).card = 3) :
    3*V.card + 2*(doubles G R T).card ≤ (stage G R T 1).card := by
  let Z := doubles G R T
  let J := (stage G R T 2).filter (fun p => tip p ∈ Z)
  let K := (stage G R T 3).filter (fun p => tip p ∈ V)
  let F := fun (p : List (Fin n)) => p.dropLast.dropLast
  have triple (p) (hp : p ∈ K) : p ∈ wordsAt G R T 3 (tip p) ∧
      3 ≤ (wordsAt G R T 3 (tip p)).card :=
    ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩,(num _ (mem_filter.mp hp).2).ge⟩
  have sub : K.image F ∪ J.image List.dropLast ⊆ stage G R T 1 := by
    refine union_subset (image_subset_iff.mpr fun p hp => ?_) (image_subset_iff.mpr fun p hp => ?_)
    · exact priorStage (priorStage (mem_filter.mp hp).1)
    exact priorStage (mem_filter.mp hp).1
  have dj : Disjoint (K.image F) (J.image List.dropLast) := by
    apply Finset.disjoint_left.mpr
    intro z hk hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    obtain ⟨q,hq,eq⟩ := mem_image.mp hj
    obtain ⟨t,l⟩ := triple p hp
    obtain ⟨g,u⟩ := mem_filter.mp hq
    exact b.noMix nine t l g (dub9 g u) eq.symm
  have inj : Set.InjOn F K := by
    intro p hp q hq eq
    exact b.noRepeat nine (triple p hp).1 (triple p hp).2 (triple q hq).1 (triple q hq).2 eq
  have jnj : Set.InjOn List.dropLast (J : Set (List (Fin n))) := by
    intro p hp q hq eq
    obtain ⟨g,m⟩ := mem_filter.mp (show p ∈ J from hp)
    obtain ⟨e,l⟩ := mem_filter.mp (show q ∈ J from hq)
    obtain ⟨u,ur,pr⟩ := inStage.mp g
    obtain ⟨v,vr,qr⟩ := inStage.mp e
    obtain ⟨x,y,z,rfl,_⟩ := Canopy.triple pr
    obtain ⟨w,j,r,rfl,_⟩ := Canopy.triple qr
    simp at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact b.pairNine nine ur pr qr (dub9 g m) (dub9 e l) rfl
  have le := card_le_card sub
  have nj : J.card = 2*Z.card := chargePaths (fun _ m => (mem_filter.mp m).2)
  have nk : K.card = 3*V.card := chargePaths num
  rw [card_union_of_disjoint dj,card_image_of_injOn inj,card_image_of_injOn jnj,nj,nk] at le
  exact le
end Alpine
end

-- Pressure9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (b : ShortTree G col S R T i k f)
variable (nine : k = 9)
include b nine
lemma ShortTree.pressure9 (wt : W ⊆ T) (off : Disjoint W (sites G R T 1))
    (ez : Z = sites G R T 2) (hj : H ⊆ doubles G R T) (wW : w ∈ W) :
    (nbr G Z w).card + (nbr G H w).card ≤ (wordsAt G R T 3 w).card := by
  have hz : H ⊆ Z := by rw [ez];exact hj.trans (filter_subset _ _)
  have nh : nbr G H w ⊆ nbr G Z w := filter_subset_filter (G.Adj w) hz
  have t := grow (U:=Z) (wt wW) (disjoint_left.mp off wW)
  have h (z) (m : z ∈ nbr G Z w) :
      1 + flag (nbr G H w) z ≤ (wordsAt G R T 2 z).card := by
    obtain ⟨zz,wz⟩ := mem_filter.mp m
    rw [b.paths9 nine (ez ▸ zz)]
    by_cases h : z ∈ H
    · simp [flag,h,wz,nbr,hj h]
    simp [flag,h,nbr]
  have s := (sum_le_sum h).trans t
  rw [sum_add_distrib,sumFlag nh] at s
  simpa using s
lemma ShortTree.spread9 (bt : B ⊆ T) (off : Disjoint W (sites G R T 1))
    (ez : Z = sites G R T 2) (hj : H ⊆ doubles G R T) (zv : Z ⊆ V)
    (ev : V = B.filter fun x => col x ≠ i) (ew : W = B.filter fun x => col x = i) :
    ∃ t, 3*t+2*(doubles G R T).card ≤ (stage G R T 1).card ∧
    cross G Z W + cross G H W ≤ 2*W.card+t ∧
    3*t+cross G H W ≤ cross G Z W ∧
    cross G Z W + 3*cross G H W ≤ 4*(V \ Z).card + 2*cross G W Bᶜ + 3*t := by
  let E := V \ Z
  let mass := fun w => (nbr G Z w).card + (nbr G H w).card
  have wt : W ⊆ T := by rw [ew];exact (filter_subset _ _).trans bt
  have vt : V ⊆ T := by rw [ev];exact (filter_subset _ _).trans bt
  have hz : H ⊆ Z := by rw [ez];exact hj.trans (filter_subset _ _)
  have hit {w} (h : w ∈ W) := b.pressure9 nine wt off ez hj h
  let P := W.filter fun w => mass w = 3
  have ps : P ⊆ W := filter_subset _ _
  have top (w) (m : w ∈ W) : mass w ≤ 3 := (hit m).trans (b.four9 nine w)
  have ex (w) (m : w ∈ W) : mass w = 3 → (nbr G H w).card = 0 := by
    intro full
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨t,a⟩ := mem_filter.mp hx
    exact b.exclusive9 nine wt off m (full ▸ hit m) (hj t) a
  have cost : 3*P.card+2*(doubles G R T).card ≤ (stage G R T 1).card := by
    apply b.charge9 nine
    intro w hw
    have low : mass w ≤ (wordsAt G R T 3 w).card := hit (ps hw)
    rw [(mem_filter.mp hw).2] at low
    exact le_antisymm (b.four9 nine w) low
  rw [swapCross G Z W,swapCross G H W]
  refine ⟨P.card,cost,?_,?_,?_⟩
  · have s (w) (m : w ∈ W) : mass w ≤ 2 + flag P w := by
      have := top w m
      simp only [flag,P,mem_filter,m,true_and]
      split_ifs <;> omega
    have r := sum_le_sum s
    unfold mass at r
    rw [sum_add_distrib,sum_add_distrib,sumFlag ps,sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm W.card] at r
    exact r
  · have s (w) (m : w ∈ W) : 3*flag P w + (nbr G H w).card ≤ (nbr G Z w).card := by
      by_cases hi : w ∈ P
      · have j := (mem_filter.mp hi).2
        have := ex w m j
        rw [show flag P w = 1 by simp [flag,hi]]
        unfold mass at j;omega
      rw [show flag P w = 0 by simp [flag,hi],mul_zero,zero_add]
      exact card_le_card (filter_subset_filter _ hz)
    have r := sum_le_sum s
    rw [sum_add_distrib,← mul_sum,sumFlag ps] at r
    exact r
  have traffic : ∑ w ∈ W, (nbr G E w).card * mass w ≤ E.card*4 := by
    refine totalSide G W E 4 mass ?_
    intro x hx
    obtain ⟨xv,xz⟩ := mem_sdiff.mp hx
    have g := (grow (U:=W) (vt xv) (show x ∉ sites G R T 2 by rw [← ez]; exact xz)).trans
      (b.fiveCap9 nine x)
    exact (sum_le_sum (fun w h => hit (mem_filter.mp h).1)).trans g
  have pay (w) (m : w ∈ W) :
      (nbr G Z w).card + 3*(nbr G H w).card ≤
      (nbr G E w).card * mass w + 2*(nbr G Bᶜ w).card + 3*flag P w := by
    have wi := (mem_filter.mp (ew ▸ m : w ∈ B.filter fun x => col x = i)).2
    have eq : nbr G B w = nbr G V w := by
      ext x
      simp only [ev,nbr,mem_filter]
      exact ⟨fun h => ⟨⟨h.1,fun e => col.valid h.2 (wi.trans e.symm)⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    have h := degreeSplit b.reg B w
    have div : (nbr G V w).card = (nbr G Z w).card + (nbr G E w).card := by
      rw [← nb_union G w disjoint_sdiff_self_right,union_sdiff_of_subset zv]
    rw [eq,div] at h
    have le : (nbr G H w).card ≤ (nbr G Z w).card := card_le_card (filter_subset_filter _ hz)
    have upper := top w m
    by_cases three : mass w = 3
    · have h0 := ex w m three
      rw [show flag P w = 1 by simp [flag,P,m,three],three]
      unfold mass at three;omega
    by_cases zero : mass w = 0
    · unfold mass at zero;omega
    by_cases one : mass w = 1
    · rw [one,mul_one]
      unfold mass at one
      omega
    rw [show mass w = 2 by omega]
    unfold mass at zero one upper three
    omega
  have result := sum_le_sum pay
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sumFlag ps] at result
  rw [mul_comm 4]
  exact result.trans (Nat.add_le_add_right (Nat.add_le_add_right traffic _) _)
end Alpine
end

-- Width9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
omit [NeZero (2*k)] [Nonempty (Fin n)] in
lemma trimLayer9 {J : Finset (Fin n)} {m d : ℕ}
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (zb : Z ⊆ B) (jz : J ⊆ Z)
    (cap : boundary G B+d ≤ 2*m)
    (size : m = Z.card+J.card)
    (out : ∀ v ∈ Z, (nbr G Tᶜ v).card ≤ 1)
    (adj : ∀ v ∈ Z, (nbr G W v).card = (nbr G B v).card ∧
      (nbr G B v).card + (nbr G Tᶜ v).card + flag J v = 2) :
    ∃ (H P : Finset (Fin n)) (a : ℕ), P ⊆ Z ∧ H ⊆ J ∧ H.card+a = J.card ∧ a ≤ cross G Z Tᶜ ∧
    (B \ P).card+J.card+cross G Z Tᶜ = B.card+a ∧
    boundary G (B \ P)+d+J.card+cross G Z Tᶜ+a ≤ 2*m ∧
    cross G Z Bᶜ = m+cross G Z Tᶜ ∧
    cross G Z W+J.card+cross G Z Tᶜ = 2*Z.card ∧ cross G H W = H.card ∧
    a = (J ∩ Z.filter (fun v => (nbr G Tᶜ v).card = 1)).card := by
  let E := Z.filter fun v => (nbr G Tᶜ v).card = 1
  let P := J ∪ E
  let H := J \ E
  let a := J.card - H.card
  have ez : E ⊆ Z := filter_subset _ _
  have pz : P ⊆ Z := union_subset jz ez
  have pb := pz.trans zb
  have hj : H ⊆ J := sdiff_subset
  have ja : H.card+a = J.card := Nat.add_sub_of_le (card_le_card hj)
  have ep : E ⊆ P := subset_union_right
  have jp : J ⊆ P := subset_union_left
  have pc : P.card = H.card+E.card := by
    have e : P = H ∪ E := by ext; simp [P,H]
    rw [e,card_union_of_disjoint disjoint_sdiff_self_left]
  have cost (v) (s : v ∈ Z) : (nbr G Tᶜ v).card = flag E v := by
    have := out v s
    simp only [flag,E,mem_filter,s,true_and]
    split <;> omega
  have z : cross G Z Tᶜ = E.card := (sum_congr rfl cost).trans (sumFlag ez)
  have sum (X : Finset (Fin n)) (xs : X ⊆ Z) (ex : E ⊆ X) (jx : J ⊆ X) :
      cross G X B + E.card + J.card = 2*X.card := by
    have h := sum_congr (s₁:=X) rfl (fun v hv => (adj v (xs hv)).2)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sumFlag jx] at h
    rw [sum_congr rfl (fun v hv => cost v (xs hv)),sumFlag ex,mul_comm X.card] at h
    exact h
  have cut := cutErase reg pb
  have sz := card_sdiff_add_card_eq_card pb
  have rem := sum P pz ep jp
  have big := sum Z Subset.rfl ez jz
  have all : cross G Z B + cross G Z Bᶜ = Z.card*3 := by
    rw [← splitCross _ _ disjoint_compl_right,union_compl]
    simp [cross,degree reg]
  have zw : cross G Z W = cross G Z B := sum_congr rfl fun v h => (adj v h).1
  have := card_le_card jp
  refine ⟨H,P,a,pz,hj,ja,by omega,by omega,by omega,by omega,by omega,?b,?a⟩
  case a =>
    have := card_sdiff_add_card_inter J E
    change (J \ E).card + _ = _ at this
    change (J \ E).card + a = J.card at ja
    change a = (J ∩ E).card
    omega
  have one (v) (hv : v ∈ H) : (nbr G W v).card = 1 := by
    obtain ⟨j,e⟩ := mem_sdiff.mp hv
    have s := jz j
    obtain ⟨eq,h⟩ := adj v s
    rw [cost v s,show flag E v = 0 by simp [flag,e],show flag J v = 1 by simp [flag,j]] at h
    omega
  unfold cross
  rw [sum_const_nat one,mul_one]
set_option maxHeartbeats 1000000 in
lemma ShortTree.width9 (b : ShortTree G col S R T i k f) (nine : k = 9) {m d j z : ℕ}
    (be : B = ((T \ R) \ sites G R T 0) \ sites G R T 1)
    (ez : Z = sites G R T 2) (sz : m = (stage G R T 2).card)
    (jj : j = (doubles G R T).card) (zz : z = cross G Z Tᶜ)
    (cap : boundary G B+d ≤ 2*m)
    (out : ∀ v ∈ Z, (nbr G Tᶜ v).card ≤ 1) :
    ∃ (C : Finset (Fin n)) (a w t : ℕ), a ≤ j ∧ a ≤ z ∧
      C.card+j+z = B.card+a ∧ boundary G C+d+j+z+a ≤ 2*m ∧
      3*t+2*j ≤ (stage G R T 1).card ∧ 3*t+4*j+z ≤ 2*m+a ∧
      2*m ≤ 2*w+2*j+z+a+t ∧ 4*m+z+2*d+4*w ≤ 4*B.card+4*j+3*a+3*t ∧
      d+2*z+6*w ≤ 3*B.card ∧ m+w ≤ B.card+j ∧ z+2*j ≤ m+a ∧
      a = (doubles G R T ∩ Z.filter (fun v => (nbr G Tᶜ v).card = 1)).card := by
  let V := B.filter fun x => col x ≠ i
  let W := B.filter fun x => col x = i
  have vb : V ⊆ B := filter_subset _ _
  have wb : W ⊆ B := filter_subset _ _
  have bt : B ⊆ T := by rw [be];exact sdiff_subset.trans (sdiff_subset.trans sdiff_subset)
  have zv : Z ⊆ V := by
    intro v h
    rw [ez] at h
    refine mem_filter.mpr ⟨?_,b.other (.inr rfl) h⟩
    rw [be]
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨b.sitesIn (by decide) h,
      disjoint_right.mp (b.apart (by decide : 0 ≠ 2) (by decide)) h⟩,
      disjoint_right.mp (b.apart (by decide : 1 ≠ 2) (by decide)) h⟩
  have jz : doubles G R T ⊆ Z := by rw [ez];exact filter_subset _ _
  have size : m = Z.card + (doubles G R T).card := by rw [sz,ez,b.totalPaths9 nine]
  obtain ⟨H,P,a,pz,hj,ja,le,cnt,cut,ex,zw,hw,aa⟩ := trimLayer9 b.reg (zv.trans vb) jz cap size out
    (fun v h => b.neighbors9 nine be (W:=W) rfl (ez ▸ h))
  have off : Disjoint W (sites G R T 1) := by
    apply Disjoint.mono_left wb
    rw [be]
    exact disjoint_sdiff_self_left
  obtain ⟨t,cost,spread,level,more⟩ := b.spread9 nine bt off ez hj zv rfl rfl
  have := card_le_card pz
  have := card_sdiff_add_card_eq_card (pz.trans (zv.trans vb))
  have := card_le_card zv
  obtain ⟨total,bd,diff⟩ := colorSides col i b.reg (V:=V) (W:=W) (B:=B) rfl rfl
  have sub := crossSub G zv (Subset.rfl : Bᶜ ⊆ Bᶜ)
  have rem := card_sdiff_add_card_eq_card zv
  exact ⟨B \ P,a,W.card,t,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,aa⟩
end Alpine
end

-- Prune9
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A T X Y L K R : Finset (Fin n)}
lemma leaves9 (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : Y ⊆ A) :
    let P := leavesAt G A Y
    boundary G (A \ P) + P.card ≤ boundary G A ∧
    boundary G (A \ P) + 2*Y.card ≤ boundary G A + cross G Y A := by
  intro P
  have ps : P ⊆ Y := filter_subset _ _
  have cs := cutErase reg (ps.trans sub)
  have f : cross G P A ≤ P.card*1 := sum_le_card_nsmul P _ 1 (fun _ m => (mem_filter.mp m).2)
  have u : (Y \ P).card * 2 ≤ cross G (Y \ P) A := by
    rw [← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v h
    obtain ⟨m,off⟩ := mem_sdiff.mp h
    exact le_of_not_gt fun t => off (mem_filter.mpr ⟨m,by omega⟩)
  have count := card_sdiff_add_card_eq_card ps
  have cut : cross G Y A = cross G P A + cross G (Y \ P) A := by
    rw [← splitLeft _ _ disjoint_sdiff_self_right,union_sdiff_of_subset ps]
  omega
lemma sumDegree9 (reg : ∀ x, (G.neighborSet x).ncard = 3) (X T : Finset (Fin n)) :
    cross G X T + cross G X Tᶜ = 3*X.card := by
  rw [← splitCross _ _ disjoint_compl_right,union_compl]
  simp [cross,degree reg,mul_comm]
lemma chargeFirst9 (reg : ∀ x, (G.neighborSet x).ncard = 3) (_xs : X ⊆ L)
    (ys : Y ⊆ L) (at' : A ⊆ T) (lt : L ⊆ A)
    (lr : L = T \ R) (parent : ∀ v ∈ X, ∃ u ∈ R, G.Adj v u) (rt : R ⊆ T)
    (exit1 : ∀ v ∈ X, (nbr G Tᶜ v).card ≤ 1) (num : Y.card + cross G X Tᶜ = 2*X.card)
    (prev : ∀ v ∈ Y, ∃ u ∈ X, G.Adj v u) :
    (leavesAt G A X).card ≤ cross G (leavesAt G A X) Y := by
  let P := leavesAt G A X
  have ps : P ⊆ X := filter_subset _ _
  have yt := ys.trans (lt.trans at')
  have d : Y.card ≤ cross G X Y := by
    rw [swapCross,← mul_one Y.card,← Nat.nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro v h
    obtain ⟨u,m,e⟩ := prev v h
    exact card_pos.mpr ⟨u,mem_filter.mpr ⟨m,e⟩⟩
  have c : cross G (X \ P) Y + cross G (X \ P) Tᶜ ≤ (X \ P).card * 2 := by
    unfold cross
    rw [← sum_add_distrib]
    apply sum_le_card_nsmul
    intro v h
    obtain ⟨u,m,e⟩ := parent v (mem_sdiff.mp h).1
    have off : u ∉ Y := fun t => (mem_sdiff.mp (lr ▸ ys t : u ∈ T \ R)).2 m
    have := hasParent yt (show ∃ u ∈ T, u ∉ Y ∧ G.Adj v u from ⟨u,rt m,off,e⟩)
    have := degreeSplit reg T v
    omega
  have out : cross G P Tᶜ ≤ P.card*1 := sum_le_card_nsmul P _ 1 (fun v m => exit1 v (ps m))
  have split (B) : cross G X B = cross G P B + cross G (X \ P) B := by
    rw [← splitLeft _ _ disjoint_sdiff_self_right,union_sdiff_of_subset ps]
  have := split Y
  have := split Tᶜ
  have := card_sdiff_add_card_eq_card ps
  change P.card ≤ cross G P Y
  omega
lemma pruneKeep9 (reg : ∀ x, (G.neighborSet x).ncard = 3) (xs : X ⊆ L)
    (ys : Y ⊆ L) (xy : Disjoint X Y) (at' : A ⊆ T)
    (ka : K = doubleRoot G R L) (al : A = L ∪ K)
    (lr : L = T \ R) (parent : ∀ v ∈ X, ∃ u ∈ R, G.Adj v u) (rt : R ⊆ T)
    (exit1 : ∀ v ∈ X, (nbr G Tᶜ v).card ≤ 1) (num : Y.card + cross G X Tᶜ = 2*X.card)
    (prev : ∀ v ∈ Y, ∃ u ∈ X, G.Adj v u) :
    ∃ B, (A \ X) \ Y ⊆ B ∧ boundary G B + cross G Y Tᶜ ≤ boundary G A + Y.card ∧ B.card ≤ A.card ∧ boundary G B + A.card ≤ boundary G A + B.card ∧
      boundary G B + cross G X Tᶜ ≤ boundary G A + 2*K.card ∧
      boundary G B + 2*cross G X Tᶜ + cross G Y Tᶜ ≤ boundary G A + 4*K.card + Y.card := by
  let P := leavesAt G A X
  let Q := leavesAt G (A \ P) Y
  have lt : L ⊆ A := by rw [al];exact subset_union_left
  have px : P ⊆ X := filter_subset _ _
  have pa := px.trans (xs.trans lt)
  have yt : Y ⊆ A \ P := fun _ h => mem_sdiff.mpr ⟨lt (ys h),fun t => disjoint_right.mp xy h (px t)⟩
  have qa : Q ⊆ A \ P := (show Q ⊆ Y from filter_subset _ _).trans yt
  have pay : cross G X Tᶜ ≤ P.card+2*K.card := firstLeaves reg xs at' ka al lr parent rt exit1
  have mass : P.card ≤ cross G P Y := chargeFirst9 reg xs ys at' lt lr parent rt exit1 num prev
  rw [swapCross] at mass
  have cy : cross G Y P + cross G Y (A \ P) ≤ cross G Y T := by
    rw [← splitCross _ _ disjoint_sdiff_self_right,union_sdiff_of_subset pa]
    exact crossSub G Subset.rfl at'
  have := sumDegree9 reg Y T
  have f : boundary G (A \ P) + P.card ≤ boundary G A := (leaves9 reg (xs.trans lt)).1
  obtain ⟨a,b⟩ := leaves9 reg yt
  have u := card_sdiff_add_card_eq_card pa
  have v := card_sdiff_add_card_eq_card qa
  refine ⟨(A \ P) \ Q,sdiff_subset_sdiff (sdiff_subset_sdiff Subset.rfl px) (filter_subset _ _),?_⟩
  unfold Q at *
  omega
end Alpine

-- Sparse9
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D U V X : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
lemma exterior9 (reg : ∀ v, (G.neighborSet v).ncard = 3) (D : Finset (Fin n)) :
    cross G (inner G D) Dᶜ = 0 := by
  unfold cross
  refine sum_eq_zero fun x m => ?_
  have := (mem_filter.mp m).2
  have := degreeSplit reg D x
  omega
lemma cutLayer9 (reg : ∀ v, (G.neighborSet v).ncard = 3) (D : Finset (Fin n)) :
    let I := inner G D
    let P := D \ I
    boundary G I = cross G I P ∧ boundary G D = cross G P Dᶜ ∧
    boundary G I + boundary G D + cross G P P = 3*P.card := by
  intro I P
  have sub : I ⊆ D := filter_subset _ _
  have dj : Disjoint I P := disjoint_sdiff_self_right
  have de : I ∪ P = D := union_sdiff_of_subset sub
  have a : boundary G I = cross G I P := by
    rw [splitOuter16 G sub];change _ + cross G (inner G D) Dᶜ = _
    rw [exterior9 reg,add_zero]
  have b : boundary G D = cross G P Dᶜ := by
    rw [outsideEdges]
    have := splitLeft G Dᶜ dj
    rw [de,show cross G I Dᶜ = 0 from exterior9 reg D,zero_add] at this
    exact this
  have c := sumDegree9 reg P D
  have e := splitCross G P dj
  rw [de,swapCross G P I] at e
  omega
lemma depthSave9 (reg : ∀ v, (G.neighborSet v).ncard = 3) (D : Finset (Fin n)) :
    let I := inner G D
    let E := inner G I
    boundary G E + boundary G I ≤ 3*(I \ E).card := by
  intro I E
  have := (cutLayer9 reg I).2.2
  change boundary G E + boundary G I + cross G (I \ E) (I \ E) = 3*(I \ E).card at this
  omega
theorem clear9 (reg : ∀ v, (G.neighborSet v).ncard = 3) (no : long G 7)
    (eq : rank16 col D = 9) (off : ¬ ordinary16 G D 9) :
    ∀ m ≤ 18, ¬ ringIn G (inner G (inner G D)) m := by
  intro m le r
  by_cases sm : m ≤ 16
  · have l := rankRegular col reg no (k:=8) sm (D:=D) r
    omega
  obtain ⟨j,e⟩ := evenRing col r
  rw [show m = 2*9 by omega] at r
  obtain ⟨_,f,t,adj⟩ := r
  refine off ⟨f,adj,?_⟩
  intro v hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  exact t a
set_option maxHeartbeats 900000 in
lemma Seed.spread9 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 9) (off : ¬ ordinary16 G (sat G U) 9)
    (lo : 660 ≤ U.card) (hi : U.card ≤ 896) :
    let D := sat G U
    let I := inner G D
    let E := inner G I
    2*boundary G D ≤ (I \ E).card + 1 := by
  intro D I E
  by_contra! h
  have inc : U.card ≤ D.card := card_le_card subSat
  have bud := s.budget reg
  simp only [price16,offer,eq,fee,show ¬9 ≤ 8 by decide,if_false,true_or,if_true] at bud
  change boundary G D + D.card ≤ _ at bud
  have f : ∀ x y : ℕ, y < x → x ≤ E.card → boundary G E ≤ y →
      total (3*(x-y)) (3*x-y) 9 ≤ E.card*(3*x-y) := by
    intro x y den small cp
    apply moore col reg (by omega) den (by rw [mul_comm _ x];exact Nat.mul_le_mul small cp)
    exact clear9 reg no eq off
  have a : D.card ≤ I.card + boundary G D := (layer reg D).2.1
  have iz : E ⊆ I := filter_subset _ _
  have size := card_sdiff_add_card_eq_card iz
  have sm := card_le_card (show E ⊆ D from iz.trans (filter_subset _ _))
  have b : I.card ≤ E.card + boundary G I := (layer reg I).2.1
  have cut : boundary G E + boundary G I ≤ 3*(I \ E).card := depthSave9 reg D
  have slack : boundary G E + E.card ≤ boundary G D + D.card :=
    ((layer reg I).2.2.2).trans (layer reg D).2.2.2
  by_cases x : U.card < 731
  · rw [low16,if_neg (by omega),if_pos x] at bud
    have cert : jumps 9 180 820 776 524
        [525,526,528,530,533,537,542,549,560,576,598,627,673,905] = true := by decide
    have v : 776 < E.card := jumps.sound (C:=boundary G E) cert (by omega) (by omega) (by omega) f
    omega
  rw [low16,if_neg (by omega),if_neg x] at bud
  have cert : jumps 9 184 988 943 592 [602,615,632,659,700,755,819,946] = true := by decide
  have v : 943 < E.card := jumps.sound (C:=boundary G E) cert (by omega) (by omega) (by omega) f
  omega
end Alpine

-- Repeat9
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D U V X : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
def separated9 (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :=
  ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → 0 < (nbr G Dᶜ x).card → (nbr G Dᶜ y).card = 0
def sparse9 (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) :=
  separated9 G D ∧ ∀ X ⊆ D, cross G X (D \ inner G D) + cross G X Dᶜ ≤ X.card+1
lemma crossFree9 (reg : ∀ v, (G.neighborSet v).ncard = 3) (D : Finset (Fin n))
    (thin : 2*boundary G D ≤ (inner G D \ inner G (inner G D)).card + 1) :
    cross G (D \ inner G D) (D \ inner G D) = 0 := by
  let I := inner G D
  let P := D \ I
  have a : D.card ≤ I.card + boundary G D := (layer reg D).2.1
  have c := card_sdiff_add_card_eq_card (show I ⊆ D from filter_subset _ _)
  have size := card_sdiff_add_card_eq_card (show inner G I ⊆ I from filter_subset _ _)
  have b := (layer reg I).2.1
  have cut : boundary G I + boundary G D + cross G P P = 3*P.card := (cutLayer9 reg D).2.2
  change 2*boundary G D ≤ (I \ inner G I).card + 1 at thin
  change cross G P P = 0
  have le : cross G P P ≤ 1 := by unfold P at *;omega
  by_contra! h
  obtain ⟨x,hx,p⟩ : ∃ x ∈ P, 0 < (nbr G P x).card := by
    by_contra! hn
    exact h (sum_eq_zero (fun x m => Nat.eq_zero_of_le_zero (hn x m)))
  obtain ⟨y,t⟩ := card_pos.mp p
  obtain ⟨hy,e⟩ := mem_filter.mp t
  have f : 0 < (nbr G P y).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,e.symm⟩⟩
  have u := crossSub G (show ({x,y} : Finset _) ⊆ P from
    insert_subset hx (singleton_subset_iff.mpr hy)) (Subset.rfl : P ⊆ P)
  unfold cross at u
  rw [sum_pair e.ne] at u
  change _ ≤ cross G P P at u
  omega
lemma spreadToSparse (reg : ∀ v, (G.neighborSet v).ncard = 3) (D : Finset (Fin n))
    (thin : 2*boundary G D ≤ (inner G D \ inner G (inner G D)).card + 1) :
    sparse9 G D := by
  let I := inner G D
  let E := inner G I
  let P := D \ I
  have no : cross G P P = 0 := crossFree9 reg D thin
  have free : separated9 G D := by
    have mem (x) (hx : x ∈ D) (l : 0 < (nbr G Dᶜ x).card) : x ∈ P := by
      refine mem_sdiff.mpr ⟨hx,fun m => ?_⟩
      have := (mem_filter.mp m).2
      have := degreeSplit reg D x
      omega
    intro x hx y hy adj px
    by_contra! py
    have a := mem x hx px
    have b := mem y hy (by omega)
    have := crossSub G (singleton_subset_iff.mpr a) (Subset.rfl : P ⊆ P)
    rw [no] at this
    simp [cross] at this
    exact (card_pos.mpr (show (nbr G P x).Nonempty from
      ⟨y,mem_filter.mpr ⟨b,adj⟩⟩)).ne (by simp [this])
  refine ⟨free,?_⟩
  intro X xd
  have hi : I ⊆ D := filter_subset _ _
  have ei : E ⊆ I := filter_subset _ _
  have tot : cross G D Iᶜ = boundary G I + boundary G D := by
    have e : Iᶜ = P ∪ Dᶜ := by ext v;simp [P];grind
    have dc : cross G D P = boundary G I := by
      have t := splitLeft G P (show Disjoint I P from disjoint_sdiff_self_right)
      rw [show I ∪ P = D from union_sdiff_of_subset hi,no,add_zero] at t
      exact t.trans (cutLayer9 reg D).1.symm
    rw [e,splitCross G D (disjoint_compl_right.mono_left sdiff_subset),dc,← outsideEdges]
  have low : (D \ X).card ≤ cross G (D \ X) Iᶜ + E.card := by
    have s := card_le_card (show (D \ X) ∩ E ⊆ E from inter_subset_right)
    have cnt := card_sdiff_add_card_inter (D \ X) E
    have u : ((D \ X) \ E).card ≤ cross G (D \ X) Iᶜ := by
      apply le_trans _ (crossSub G (sdiff_subset (s:=D \ X) (t:=E)) Subset.rfl)
      rw [← mul_one ((D \ X) \ E).card,← Nat.nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro v m
      obtain ⟨h,off⟩ := mem_sdiff.mp m
      by_contra! fail
      have := degreeSplit reg I v
      have iv : v ∈ I := by
        have l : (nbr G I v).card ≤ (nbr G D v).card := card_le_card (filter_subset_filter _ hi)
        have := smallNbr reg D v
        exact mem_filter.mpr ⟨(mem_sdiff.mp h).1,by omega⟩
      exact off (mem_filter.mpr ⟨iv,by omega⟩)
    omega
  have split := splitLeft G Iᶜ (show Disjoint X (D \ X) from disjoint_sdiff_self_right)
  rw [union_sdiff_of_subset xd,tot] at split
  have cnt := card_sdiff_add_card_eq_card xd
  have l := card_sdiff_add_card_eq_card ei
  have a : D.card ≤ I.card + boundary G D := (layer reg D).2.1
  have h : boundary G I + I.card ≤ boundary G D + D.card := (layer reg D).2.2.2
  change 2*boundary G D ≤ (I \ E).card + 1 at thin
  change cross G X P + cross G X Dᶜ ≤ _
  rw [← splitCross _ _ (disjoint_compl_right.mono_left sdiff_subset),
    show P ∪ Dᶜ = Iᶜ by ext v; simp [P]; grind]
  omega
end Alpine

-- Delete9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k d pay t : ℕ} {G : SimpleGraph (Fin n)} {D S T U A J : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def tier9 (m t pay : ℕ) :=
  (pay = 0 ∧ (m < 660 ∨ 897 ≤ m)) ∨
  (pay = 1 ∧ 660 ≤ m ∧ m ≤ 896 ∧ t < 70) ∨
  (pay = 2 ∧ 660 ≤ m ∧ m ≤ 896 ∧ 70 ≤ t)
lemma Seed.delete9 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 9)
    (tier : tier9 U.card t pay) (small : t ≤ 164)
    (sub : A ⊆ sat G U) (pos : 0 < A.card) (sm : A.card ≤ t+2) :
    cross G A (sat G U)ᶜ < cross G A (sat G U \ A)+pay := by
  have := s.size reg no
  have := card_sdiff_add_card_inter U A
  have := card_le_card (show U ∩ A ⊆ A from inter_subset_right)
  have keep : 165 ≤ (U \ A).card := by omega
  have dec := deltaCut reg (D:=sat G U) rfl sub
  by_cases lt : (U \ A).card < U.card
  · have u := s.cut
    have v := s.compare reg (sdiff_subset.trans subSat) keep lt
    simp [price16,offer,eq,fee] at u v
    unfold tier9 at tier
    unfold low16 at u v
    split_ifs at u v <;> omega
  have e := eq_of_subset_of_card_le (show U \ A ⊆ U from sdiff_subset) (le_of_not_gt lt)
  have off : A \ U = A := by
    ext x
    have f (m : x ∈ U) : x ∉ A :=
      (mem_sdiff.mp (show x ∈ U \ A by rwa [e])).2
    simp;tauto
  rw [e,off] at dec
  omega
theorem activeWitness9 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (all : roots G col i S ⊆ D)
    (lim : ∀ v ∈ D, 2 ≤ (nbr G D v).card)
    (b : Shore G col D S T i k d) :
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let F := farLinks G col i S T
    let _p := cross G R (D ∩ T)
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    ∃ J, Disjoint A J ∧ J ⊆ D ∩ T ∧ J.card ≤ cross G J A ∧
      J.card ≤ cross G J Dᶜ ∧ J.card ≤ (poor G D (roots G col i S) 1).card ∧ 3*(k-d) + F ≤ k + J.card + r := by
  intro R L F p r A
  let Q := roots G col i S
  let J := Q.filter fun x => (x ∈ D ∧ (nbr G L x).card = 1) ∧ (nbr G T x).card = 2
  have diff (x) (q : x ∈ Q) : (nbr G T x).card ≤ (nbr G L x).card + (nbr G Dᶜ x).card := by
    have free := rootFree (G:=G) (col:=col) (i:=i) (R:=Q)
      (fun v hv => (root_mem hv).2.1) q
    have inc : nbr G T x ⊆ nbr G L x ∪ nbr G Dᶜ x := by
      intro y hy
      obtain ⟨yt,edge⟩ := mem_filter.mp hy
      by_cases yd : y ∈ D
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨yd,yt⟩,free y edge⟩,edge⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr yd,edge⟩)
    exact (card_le_card inc).trans (card_union_le _ _)
  have count : cross G Q T ≤ k + J.card + r := by
    have sz : (∑ _x ∈ Q, (1:ℕ)) = k := by simp [Q,b.number]
    have qe : R = Q := inter_eq_left.mpr all
    unfold r
    rw [qe]
    unfold J doubleRoot cross
    rw [← sz,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have := forward reg (col:=col) (i:=i) rfl b.off x hx
    have := diff x hx
    have := degreeSplit reg D x
    have := lim x (all hx)
    have := all hx
    have bound : (nbr G L x).card ≤ (nbr G T x).card :=
      card_le_card (filter_subset_filter _ (sdiff_subset.trans inter_subset_right))
    split_ifs <;> grind
  have total : cross G Q T = 3*(k-d) + F := b.firstSteps reg rfl
  have step (x) (hx : x ∈ J) : x ∈ Q ∧ x ∈ D ∧ (nbr G L x).card = 1 ∧
      (nbr G T x).card = 2 := by
    obtain ⟨q,⟨m,a⟩,t⟩ := mem_filter.mp hx
    exact ⟨q,m,a,t⟩
  have jt : J ⊆ D ∩ T := fun x hx =>
    mem_inter.mpr ⟨(step x hx).2.1,b.contains (step x hx).1⟩
  have jl : Disjoint L J := Finset.disjoint_left.mpr fun x hx j =>
    (mem_sdiff.mp hx).2 (step x j).1
  have jk : Disjoint (doubleRoot G R L) J := by
    apply Finset.disjoint_left.mpr
    intro x hx j
    have : (nbr G L x).card = 2 := (mem_filter.mp hx).2
    have := (step x j).2.2.1
    omega
  refine ⟨J,disjoint_union_left.mpr ⟨jl,jk⟩,jt,?_,?_,?_,by omega⟩
  · have one : cross G J L = J.card := by
      rw [cross,sum_const_nat (fun x hx => (step x hx).2.2.1),mul_one]
    exact one.ge.trans (crossSub G Subset.rfl subset_union_left)
  · have e : (∑ _x ∈ J, (1:ℕ)) = J.card := by simp
    rw [← e]
    apply sum_le_sum
    intro x hx
    obtain ⟨q,_,one,two⟩ := step x hx
    have := diff x q
    omega
  · apply card_le_card
    intro x hx
    obtain ⟨q,_,one,two⟩ := step x hx
    refine mem_filter.mpr ⟨q,fun m => ?_⟩
    have : (nbr G D x).card = 3 := (mem_filter.mp m).2
    have := degreeSplit reg D x
    have := diff x q
    omega
lemma adjustCut9 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (off : Disjoint A J) (sub : A ∪ J ⊆ D) (near : J.card ≤ cross G J A)
    (out : J.card ≤ cross G J Dᶜ)
    (strict : cross G (A ∪ J) Dᶜ < cross G (A ∪ J) (D \ (A ∪ J)) + pay) :
    cross G A Dᶜ + J.card < cross G A (D \ A)+pay := by
  have joined := joinCut16 reg off
  rw [swapCross G A J] at joined
  have ext : cross G (A ∪ J) Dᶜ = cross G A Dᶜ + cross G J Dᶜ := by
    rw [swapCross,splitCross G _ off,swapCross G _ A,swapCross G _ J]
  have := boundary_eq reg J
  have := splitOuter16 G sub
  have := splitOuter16 G (subset_union_left.trans sub)
  omega
end Alpine
end

-- Sites9
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k : ℕ} [NeZero (2*k)] [Nonempty (Fin n)]
    {G : SimpleGraph (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {D S R T X Y Z : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n}
omit [NeZero (2*k)] [Nonempty (Fin n)] in
lemma exitGroup9 (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sub : X ⊆ D) (one : ∀ v ∈ X, (nbr G Tᶜ v).card ≤ 1)
    (same : ∀ v ∈ X, nbr G Tᶜ v = nbr G Dᶜ v) :
    let E := X.filter fun v => (nbr G Tᶜ v).card = 1
    E ⊆ D \ inner G D ∧ E.card = cross G X Tᶜ := by
  intro E
  constructor
  · intro v h
    obtain ⟨vx,ex⟩ := mem_filter.mp h
    rw [same v vx] at ex
    refine mem_sdiff.mpr ⟨sub vx,fun t => ?_⟩
    have := (mem_filter.mp t).2
    have := degreeSplit reg D v
    omega
  unfold E cross
  rw [card_filter]
  apply sum_congr rfl
  intro v m
  have := one v m
  split_ifs <;> omega
set_option maxHeartbeats 850000 in
lemma ShortTree.sparseSites (b : ShortTree G col S R T i k f) (nine : k = 9)
    (td : T ⊆ D) (sp : sparse9 G D) (ex : X = sites G R T 0)
    (ey : Y = sites G R T 1) (ez : Z = sites G R T 2)
    (low : ∀ v ∈ X, (nbr G Tᶜ v).card ≤ 1) (high : ∀ v ∈ Z, (nbr G Tᶜ v).card ≤ 1)
    (first : ∀ v ∈ X, nbr G Tᶜ v = nbr G Dᶜ v)
    (third : ∀ v ∈ Z, nbr G Tᶜ v = nbr G Dᶜ v)
    (count : Y.card + cross G X Tᶜ = 2*X.card) :
    cross G X Tᶜ + cross G Y Dᶜ + cross G Z Tᶜ +
      (doubles G R T ∩ Z.filter (fun v => (nbr G Tᶜ v).card = 1)).card ≤ Y.card + 1 := by
  let L := X.filter fun v => (nbr G Tᶜ v).card = 1
  let H := Z.filter fun v => (nbr G Tᶜ v).card = 1
  have xt : X ⊆ T := by rw [ex];exact (b.sitesIn (by decide)).trans sdiff_subset
  have yt : Y ⊆ T := by rw [ey];exact (b.sitesIn (by decide)).trans sdiff_subset
  have zt : Z ⊆ T := by rw [ez];exact (b.sitesIn (by decide)).trans sdiff_subset
  have hx : L ⊆ X := filter_subset _ _
  have hz : H ⊆ Z := filter_subset _ _
  have lx : L ⊆ D \ inner G D ∧ L.card = cross G X Tᶜ := exitGroup9 b.reg (xt.trans td) low first
  have hZ : H ⊆ D \ inner G D ∧ H.card = cross G Z Tᶜ := exitGroup9 b.reg (zt.trans td) high third
  have lower : cross G X Tᶜ ≤ cross G L Y := by
    have yl : Y.card ≤ cross G X Y := by
      rw [swapCross,← mul_one Y.card,← Nat.nsmul_eq_mul,← sum_const]
      apply sum_le_sum
      intro v h
      obtain ⟨u,t,edge⟩ := parentSite (ey ▸ h : v ∈ sites G R T 1)
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨ex ▸ t,edge⟩⟩
    have oth : cross G (X \ L) Y ≤ (X \ L).card * 2 := by
      apply sum_le_card_nsmul
      intro v h
      obtain ⟨u,t,edge⟩ := firstSite (ex ▸ (mem_sdiff.mp h).1 : v ∈ sites G R T 0)
      have off : u ∉ Y := fun m => (mem_sdiff.mp
        (b.sitesIn (by decide) (ey ▸ m : u ∈ sites G R T 1))).2 t
      have := hasParent yt (show ∃ u ∈ T, u ∉ Y ∧ G.Adj v u from ⟨u,b.sub t,off,edge⟩)
      have := smallNbr b.reg T v
      omega
    have spl := splitLeft G Y (show Disjoint L (X \ L) from disjoint_sdiff_self_right)
    rw [union_sdiff_of_subset hx] at spl
    have := card_sdiff_add_card_eq_card hx
    omega
  have upper : cross G H Y = H.card + (doubles G R T ∩ H).card := by
    have e (v) (m : v ∈ H) : (nbr G Y v).card = 1 + flag (doubles G R T ∩ H) v := by
      have t : v ∈ sites G R T 2 := ez ▸ hz m
      rw [ey,b.parentCount t,b.paths9 nine t]
      simp [flag,m]
    rw [cross,sum_congr rfl e,sum_add_distrib,sumFlag inter_subset_right]
    simp
  have dj : Disjoint L H := Disjoint.mono hx hz (by rw [ex,ez];exact b.apart (by decide) (by decide))
  have sub := crossSub G (union_subset lx.1 hZ.1) (Subset.rfl : Y ⊆ Y)
  rw [splitLeft G Y dj,swapCross G _ Y] at sub
  have := sp.2 Y (yt.trans td)
  change _ + (doubles G R T ∩ H).card ≤ _
  rw [swapCross G Y L] at sub
  rw [swapCross G (D \ inner G D) Y] at sub
  omega
end Alpine

-- Bounds9
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
def slack9 (i : ℕ) := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 3, 4, 4, 5, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 26, 27, 29, 32, 33, 35, 38, 40, 43, 46, 49, 52, 55, 58, 62, 66, 71, 77] : List ℕ)[i]?.getD 0
def room9 (m c : ℕ) := ∀ i ≤ 59, c ≤ i → m+2 ≤ c+slack9 i
set_option maxHeartbeats 1500000 in
lemma monoSlack9 {x y : ℕ} (xy : x ≤ y) (hi : y ≤ 59) : slack9 x ≤ slack9 y := by
  have a : ∀ i : Fin 59, slack9 i.val ≤ slack9 (i.val+1) := by decide
  induction y, xy using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih => exact (ih (by omega)).trans (a ⟨y,by omega⟩)
private lemma stop9_Bounds9 {n b u : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 197) (cost : boundary G B ≤ b)
    (seq : List ℕ) (cert : jumps 7 b (197+b) 197 (u+1) seq = true) :
    B.card ≤ u := by
  by_contra! h
  apply sm.not_gt
  apply jumps.sound cert h cost (by omega)
  intro x y den small cap
  apply moore col reg (by omega) den (by rw [mul_comm _ x];exact Nat.mul_le_mul small cap) (no B)
set_option maxHeartbeats 1800000 in
private lemma band16_Bounds9 {n c : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 197) (cost : boundary G B = c)
    (lo : 16 ≤ c) (hi : c ≤ 25) :
    B.card + 2 ≤ c + slack9 c := by
  interval_cases c
  · have t : B.card ≤ 16 := stop9_Bounds9 col reg no sm cost.le [21, 41, 158, 403] (by decide)
    rw [show slack9 16 = 2 by decide];omega
  · have t : B.card ≤ 17 := stop9_Bounds9 col reg no sm cost.le [21, 35, 115, 351] (by decide)
    rw [show slack9 17 = 2 by decide];omega
  · have t : B.card ≤ 18 := stop9_Bounds9 col reg no sm cost.le [21, 29, 70, 246] (by decide)
    rw [show slack9 18 = 2 by decide];omega
  · have t : B.card ≤ 19 := stop9_Bounds9 col reg no sm cost.le [21, 24, 37, 103, 309] (by decide)
    rw [show slack9 19 = 2 by decide];omega
  · have t : B.card ≤ 21 := stop9_Bounds9 col reg no sm cost.le [24, 32, 69, 224] (by decide)
    rw [show slack9 20 = 3 by decide];omega
  · have t : B.card ≤ 23 := stop9_Bounds9 col reg no sm cost.le [27, 39, 94, 271] (by decide)
    rw [show slack9 21 = 4 by decide];omega
  · have t : B.card ≤ 24 := stop9_Bounds9 col reg no sm cost.le [26, 30, 46, 118, 307] (by decide)
    rw [show slack9 22 = 4 by decide];omega
  · have t : B.card ≤ 26 := stop9_Bounds9 col reg no sm cost.le [30, 41, 88, 243] (by decide)
    rw [show slack9 23 = 5 by decide];omega
  · have t : B.card ≤ 27 := stop9_Bounds9 col reg no sm cost.le [29, 32, 43, 88, 235] (by decide)
    rw [show slack9 24 = 5 by decide];omega
  · have t : B.card ≤ 29 := stop9_Bounds9 col reg no sm cost.le [32, 38, 61, 149, 328] (by decide)
    rw [show slack9 25 = 6 by decide];omega
set_option maxHeartbeats 1800000 in
private lemma band26_Bounds9 {n c : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 197) (cost : boundary G B = c)
    (lo : 26 ≤ c) (hi : c ≤ 35) :
    B.card + 2 ≤ c + slack9 c := by
  interval_cases c
  · have t : B.card ≤ 31 := stop9_Bounds9 col reg no sm cost.le [34, 41, 67, 160, 334] (by decide)
    rw [show slack9 26 = 7 by decide];omega
  · have t : B.card ≤ 33 := stop9_Bounds9 col reg no sm cost.le [36, 43, 69, 158, 325] (by decide)
    rw [show slack9 27 = 8 by decide];omega
  · have t : B.card ≤ 34 := stop9_Bounds9 col reg no sm cost.le [36, 39, 49, 84, 194, 355] (by decide)
    rw [show slack9 28 = 8 by decide];omega
  · have t : B.card ≤ 36 := stop9_Bounds9 col reg no sm cost.le [38, 41, 51, 85, 189, 345] (by decide)
    rw [show slack9 29 = 9 by decide];omega
  · have t : B.card ≤ 38 := stop9_Bounds9 col reg no sm cost.le [40, 43, 53, 86, 184, 334] (by decide)
    rw [show slack9 30 = 10 by decide];omega
  · have t : B.card ≤ 40 := stop9_Bounds9 col reg no sm cost.le [42, 45, 54, 84, 170, 311] (by decide)
    rw [show slack9 31 = 11 by decide];omega
  · have t : B.card ≤ 42 := stop9_Bounds9 col reg no sm cost.le [44, 47, 56, 84, 163, 295] (by decide)
    rw [show slack9 32 = 12 by decide];omega
  · have t : B.card ≤ 44 := stop9_Bounds9 col reg no sm cost.le [46, 49, 57, 82, 152, 276] (by decide)
    rw [show slack9 33 = 13 by decide];omega
  · have t : B.card ≤ 46 := stop9_Bounds9 col reg no sm cost.le [48, 51, 59, 83, 149, 267] (by decide)
    rw [show slack9 34 = 14 by decide];omega
  · have t : B.card ≤ 48 := stop9_Bounds9 col reg no sm cost.le [50, 52, 58, 75, 123, 227] (by decide)
    rw [show slack9 35 = 15 by decide];omega
set_option maxHeartbeats 1800000 in
private lemma band36_Bounds9 {n c : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 197) (cost : boundary G B = c)
    (lo : 36 ≤ c) (hi : c ≤ 45) :
    B.card + 2 ≤ c + slack9 c := by
  interval_cases c
  · have t : B.card ≤ 51 := stop9_Bounds9 col reg no sm cost.le [54, 59, 73, 112, 202] (by decide)
    rw [show slack9 36 = 17 by decide];omega
  · have t : B.card ≤ 53 := stop9_Bounds9 col reg no sm cost.le [55, 58, 66, 88, 143, 245] (by decide)
    rw [show slack9 37 = 18 by decide];omega
  · have t : B.card ≤ 56 := stop9_Bounds9 col reg no sm cost.le [59, 65, 80, 120, 205] (by decide)
    rw [show slack9 38 = 20 by decide];omega
  · have t : B.card ≤ 58 := stop9_Bounds9 col reg no sm cost.le [60, 63, 71, 91, 139, 230] (by decide)
    rw [show slack9 39 = 21 by decide];omega
  · have t : B.card ≤ 60 := stop9_Bounds9 col reg no sm cost.le [62, 64, 69, 82, 114, 182, 274] (by decide)
    rw [show slack9 40 = 22 by decide];omega
  · have t : B.card ≤ 63 := stop9_Bounds9 col reg no sm cost.le [65, 68, 75, 92, 132, 210] (by decide)
    rw [show slack9 41 = 24 by decide];omega
  · have t : B.card ≤ 66 := stop9_Bounds9 col reg no sm cost.le [69, 73, 83, 106, 155, 236] (by decide)
    rw [show slack9 42 = 26 by decide];omega
  · have t : B.card ≤ 68 := stop9_Bounds9 col reg no sm cost.le [70, 72, 76, 86, 109, 156, 233] (by decide)
    rw [show slack9 43 = 27 by decide];omega
  · have t : B.card ≤ 71 := stop9_Bounds9 col reg no sm cost.le [73, 75, 80, 91, 116, 164, 238] (by decide)
    rw [show slack9 44 = 29 by decide];omega
  · have t : B.card ≤ 75 := stop9_Bounds9 col reg no sm cost.le [78, 83, 93, 116, 160, 229] (by decide)
    rw [show slack9 45 = 32 by decide];omega
set_option maxHeartbeats 1800000 in
private lemma band46_Bounds9 {n c : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 197) (cost : boundary G B = c)
    (lo : 46 ≤ c) (hi : c ≤ 55) :
    B.card + 2 ≤ c + slack9 c := by
  interval_cases c
  · have t : B.card ≤ 77 := stop9_Bounds9 col reg no sm cost.le [79, 81, 85, 94, 114, 152, 215] (by decide)
    rw [show slack9 46 = 33 by decide];omega
  · have t : B.card ≤ 80 := stop9_Bounds9 col reg no sm cost.le [82, 84, 88, 96, 113, 146, 202] (by decide)
    rw [show slack9 47 = 35 by decide];omega
  · have t : B.card ≤ 84 := stop9_Bounds9 col reg no sm cost.le [86, 88, 92, 100, 118, 150, 203] (by decide)
    rw [show slack9 48 = 38 by decide];omega
  · have t : B.card ≤ 87 := stop9_Bounds9 col reg no sm cost.le [89, 91, 94, 100, 113, 137, 178, 233] (by decide)
    rw [show slack9 49 = 40 by decide];omega
  · have t : B.card ≤ 91 := stop9_Bounds9 col reg no sm cost.le [93, 95, 98, 105, 119, 143, 183, 235] (by decide)
    rw [show slack9 50 = 43 by decide];omega
  · have t : B.card ≤ 95 := stop9_Bounds9 col reg no sm cost.le [97, 99, 103, 111, 126, 151, 191, 239] (by decide)
    rw [show slack9 51 = 46 by decide];omega
  · have t : B.card ≤ 99 := stop9_Bounds9 col reg no sm cost.le [101, 103, 107, 115, 129, 152, 188, 232] (by decide)
    rw [show slack9 52 = 49 by decide];omega
  · have t : B.card ≤ 103 := stop9_Bounds9 col reg no sm cost.le [105, 107, 111, 119, 132, 153, 185, 226] (by decide)
    rw [show slack9 53 = 52 by decide];omega
  · have t : B.card ≤ 107 := stop9_Bounds9 col reg no sm cost.le [109, 111, 115, 122, 133, 151, 178, 214] (by decide)
    rw [show slack9 54 = 55 by decide];omega
  · have t : B.card ≤ 111 := stop9_Bounds9 col reg no sm cost.le [113, 115, 118, 123, 131, 144, 163, 191, 225] (by decide)
    rw [show slack9 55 = 58 by decide];omega
set_option maxHeartbeats 1800000 in
private lemma band56_Bounds9 {n c : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 197) (cost : boundary G B = c)
    (lo : 56 ≤ c) (hi : c ≤ 59) :
    B.card + 2 ≤ c + slack9 c := by
  interval_cases c
  · have t : B.card ≤ 116 := stop9_Bounds9 col reg no sm cost.le [118, 120, 123, 128, 135, 146, 162, 186, 216] (by decide)
    rw [show slack9 56 = 62 by decide];omega
  · have t : B.card ≤ 121 := stop9_Bounds9 col reg no sm cost.le [123, 125, 128, 132, 138, 147, 160, 179, 204] (by decide)
    rw [show slack9 57 = 66 by decide];omega
  · have t : B.card ≤ 127 := stop9_Bounds9 col reg no sm cost.le [129, 130, 132, 135, 139, 145, 154, 165, 182, 204] (by decide)
    rw [show slack9 58 = 71 by decide];omega
  · have t : B.card ≤ 134 := stop9_Bounds9 col reg no sm cost.le [136, 137, 138, 140, 143, 147, 153, 161, 172, 188, 207] (by decide)
    rw [show slack9 59 = 77 by decide];omega
theorem bound9 {n : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 197) (pos : 0 < B.card) : room9 B.card (boundary G B) := by
  intro i hi le
  apply le_trans _ (Nat.add_le_add_left (monoSlack9 le hi) (boundary G B))
  by_cases a : boundary G B ≤ 15
  · have small : B.card ≤ 15 := stop9_Bounds9 col reg no sm a [22, 56, 238] (by decide)
    have h := tailForest8 col reg no (show B.card < 16 by omega)
    omega
  by_cases b : boundary G B ≤ 25
  · exact band16_Bounds9 col reg no sm rfl (by omega) b
  by_cases d : boundary G B ≤ 35
  · exact band26_Bounds9 col reg no sm rfl (by omega) d
  by_cases f : boundary G B ≤ 45
  · exact band36_Bounds9 col reg no sm rfl (by omega) f
  by_cases g : boundary G B ≤ 55
  · exact band46_Bounds9 col reg no sm rfl (by omega) g
  exact band56_Bounds9 col reg no sm rfl (by omega) (by omega)
end Alpine

-- Layout9
namespace Alpine
structure Rooms9 (p f r x m j z a u e : ℕ) : Prop where
  aug : ∃ n b, n+r+x = u+4*p+18 ∧ b+r ≤ 18+f+e ∧ room9 n b
  crop : ∃ n b, b ≤ p+f-r+e ∧ b+x ≤ p+f+r+e ∧
    b+2*x+(2*p-x) ≤ p+f+3*r+e+m ∧ b+(2*p-x) ≤ p+f-r+e+m ∧
    b+(u+r+3*p-x) ≤ p+f-r+e+n ∧ room9 n b
  rest : ∃ b, b+4*p ≤ 2*m+f+e+x ∧ (u = 0 ∨ room9 u b)
  tail : ∃ n b, n+j+z = u+a ∧ b+4*p+j+z+a ≤ 2*m+f+e+x ∧ (n = 0 ∨ room9 n b)
structure Layout9 (p f r x m j z a w u t e : ℕ) : Prop where
  one : x ≤ p
  level : m ≤ 4*p-2*x
  out : x+z ≤ e
  debit : 4*p+z ≤ f+x+m+e
  both : 2*j ≤ m
  few : 2*j ≤ p
  ja : a ≤ j
  za : a ≤ z
  overlap : 2*j+z ≤ m+a
  triples : 4*j+z+3*t ≤ 2*m+a
  second : x+2*j+3*t ≤ 2*p
  four : 2*m ≤ 2*j+z+a+2*w+t
  fifth : 8*p+4*m+z+4*w ≤ 2*f+2*x+4*j+3*a+4*u+3*t+2*e
  color : 4*p+2*z+6*w ≤ f+x+3*u+e
  space : m+w ≤ j+u
  high : 3*p+r+u ≤ 164+x
  first : f+1 ≤ p
  far : f ≤ 15
  cap : 2*r ≤ p
  roots : p ≤ r+9
  cost : p+f ≤ r+24
  rooms : Rooms9 p f r x m j z a u e
end Alpine

-- Region9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n d : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {U S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 2200000 in
lemma Seed.layout9 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (_eq : rank16 col (sat G U) = 9)
    (shore : Shore G col (sat G U) S T i 9 d) {f : Fin (2*9) ↪ Fin n}
    (b : ShortTree G col S (localRoots G col i (sat G U) S) (sat G U ∩ T) i 9 f) :
    let D := sat G U
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let F := farLinks G col i S T
    let p := cross G R (D ∩ T)
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    let e := cross G A Dᶜ
    Data G D A 9 d F p r (p+F-r) → A.card ≤ 164 → e+r ≤ p+F+1 →
    ∃ x m j z a w u t, Layout9 p F r x m j z a w u t e ∧
      A.card+x = u+r+3*p ∧
      x+(poor G D (roots G col i S) 0).card ≤ (poor G D (roots G col i S) 2).card+r ∧
      (separated9 G D → 2*p ≤ F+m) ∧ (sparse9 G D → 2*p+z+a ≤ F+m+1) := by
  intro D R L F p r A e data small maxe
  have rootNum := data.roots
  have cap := data.cap
  have c := data.small
  have far := data.far
  have lo := data.low
  have sur := shore.surplus
  have de := data.eq
  have upper := data.cut
  have tot : boundary G A = inward G D A + e := exitEq G data.subset
  have cost : boundary G A ≤ p+F-r+e := by clear * - tot upper; omega
  let H := D ∩ T
  let K := doubleRoot G R L
  let X := sites G R H 0
  let Y := sites G R H 1
  let Z := sites G R H 2
  have lr : L = H \ R := middleEq rfl
  have lt : L ⊆ T := sdiff_subset.trans inter_subset_right
  have kr : K ⊆ R := filter_subset _ _
  have la : L ⊆ A := subset_union_left
  have incl : A ⊆ T := union_subset lt (kr.trans (b.sub.trans inter_subset_right))
  have dj : Disjoint L K := by rw [lr];exact Disjoint.mono Subset.rfl kr disjoint_sdiff_self_left
  have cl : boundary G L ≤ boundary G A+r := by
    apply stripKeep reg dj rfl
    intro v hv
    have z := forward reg (i:=i) (col:=col) (R:=roots G col i S) rfl shore.off v (b.eq (kr hv))
    exact (card_le_card (filter_subset_filter _ incl)).trans z
  have site (j) (hj : j < 4) : sites G R H j ⊆ L := by rw [lr];exact b.sitesIn hj
  have odd (j) (hj : j = 0 ∨ j = 2) (v) (m : v ∈ sites G R H j) :
      nbr G Hᶜ v = nbr G Dᶜ v := by
    have vt := lt (site j (by omega) m)
    ext w
    by_cases edge : G.Adj v w
    · simp [nbr,H,edge,shore.closed v vt (b.other hj m) w edge]
    simp [nbr,edge]
  have each (j) (hj : j = 0 ∨ j = 2) (v) (m : v ∈ sites G R H j) :
      (nbr G Hᶜ v).card ≤ 1 := by
    rw [odd j hj v m]
    have two : 2 ≤ (nbr G D v).card := s.closedDegree reg no v
      (mem_inter.mp (mem_sdiff.mp (lr ▸ site j (by omega) m : v ∈ H \ R)).1).1
    have := degreeSplit reg D v
    omega
  have out (j) (hj : j = 0 ∨ j = 2) : cross G (sites G R H j) Hᶜ =
      cross G (sites G R H j) Dᶜ := sum_congr rfl fun v m => congrArg card (odd j hj v m)
  have both : cross G Z Hᶜ + cross G X Hᶜ ≤ e := by
    unfold X Z
    rw [out 2 (.inr rfl),out 0 (.inl rfl),← splitLeft _ _ (b.apart (by decide) (by decide))]
    exact crossSub G ((union_subset (site 2 (by decide)) (site 0 (by decide))).trans la) Subset.rfl
  let B := (L \ X) \ Y
  let x := cross G X Hᶜ
  let y := cross G Y Hᶜ
  let m := (stage G R H 2).card
  let z := cross G Z Hᶜ
  let j := (doubles G R H).card
  let g := 4*p-(F+e+x)
  have rem : B.card + X.card + Y.card = L.card ∧
      boundary G B + 2*x + 2*y ≤ boundary G L + X.card + Y.card :=
    afterTwo reg b.sub lr (site 0 (by decide)) (site 1 (by decide))
      (b.apart (by decide) (by decide)) (fun _ h => firstSite h) (fun _ h => parentSite h)
  have cx : X.card = p := (b.siteCount (by decide : 0 ≤ 1)).trans
    (startCount G R H)
  have cy : Y.card = (stage G R H 1).card := b.siteCount le_rfl
  have s1 : Y.card+x = 2*p := by
    rw [cy]
    change (stage G R H 1).card+x = 2*cross G R H
    rw [← startCount]
    exact b.exactStep (j:=0) (by decide)
  have s2 : m+y = 2*Y.card := by rw [cy]; exact b.exactStep (j:=1) le_rfl
  have one : x ≤ X.card*1 := sum_le_card_nsmul _ _ _ (each 0 (.inl rfl))
  have ox : x ≤ p := by clear * - one cx; omega
  have few : 2*j ≤ p := b.doubles9 rfl
  change z+x ≤ e at both
  have ge : g+F+e+x = 4*p := by unfold g;clear * - maxe ox lo; omega
  have pos : 1 ≤ g := by clear * - ge maxe ox lo; omega
  have bc : boundary G B+g ≤ 2*m := by clear * - ge de rem cl cost s1 s2 cx; omega
  have be : B = ((H \ R) \ X) \ Y := by unfold B; rw [lr]
  obtain ⟨C,a,w,t,ja,za,cnt,cut,charge,limit,four,more,color,space,overlap,aa⟩ :=
    b.width9 (m:=m) (j:=j) rfl be (Z:=Z) rfl rfl rfl (z:=z) rfl bc (each 2 (.inr rfl))
  change 3*t+2*j ≤ (stage G R H 1).card at charge
  change C.card + j + z = B.card + a at cnt
  change boundary G C + g + j + z + a ≤ 2*m at cut
  have al : A.card = L.card+r := card_union_of_disjoint dj
  have inp : 2*j ≤ m := by clear * - overlap za; omega
  have yb : Y.card = 2*p-x := by clear * - s1 ox; omega
  have yy : y ≤ cross G Y Dᶜ + F :=
    (exitUnion G Y D T).trans (Nat.add_le_add_left
      (crossSub G ((site 1 (by decide)).trans (show L ⊆ T \ roots G col i S from
        sdiff_subset_sdiff inter_subset_right Subset.rfl)) Subset.rfl) _)
  have pay : x+z+cross G Y Dᶜ ≤ e := by
    have xo : x = cross G X Dᶜ := out 0 (.inl rfl)
    have zo : z = cross G Z Dᶜ := out 2 (.inr rfl)
    rw [xo,zo,← splitLeft G _ (show Disjoint X Z from b.apart (by decide) (by decide)),
      ← splitLeft G _ (show Disjoint (X ∪ Z) Y from disjoint_union_left.mpr
        ⟨b.apart (by decide) (by decide),b.apart (by decide) (by decide)⟩)]
    exact crossSub G ((union_subset (union_subset (site 0 (by decide)) (site 2 (by decide)))
      (site 1 (by decide))).trans la) Subset.rfl
  have size : A.card+x = B.card+r+3*p := by clear * - al rem cx s1; omega
  refine ⟨x,m,j,z,a,w,B.card,t,?_,size,?_,?_,?_⟩
  · refine ⟨ox,by clear * - s2 yb ox; omega,by clear * - both; omega,by clear * - pay yy s1 s2; omega,inp,few,ja,za,(by clear * - overlap;omega),(by clear * - limit;omega),by clear * - charge s1 cy; omega,
      by clear * - four; omega,by clear * - more ge; omega,by clear * - color ge; omega,(by clear * - space; omega),by clear * - size small; omega,lo,by clear * - far sur; omega,rootNum,by clear * - cap; omega,by clear * - de c; omega,?_,?_,?_,?_⟩
    · obtain ⟨_,_,P,_,_,bb,bd⟩ := addCycle16 reg b.anchor shore
      change P.card + 2*r = A.card + 2*9 + p at bb
      change boundary G P + p ≤ boundary G A + 2*9 at bd
      refine ⟨P.card,boundary G P,by clear * - bb size; omega,by clear * - bd cost de; omega,bound9 col reg no (by clear * - bb small cap rootNum; omega) (by clear * - bb cap rootNum; omega)⟩
    · obtain ⟨P,inc,py,ps,pb,pc,pd⟩ := pruneKeep9 reg (site 0 (by decide)) (site 1 (by decide))
        (b.apart (by decide) (by decide)) (show A ⊆ H from union_subset
          (show L ⊆ H by rw [lr];exact sdiff_subset) (kr.trans b.sub))
        (K:=K) rfl rfl lr (fun _ h => firstSite h) b.sub (each 0 (.inl rfl))
        (by change Y.card+x = 2*X.card;clear * - cx s1; omega) (fun _ h => parentSite h)
      change boundary G P+x ≤ boundary G A+2*r at pc
      change boundary G P+y ≤ boundary G A+Y.card at py
      change boundary G P+2*x+y ≤ boundary G A+4*r+Y.card at pd
      have pp : 0 < P.card := by
        have mp : 0 < m := by clear * - bc pos; omega
        obtain ⟨p,hp⟩ := card_pos.mp mp
        have hz : tip p ∈ Z := mem_image_of_mem _ hp
        exact card_pos.mpr ⟨tip p,inc (mem_sdiff.mpr ⟨mem_sdiff.mpr
          ⟨la (site 2 (by decide) hz),disjoint_right.mp (b.apart (by decide : 0 ≠ 2) (by decide)) hz⟩,
          disjoint_right.mp (b.apart (by decide : 1 ≠ 2) (by decide)) hz⟩)⟩
      refine ⟨P.card,boundary G P,by clear * - pb ps de cost; omega,by clear * - pc cost de; omega,by clear * - pd cost de s2 yb; omega,by clear * - py cost de s2 yb; omega,by clear * - size cost pb de; omega,
        bound9 col reg no (by clear * - ps small; omega) pp⟩
    · refine ⟨boundary G B,by clear * - bc ge; omega,?_⟩
      by_cases h : B.card = 0
      · exact .inl h
      exact .inr (bound9 col reg no (by clear * - size small ox; omega) (by clear * - h; omega))
    · refine ⟨C.card,boundary G C,cnt,by clear * - ge cut; omega,?_⟩
      by_cases h : C.card = 0
      · exact .inl h
      exact .inr (bound9 col reg no (by clear * - size small ox cnt ja za; omega) (by clear * - h; omega))
  · have xo : x = cross G X Dᶜ := out 0 (.inl rfl)
    rw [xo]
    refine firstCount reg shore rfl rfl lt (site 0 (by decide)) (fun _ h => firstSite h) ?_
    intro v h
    rw [← odd 0 (.inl rfl) v h]
    exact each 0 (.inl rfl) v h
  · intro sep
    have pair : cross G Y Dᶜ + 2*cross G X Dᶜ ≤ 2*p :=
      firstPair8 reg b inter_subset_left (s.closedDegree reg no) sep
    have xo : x = cross G X Dᶜ := out 0 (.inl rfl)
    clear * - pair xo yy s1 s2; omega
  intro sp
  have u := b.sparseSites rfl (show H ⊆ D from inter_subset_left) sp
    (X:=X) (Y:=Y) (Z:=Z) rfl rfl rfl (each 0 (.inl rfl)) (each 2 (.inr rfl))
    (odd 0 (.inl rfl)) (odd 2 (.inr rfl)) (by change Y.card+x = 2*X.card;clear * - s1 cx; omega)
  rw [← aa] at u
  change x + cross G Y Dᶜ + z + a ≤ Y.card + 1 at u
  clear * - u yy s1 s2; omega
end Alpine
end

-- Center9
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D S : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 800000 in
private lemma near9_Center9 : ∀ a z : Fin (2*9),
    min ((z.val-a.val)+(a.val-z.val)) (18-((z.val-a.val)+(a.val-z.val))) < 3 →
    z = a ∨ z = a+1 ∨ z = a-1 ∨ z = a+1+1 ∨ z = a-1-1 := by decide
set_option maxHeartbeats 450000 in
lemma center9 (reg : ∀ v, (G.neighborSet v).ncard = 3)
    {f : Fin (2*9) ↪ Fin n} (img : S = univ.image f)
    (adj : ∀ a, G.Adj (f a) (f (a+1))) (h : centered G D 9 f) :
    shallow G col D S i 3 ≤ 3 := by
  obtain ⟨_,a,b,dep⟩ := h
  let L : Finset (Fin n) := {f a,f (a+1+1),f (a-1-1)}
  let R : Finset (Fin n) := {f (a+1),f (a-1)}
  have sub : (S.filter fun v => col v ≠ i ∧ v ∉ depths G D 3) ⊆
      if col (f a) = i then R else L := by
    intro x m
    obtain ⟨s,c,out⟩ := mem_filter.mp m
    obtain ⟨z,_,rfl⟩ := mem_image.mp (img ▸ s : x ∈ univ.image f)
    have sm : min ((z.val-a.val)+(a.val-z.val)) (18-((z.val-a.val)+(a.val-z.val))) < 3 := by
      by_contra! p
      refine out (depth_mono reg D ?_ (dep z))
      simp [bandDepth,min_eq_right p]
    have ca := col.valid (adj a)
    have cb := col.valid (adj (a+1))
    have cc := col.valid (adj (a-1))
    have cd := col.valid (adj (a-1-1))
    rw [sub_add_cancel] at cc cd
    rcases near9_Center9 a z sm with rfl|rfl|rfl|rfl|rfl <;> split <;> simp [R,L] <;> omega
  apply (card_le_card sub).trans
  split
  · exact (card_insert_le _ _).trans (by simp)
  exact (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
lemma ordinaryPoor (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (anc : Anchored G S 9) (sub : S ⊆ depths G D (level 9)) (j : ℕ) (le : j ≤ 1) :
    (poor G D (roots G col i S) j).card = 0 := by
  refine Nat.eq_zero_of_le_zero ((poorBound reg anc rfl D j).trans ?_)
  apply Nat.le_zero.mpr
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x h
  obtain ⟨m,_,out⟩ := mem_filter.mp h
  exact out (depth_mono reg D ((by omega : j+1 ≤ 2).trans (by decide)) (sub m))
end Alpine

-- Solve9Big
namespace Alpine
set_option maxHeartbeats 6000000 in
private theorem solve9big_Solve9Big {p f r x m j z a w u t e : ℕ}
    (h6 : 0 ≤ z)
    (h7 : 0 ≤ a)
    (h13 : f ≤ 15)
    (h14 : 2*r ≤ p)
    (h16 : p+f ≤ r+24)
    (h17 : x ≤ p)
    (h19 : 4*p+z ≤ f+x+m+e)
    (h20 : x+z ≤ e)
    (h23 : 2*j ≤ p)
    (h25 : a ≤ z)
    (h26 : 2*j+z ≤ m+a)
    (h28 : x+2*j+3*t ≤ 2*p)
    (h29 : 2*m ≤ 2*j+z+a+2*w+t)
    (h30 : 8*p+4*m+z+4*w ≤ 2*f+2*x+4*j+3*a+4*u+3*t+2*e)
    (h36 : r+e ≤ p+f+1)
    (h37 : e ≤ p+7)
    (h38 : x+70 ≤ 3*p+r+u)
    (d34 : r+32 ≤ f+e ∨ 4*p+u ≤ f+x+e+38)
    (d35 : r+33 ≤ f+e ∨ 4*p+u ≤ f+x+e+41)
    (d36 : r+34 ≤ f+e ∨ 4*p+u ≤ f+x+e+44)
    (d37 : r+35 ≤ f+e ∨ 4*p+u ≤ f+x+e+47)
    (d39 : r+37 ≤ f+e ∨ 4*p+u ≤ f+x+e+53)
    (d71 : r+47 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+31)
    (d79 : r+55 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+53)
    (d244 : 4*p+j+z+a+20 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e ∨ a+u ≤ j+z)
    : False := by
  rcases d79 with h39|h39
  · have zz := (Nat.add_le_add (Nat.mul_le_mul_left 2 h16) (Nat.add_le_add h36 h39)); clear * - zz; omega
  · rcases d71 with h40|h40
    · rcases d39 with h41|h41
      · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h41)); clear * - zz; omega
      · rcases d244 with h42|h42|h42
        · rcases d37 with h43|h43
          · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h43)); clear * - zz; omega
          · rcases d35 with h44|h44
            · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h44)); clear * - zz; omega
            · rcases d34 with h45|h45
              · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h45)); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 138 h13) (Nat.mul_le_mul_left 54 h14))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 138 h37) (Nat.mul_le_mul_left 108 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 120 h45))))); clear * - zz; omega
        · rcases d37 with h43|h43
          · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h43)); clear * - zz; omega
          · rcases d36 with h44|h44
            · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h44)); clear * - zz; omega
            · rcases d35 with h45|h45
              · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h45)); clear * - zz; omega
              · rcases d34 with h46|h46
                · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h46)); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 144 h13) (Nat.mul_le_mul_left 54 h14))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.mul_le_mul_left 6 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 144 h37) (Nat.mul_le_mul_left 108 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h42) (Nat.mul_le_mul_left 111 h46))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 72 h13) (Nat.add_le_add (Nat.mul_le_mul_left 63 h14) (Nat.mul_le_mul_left 52 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 88 h19) (Nat.add_le_add (Nat.mul_le_mul_left 20 h20) (Nat.mul_le_mul_left 59 h23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 h26) (Nat.add_le_add (Nat.mul_le_mul_left 30 h28) (Nat.mul_le_mul_left 36 h29))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h30) (Nat.mul_le_mul_left 144 h37)) (Nat.add_le_add (Nat.mul_le_mul_left 74 h38) (Nat.mul_le_mul_left 146 h42))))); clear * - zz; omega
    · rcases d34 with h41|h41
      · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h41)); clear * - zz; omega
      · have zz := (Nat.add_le_add (Nat.add_le_add h14 h16) (Nat.add_le_add h37 (Nat.add_le_add h38 h41))); clear * - zz; omega
set_option maxHeartbeats 2400000 in
theorem close9Big {p f r x m j z a w u t e : ℕ} (h : Layout9 p f r x m j z a w u t e)
    (h36 : r+e ≤ p+f+1)
    (h37 : e ≤ p+7)
    (h38 : x+70 ≤ 3*p+r+u)
    : False := by
  obtain ⟨ox,l,ex,db,bo,fe,ja,za,ov,tr,se,fo,fi,co,sp,hi,fr,fa,ca,ro,ct,au,cr,re,ta⟩ := h
  apply solve9big_Solve9Big (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (t:=t) (e:=e)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h36
  · exact h37
  · exact h38
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 49
    · have h := rho 49 (by decide) small
      rw [show slack9 49 = 40 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 50
    · have h := rho 50 (by decide) small
      rw [show slack9 50 = 43 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 51
    · have h := rho 51 (by decide) small
      rw [show slack9 51 = 46 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
end Alpine

-- Solve9Center
namespace Alpine
set_option maxHeartbeats 6000000 in
private theorem solve9center_Solve9Center {p f r x m j z a w u t e : ℕ}
    (h2 : 0 ≤ r)
    (h6 : 0 ≤ z)
    (h7 : 0 ≤ a)
    (h12 : f+1 ≤ p)
    (h15 : p ≤ r+9)
    (h16 : p+f ≤ r+24)
    (h17 : x ≤ p)
    (h19 : 4*p+z ≤ f+x+m+e)
    (h20 : x+z ≤ e)
    (h22 : 2*j ≤ m)
    (h23 : 2*j ≤ p)
    (h24 : a ≤ j)
    (h25 : a ≤ z)
    (h26 : 2*j+z ≤ m+a)
    (h27 : 4*j+z+3*t ≤ 2*m+a)
    (h28 : x+2*j+3*t ≤ 2*p)
    (h29 : 2*m ≤ 2*j+z+a+2*w+t)
    (h30 : 8*p+4*m+z+4*w ≤ 2*f+2*x+4*j+3*a+4*u+3*t+2*e)
    (h32 : m+w ≤ j+u)
    (h33 : 4*p+z ≤ f+x+m+e)
    (h36 : r+e ≤ p+f)
    (d0 : f+3 ≤ p ∨ f+x ≤ p+r+1)
    (d31 : r+28 ≤ f+e ∨ 4*p+u ≤ f+x+e+30)
    (d33 : r+30 ≤ f+e ∨ 4*p+u ≤ f+x+e+33)
    (d35 : r+32 ≤ f+e ∨ 4*p+u ≤ f+x+e+38)
    (d36 : r+33 ≤ f+e ∨ 4*p+u ≤ f+x+e+41)
    (d37 : r+34 ≤ f+e ∨ 4*p+u ≤ f+x+e+44)
    (d38 : r+35 ≤ f+e ∨ 4*p+u ≤ f+x+e+47)
    (d40 : r+37 ≤ f+e ∨ 4*p+u ≤ f+x+e+53)
    (d72 : r+47 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+31)
    (d80 : r+55 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+53)
    (d98 : x+33 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+e+10)
    (d99 : x+34 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+e+11)
    (d101 : x+36 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+e+13)
    (d166 : p+x+21 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+1)
    (d170 : p+x+25 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+3)
    (d172 : p+x+27 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+5)
    (d175 : p+x+30 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+7)
    (d179 : p+x+34 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+11)
    (d181 : p+x+36 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+13)
    (d241 : 4*p+j+z+a+16 ≤ f+x+2*m+e ∨ 4*p+2*a+u+2 ≤ f+x+2*m+e ∨ a+u ≤ j+z)
    (d245 : 4*p+j+z+a+20 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e ∨ a+u ≤ j+z)
    (d248 : 4*p+j+z+a+23 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+2 ∨ a+u ≤ j+z)
    (d256 : 4*p+j+z+a+31 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+8 ∨ a+u ≤ j+z)
    : False := by
  rcases d80 with h37|h37
  · have zz := (Nat.add_le_add (Nat.mul_le_mul_left 2 h16) (Nat.add_le_add h36 h37)); clear * - zz; omega
  · rcases d72 with h38|h38
    · rcases d256 with h39|h39|h39
      · rcases d40 with h40|h40
        · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h40))); clear * - zz; omega
        · rcases d38 with h41|h41
          · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h41))); clear * - zz; omega
          · rcases d37 with h42|h42
            · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h42))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 84 h12) (Nat.mul_le_mul_left 54 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h36) (Nat.mul_le_mul_left 12 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h39) (Nat.mul_le_mul_left 12 h42))))); clear * - zz; omega
      · rcases d40 with h40|h40
        · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h40))); clear * - zz; omega
        · rcases d38 with h41|h41
          · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h41))); clear * - zz; omega
          · rcases d245 with h42|h42|h42
            · rcases d36 with h43|h43
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h43))); clear * - zz; omega
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h15) (Nat.mul_le_mul_left 25 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 42 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 12 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 84 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 59 h12) (Nat.mul_le_mul_left 29 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 42 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 12 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 25 h44))))); clear * - zz; omega
            · rcases d37 with h43|h43
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h43))); clear * - zz; omega
              · rcases d36 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h44))); clear * - zz; omega
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 54 h15) (Nat.mul_le_mul_left 26 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 45 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h38) (Nat.mul_le_mul_left 21 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h44) (Nat.mul_le_mul_left 90 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h12) (Nat.add_le_add (Nat.mul_le_mul_left 14 h15) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h27) (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 24 h36) (Nat.mul_le_mul_left 6 h38))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h42) (Nat.add_le_add (Nat.mul_le_mul_left 3 h44) (Nat.mul_le_mul_left 16 h45))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h12) (Nat.add_le_add (Nat.mul_le_mul_left 36 h15) (Nat.mul_le_mul_left 19 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h19) (Nat.add_le_add (Nat.mul_le_mul_left 6 h22) (Nat.mul_le_mul_left 7 h23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 30 h36)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h38) (Nat.mul_le_mul_left 12 h42))))); clear * - zz; omega
      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h12) (Nat.add_le_add (Nat.mul_le_mul_left 36 h15) (Nat.mul_le_mul_left 19 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h19) (Nat.add_le_add (Nat.mul_le_mul_left 6 h22) (Nat.mul_le_mul_left 7 h23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 30 h36)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h38) (Nat.mul_le_mul_left 12 h39))))); clear * - zz; omega
    · rcases d33 with h39|h39
      · rcases d241 with h40|h40|h40
        · rcases d248 with h41|h41|h41
          · rcases d37 with h42|h42
            · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h42))); clear * - zz; omega
            · rcases d36 with h43|h43
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h43))); clear * - zz; omega
              · rcases d35 with h44|h44
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 78 h15) (Nat.mul_le_mul_left 25 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h41) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h44) (Nat.mul_le_mul_left 108 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 83 h12) (Nat.mul_le_mul_left 53 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h41) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h44) (Nat.mul_le_mul_left 25 h45))))); clear * - zz; omega
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 78 h15) (Nat.mul_le_mul_left 25 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h39) (Nat.mul_le_mul_left 12 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 108 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 83 h12) (Nat.mul_le_mul_left 53 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h39) (Nat.mul_le_mul_left 12 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 25 h45))))); clear * - zz; omega
          · rcases d245 with h42|h42|h42
            · rcases d37 with h43|h43
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h43))); clear * - zz; omega
              · rcases d35 with h44|h44
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h36 (Nat.add_le_add h44 h45))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.add_le_add (Nat.mul_le_mul_left 94 h12) (Nat.mul_le_mul_left 52 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 63 h36) (Nat.mul_le_mul_left 18 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 6 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h44) (Nat.mul_le_mul_left 32 h45))))); clear * - zz; omega
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 78 h15) (Nat.mul_le_mul_left 25 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h39) (Nat.mul_le_mul_left 12 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 108 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 83 h12) (Nat.mul_le_mul_left 53 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h39) (Nat.mul_le_mul_left 12 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 25 h45))))); clear * - zz; omega
            · rcases d37 with h43|h43
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h43))); clear * - zz; omega
              · rcases d35 with h44|h44
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h36 (Nat.add_le_add h44 h45))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h12) (Nat.add_le_add (Nat.mul_le_mul_left 26 h15) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h27) (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 9 h42))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h43) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 16 h45))))); clear * - zz; omega
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.add_le_add (Nat.mul_le_mul_left 84 h15) (Nat.mul_le_mul_left 32 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 63 h36) (Nat.mul_le_mul_left 21 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h40) (Nat.mul_le_mul_left 18 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h44) (Nat.mul_le_mul_left 126 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.add_le_add (Nat.mul_le_mul_left 94 h12) (Nat.mul_le_mul_left 52 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 63 h36) (Nat.mul_le_mul_left 21 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h40) (Nat.mul_le_mul_left 18 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h44) (Nat.mul_le_mul_left 32 h45))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h2) (Nat.add_le_add (Nat.mul_le_mul_left 12 h12) (Nat.mul_le_mul_left 3 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 12 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 12 h32))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h36) (Nat.add_le_add (Nat.mul_le_mul_left 6 h40) (Nat.mul_le_mul_left 12 h42))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h2) (Nat.add_le_add (Nat.mul_le_mul_left 12 h12) (Nat.mul_le_mul_left 3 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 12 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 12 h32))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h36) (Nat.add_le_add (Nat.mul_le_mul_left 6 h40) (Nat.mul_le_mul_left 12 h41))))); clear * - zz; omega
        · rcases d35 with h41|h41
          · rcases d0 with h42|h42
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h7) (Nat.add_le_add (Nat.mul_le_mul_left 33 h15) (Nat.mul_le_mul_left 10 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h20) (Nat.add_le_add (Nat.mul_le_mul_left 7 h23) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 27 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h40) (Nat.add_le_add (Nat.mul_le_mul_left 6 h41) (Nat.mul_le_mul_left 51 h42))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 82 h12) (Nat.mul_le_mul_left 52 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h38) (Nat.mul_le_mul_left 21 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h41) (Nat.mul_le_mul_left 26 h42))))); clear * - zz; omega
          · rcases d0 with h42|h42
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 72 h15) (Nat.mul_le_mul_left 26 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 21 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h41) (Nat.mul_le_mul_left 108 h42))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 82 h12) (Nat.mul_le_mul_left 46 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 21 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h41) (Nat.mul_le_mul_left 26 h42))))); clear * - zz; omega
        · rcases d0 with h41|h41
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h15) (Nat.add_le_add (Nat.mul_le_mul_left 19 h17) (Nat.mul_le_mul_left 6 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h23) (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h36) (Nat.mul_le_mul_left 12 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h40) (Nat.mul_le_mul_left 72 h41))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h15) (Nat.mul_le_mul_left 5 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 3 h29)))) (Nat.add_le_add (Nat.add_le_add h30 (Nat.add_le_add (Nat.mul_le_mul_left 2 h32) (Nat.mul_le_mul_left 8 h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h36) (Nat.mul_le_mul_left 5 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h40) (Nat.mul_le_mul_left 10 h41))))); clear * - zz; omega
      · rcases d175 with h40|h40
        · rcases d245 with h41|h41|h41
          · rcases d98 with h42|h42
            · rcases d181 with h43|h43
              · rcases d101 with h44|h44
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h15) (Nat.add_le_add (Nat.mul_le_mul_left 31 h17) (Nat.mul_le_mul_left 5 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 67 h36) (Nat.mul_le_mul_left 24 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h41) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add h44 (Nat.mul_le_mul_left 134 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 466 h12) (Nat.mul_le_mul_left 22 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 53 h25) (Nat.add_le_add (Nat.mul_le_mul_left 45 h28) (Nat.mul_le_mul_left 54 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h30) (Nat.add_le_add (Nat.mul_le_mul_left 303 h36) (Nat.mul_le_mul_left 108 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 82 h41) (Nat.mul_le_mul_left 52 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h44) (Nat.mul_le_mul_left 140 h45))))); clear * - zz; omega
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h15) (Nat.add_le_add (Nat.mul_le_mul_left 31 h17) (Nat.mul_le_mul_left 5 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 67 h36) (Nat.mul_le_mul_left 18 h41))) (Nat.add_le_add (Nat.add_le_add h42 (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h44) (Nat.mul_le_mul_left 134 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 478 h12) (Nat.add_le_add (Nat.mul_le_mul_left 214 h15) (Nat.mul_le_mul_left 26 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 54 h25) (Nat.add_le_add (Nat.mul_le_mul_left 46 h28) (Nat.mul_le_mul_left 57 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h30) (Nat.add_le_add (Nat.mul_le_mul_left 6 h32) (Nat.mul_le_mul_left 312 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h41) (Nat.mul_le_mul_left 60 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 114 h44) (Nat.mul_le_mul_left 146 h45))))); clear * - zz; omega
              · rcases d179 with h44|h44
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h15) (Nat.add_le_add (Nat.mul_le_mul_left 31 h17) (Nat.mul_le_mul_left 5 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 67 h36) (Nat.mul_le_mul_left 18 h41))) (Nat.add_le_add (Nat.add_le_add h42 (Nat.mul_le_mul_left 24 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 134 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h2) (Nat.add_le_add (Nat.mul_le_mul_left 100 h12) (Nat.mul_le_mul_left 43 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 66 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h41) (Nat.mul_le_mul_left 24 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 32 h45))))); clear * - zz; omega
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h15) (Nat.mul_le_mul_left 17 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 38 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h41) (Nat.mul_le_mul_left 8 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 76 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 35 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h15) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 12 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 25 h45))))); clear * - zz; omega
            · rcases d0 with h43|h43
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 360 h15) (Nat.add_le_add (Nat.mul_le_mul_left 146 h17) (Nat.mul_le_mul_left 26 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 54 h25) (Nat.add_le_add (Nat.mul_le_mul_left 46 h28) (Nat.mul_le_mul_left 57 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h30) (Nat.add_le_add (Nat.mul_le_mul_left 6 h32) (Nat.mul_le_mul_left 312 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h40) (Nat.mul_le_mul_left 84 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 114 h42) (Nat.mul_le_mul_left 624 h43))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 35 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h15) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 12 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 25 h43))))); clear * - zz; omega
          · rcases d99 with h42|h42
            · rcases d31 with h43|h43
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 72 h15) (Nat.mul_le_mul_left 26 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 21 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h43) (Nat.mul_le_mul_left 108 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h12) (Nat.add_le_add (Nat.mul_le_mul_left 26 h15) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h27) (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 3 h39))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h41) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 16 h44))))); clear * - zz; omega
              · rcases d241 with h44|h44|h44
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h15) (Nat.mul_le_mul_left 17 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 38 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h42) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 76 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.add_le_add (Nat.mul_le_mul_left 73 h12) (Nat.mul_le_mul_left 17 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 49 h36) (Nat.mul_le_mul_left 18 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 h42) (Nat.mul_le_mul_left 6 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h44) (Nat.mul_le_mul_left 25 h45))))); clear * - zz; omega
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 36 h15) (Nat.mul_le_mul_left 20 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 42 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 3 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h44) (Nat.mul_le_mul_left 84 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h15) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h27) (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 4 h42))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h43) (Nat.add_le_add (Nat.mul_le_mul_left 9 h44) (Nat.mul_le_mul_left 12 h45))))); clear * - zz; omega
                · rcases d0 with h45|h45
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h15) (Nat.add_le_add (Nat.mul_le_mul_left 70 h17) (Nat.mul_le_mul_left 30 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 40 h23) (Nat.add_le_add (Nat.mul_le_mul_left 27 h26) (Nat.mul_le_mul_left 35 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h29) (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.mul_le_mul_left 135 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h40) (Nat.mul_le_mul_left 48 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h44) (Nat.mul_le_mul_left 270 h45))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 160 h12) (Nat.add_le_add (Nat.mul_le_mul_left 50 h19) (Nat.mul_le_mul_left 64 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h24) (Nat.add_le_add (Nat.mul_le_mul_left 35 h27) (Nat.mul_le_mul_left 42 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.add_le_add (Nat.mul_le_mul_left 128 h36) (Nat.mul_le_mul_left 8 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h41) (Nat.mul_le_mul_left 8 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h44) (Nat.mul_le_mul_left 96 h45))))); clear * - zz; omega
            · rcases d241 with h43|h43|h43
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h15) (Nat.add_le_add (Nat.mul_le_mul_left 15 h17) (Nat.mul_le_mul_left 3 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h25) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 32 h36) (Nat.mul_le_mul_left 6 h40))) (Nat.add_le_add (Nat.add_le_add h41 (Nat.mul_le_mul_left 11 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h43) (Nat.mul_le_mul_left 64 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h7) (Nat.add_le_add (Nat.mul_le_mul_left 146 h12) (Nat.mul_le_mul_left 44 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 22 h23) (Nat.add_le_add (Nat.mul_le_mul_left 20 h28) (Nat.mul_le_mul_left 24 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h30) (Nat.add_le_add (Nat.mul_le_mul_left 98 h36) (Nat.mul_le_mul_left 14 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h41) (Nat.mul_le_mul_left 19 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 50 h44))))); clear * - zz; omega
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h15) (Nat.add_le_add (Nat.mul_le_mul_left 10 h17) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 21 h36) (Nat.mul_le_mul_left 3 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h42) (Nat.add_le_add (Nat.mul_le_mul_left 9 h43) (Nat.mul_le_mul_left 42 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h2) (Nat.add_le_add (Nat.mul_le_mul_left 24 h12) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add h26 (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 19 h36))) (Nat.add_le_add (Nat.add_le_add h40 (Nat.mul_le_mul_left 3 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h43) (Nat.mul_le_mul_left 14 h44))))); clear * - zz; omega
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 90 h15) (Nat.add_le_add (Nat.mul_le_mul_left 70 h17) (Nat.mul_le_mul_left 30 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 40 h23) (Nat.add_le_add (Nat.mul_le_mul_left 27 h26) (Nat.mul_le_mul_left 35 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h29) (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.mul_le_mul_left 135 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h40) (Nat.mul_le_mul_left 48 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h43) (Nat.mul_le_mul_left 270 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h12) (Nat.add_le_add (Nat.mul_le_mul_left 32 h19) (Nat.mul_le_mul_left 32 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h28) (Nat.mul_le_mul_left 21 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h30) (Nat.add_le_add (Nat.mul_le_mul_left 6 h32) (Nat.mul_le_mul_left 72 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h40) (Nat.mul_le_mul_left 14 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 28 h43) (Nat.mul_le_mul_left 48 h44))))); clear * - zz; omega
          · rcases d0 with h42|h42
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h15) (Nat.add_le_add (Nat.mul_le_mul_left 16 h17) (Nat.mul_le_mul_left 3 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h23) (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h36) (Nat.mul_le_mul_left 3 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h41) (Nat.mul_le_mul_left 54 h42))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 240 h12) (Nat.add_le_add (Nat.mul_le_mul_left 80 h23) (Nat.mul_le_mul_left 28 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h27) (Nat.add_le_add (Nat.mul_le_mul_left 20 h28) (Nat.mul_le_mul_left 42 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19 h30) (Nat.add_le_add (Nat.mul_le_mul_left 8 h32) (Nat.mul_le_mul_left 122 h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 180 h36) (Nat.mul_le_mul_left 20 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 84 h41) (Nat.mul_le_mul_left 120 h42))))); clear * - zz; omega
        · rcases d241 with h41|h41|h41
          · rcases d170 with h42|h42
            · rcases d172 with h43|h43
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 648 h15) (Nat.add_le_add (Nat.mul_le_mul_left 263 h17) (Nat.mul_le_mul_left 47 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h24) (Nat.add_le_add (Nat.mul_le_mul_left 99 h25) (Nat.mul_le_mul_left 85 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h29) (Nat.add_le_add (Nat.mul_le_mul_left 51 h30) (Nat.mul_le_mul_left 564 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 204 h40) (Nat.mul_le_mul_left 150 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 108 h43) (Nat.mul_le_mul_left 1128 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 35 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h15) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 12 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h41) (Nat.mul_le_mul_left 25 h44))))); clear * - zz; omega
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 360 h15) (Nat.add_le_add (Nat.mul_le_mul_left 146 h17) (Nat.mul_le_mul_left 26 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 54 h25) (Nat.add_le_add (Nat.mul_le_mul_left 46 h28) (Nat.mul_le_mul_left 57 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h30) (Nat.add_le_add (Nat.mul_le_mul_left 6 h32) (Nat.mul_le_mul_left 312 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h41) (Nat.mul_le_mul_left 60 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 114 h43) (Nat.mul_le_mul_left 624 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 35 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h15) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 12 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 25 h44))))); clear * - zz; omega
            · rcases d166 with h43|h43
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 360 h15) (Nat.add_le_add (Nat.mul_le_mul_left 146 h17) (Nat.mul_le_mul_left 26 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 54 h25) (Nat.add_le_add (Nat.mul_le_mul_left 46 h28) (Nat.mul_le_mul_left 57 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h30) (Nat.add_le_add (Nat.mul_le_mul_left 6 h32) (Nat.mul_le_mul_left 312 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h41) (Nat.mul_le_mul_left 114 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h43) (Nat.mul_le_mul_left 624 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 35 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h15) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 12 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 25 h44))))); clear * - zz; omega
              · rcases d0 with h44|h44
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 30 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 12 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 60 h44))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 25 h2) (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.mul_le_mul_left 31 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h15) (Nat.add_le_add (Nat.mul_le_mul_left 7 h25) (Nat.mul_le_mul_left 2 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h36) (Nat.mul_le_mul_left 10 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 25 h44))))); clear * - zz; omega
          · rcases d170 with h42|h42
            · rcases d0 with h43|h43
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h15) (Nat.add_le_add (Nat.mul_le_mul_left 10 h17) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 21 h36) (Nat.mul_le_mul_left 3 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h41) (Nat.add_le_add (Nat.mul_le_mul_left 3 h42) (Nat.mul_le_mul_left 42 h43))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h2) (Nat.add_le_add (Nat.mul_le_mul_left 24 h12) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add h26 (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 19 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h40) (Nat.mul_le_mul_left 9 h41)) (Nat.add_le_add h42 (Nat.mul_le_mul_left 14 h43))))); clear * - zz; omega
            · rcases d0 with h43|h43
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.mul_le_mul_left 24 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.mul_le_mul_left 6 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h36) (Nat.mul_le_mul_left 21 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h42) (Nat.mul_le_mul_left 72 h43))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 34 h2) (Nat.add_le_add (Nat.mul_le_mul_left 16 h7) (Nat.mul_le_mul_left 96 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h20) (Nat.add_le_add (Nat.mul_le_mul_left 18 h23) (Nat.mul_le_mul_left 10 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h28) (Nat.add_le_add (Nat.mul_le_mul_left 24 h29) (Nat.mul_le_mul_left 12 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 74 h36) (Nat.mul_le_mul_left 43 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h42) (Nat.mul_le_mul_left 50 h43))))); clear * - zz; omega
          · rcases d0 with h42|h42
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h2) (Nat.add_le_add (Nat.mul_le_mul_left 12 h15) (Nat.mul_le_mul_left 19 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h19) (Nat.add_le_add (Nat.mul_le_mul_left 6 h22) (Nat.mul_le_mul_left 7 h23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 24 h36)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h41) (Nat.mul_le_mul_left 48 h42))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h2) (Nat.add_le_add (Nat.mul_le_mul_left 36 h12) (Nat.mul_le_mul_left 7 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h22) (Nat.add_le_add (Nat.mul_le_mul_left 7 h23) (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h33) (Nat.mul_le_mul_left 24 h36)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h41) (Nat.mul_le_mul_left 12 h42))))); clear * - zz; omega
set_option maxHeartbeats 2400000 in
theorem close9Center {p f r x m j z a w u t e : ℕ} (h : Layout9 p f r x m j z a w u t e)
    (h36 : r+e ≤ p+f)
    (d0 : f+3 ≤ p ∨ f+x ≤ p+r+1)
    : False := by
  obtain ⟨ox,l,ex,db,bo,fe,ja,za,ov,tr,se,fo,fi,co,sp,hi,fr,fa,ca,ro,ct,au,cr,re,ta⟩ := h
  apply solve9center_Solve9Center (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (t:=t) (e:=e)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h36
  · exact d0
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 45
    · have h := rho 45 (by decide) small
      rw [show slack9 45 = 32 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 47
    · have h := rho 47 (by decide) small
      rw [show slack9 47 = 35 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 49
    · have h := rho 49 (by decide) small
      rw [show slack9 49 = 40 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 50
    · have h := rho 50 (by decide) small
      rw [show slack9 50 = 43 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 51
    · have h := rho 51 (by decide) small
      rw [show slack9 51 = 46 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 32
    · have h := rho 32 (by decide) small
      rw [show slack9 32 = 12 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 33
    · have h := rho 33 (by decide) small
      rw [show slack9 33 = 13 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 35
    · have h := rho 35 (by decide) small
      rw [show slack9 35 = 15 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 20
    · have h := rho 20 (by decide) small
      rw [show slack9 20 = 3 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 24
    · have h := rho 24 (by decide) small
      rw [show slack9 24 = 5 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 26
    · have h := rho 26 (by decide) small
      rw [show slack9 26 = 7 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 29
    · have h := rho 29 (by decide) small
      rw [show slack9 29 = 9 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 33
    · have h := rho 33 (by decide) small
      rw [show slack9 33 = 13 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 35
    · have h := rho 35 (by decide) small
      rw [show slack9 35 = 15 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 22
    · have h := rho 22 (by decide) small
      rw [show slack9 22 = 4 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 30
    · have h := rho 30 (by decide) small
      rw [show slack9 30 = 10 by decide] at h
      omega
    omega
end Alpine

-- Solve9Sparse
namespace Alpine
set_option maxHeartbeats 6000000 in
private theorem solve9sparse_Solve9Sparse {p f r x m j z a w u t e : ℕ}
    (h2 : 0 ≤ r)
    (h6 : 0 ≤ z)
    (h7 : 0 ≤ a)
    (h12 : f+1 ≤ p)
    (h13 : f ≤ 15)
    (h15 : p ≤ r+9)
    (h16 : p+f ≤ r+24)
    (h17 : x ≤ p)
    (h22 : 2*j ≤ m)
    (h23 : 2*j ≤ p)
    (h25 : a ≤ z)
    (h26 : 2*j+z ≤ m+a)
    (h27 : 4*j+z+3*t ≤ 2*m+a)
    (h28 : x+2*j+3*t ≤ 2*p)
    (h29 : 2*m ≤ 2*j+z+a+2*w+t)
    (h30 : 8*p+4*m+z+4*w ≤ 2*f+2*x+4*j+3*a+4*u+3*t+2*e)
    (h31 : 4*p+2*z+6*w ≤ f+x+3*u+e)
    (h36 : r+e ≤ p+f)
    (h37 : e ≤ p+6)
    (h38 : 2*p ≤ f+m)
    (h39 : 2*p+z+a ≤ f+m+1)
    (d26 : r+24 ≤ f+e ∨ 4*p+u ≤ f+x+e+22)
    (d27 : r+25 ≤ f+e ∨ 4*p+u ≤ f+x+e+24)
    (d28 : r+26 ≤ f+e ∨ 4*p+u ≤ f+x+e+25)
    (d29 : r+27 ≤ f+e ∨ 4*p+u ≤ f+x+e+27)
    (d30 : r+28 ≤ f+e ∨ 4*p+u ≤ f+x+e+30)
    (d31 : r+29 ≤ f+e ∨ 4*p+u ≤ f+x+e+31)
    (d32 : r+30 ≤ f+e ∨ 4*p+u ≤ f+x+e+33)
    (d33 : r+31 ≤ f+e ∨ 4*p+u ≤ f+x+e+36)
    (d34 : r+32 ≤ f+e ∨ 4*p+u ≤ f+x+e+38)
    (d36 : r+34 ≤ f+e ∨ 4*p+u ≤ f+x+e+44)
    (d37 : r+35 ≤ f+e ∨ 4*p+u ≤ f+x+e+47)
    (d39 : r+37 ≤ f+e ∨ 4*p+u ≤ f+x+e+53)
    (d71 : r+47 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+31)
    (d79 : r+55 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+53)
    (d97 : x+33 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+e+10)
    (d98 : x+34 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+e+11)
    (d102 : x+38 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+e+16)
    (d160 : p+x+16 ≤ f+3*r+m+e ∨ 2*p+2*r+u+2 ≤ f+x+e)
    (d164 : p+x+20 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e)
    (d165 : p+x+21 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+1)
    (d167 : p+x+23 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+2)
    (d169 : p+x+25 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+3)
    (d170 : p+x+26 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+4)
    (d171 : p+x+27 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+5)
    (d173 : p+x+29 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+6)
    (d174 : p+x+30 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+7)
    (d175 : p+x+31 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+8)
    (d176 : p+x+32 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+9)
    (d177 : p+x+33 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+10)
    (d178 : p+x+34 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+11)
    (d179 : p+x+35 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+12)
    (d180 : p+x+36 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+13)
    (d240 : 4*p+j+z+a+16 ≤ f+x+2*m+e ∨ 4*p+2*a+u+2 ≤ f+x+2*m+e ∨ a+u ≤ j+z)
    (d244 : 4*p+j+z+a+20 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e ∨ a+u ≤ j+z)
    (d245 : 4*p+j+z+a+21 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+1 ∨ a+u ≤ j+z)
    (d255 : 4*p+j+z+a+31 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+8 ∨ a+u ≤ j+z)
    : False := by
  rcases d79 with h40|h40
  · have zz := (Nat.add_le_add (Nat.mul_le_mul_left 2 h16) (Nat.add_le_add h36 h40)); clear * - zz; omega
  · rcases d71 with h41|h41
    · rcases d245 with h42|h42|h42
      · rcases d255 with h43|h43|h43
        · rcases d39 with h44|h44
          · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h44)); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h13) (Nat.mul_le_mul_left 54 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h37) (Nat.mul_le_mul_left 54 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 12 h44))))); clear * - zz; omega
        · rcases d39 with h44|h44
          · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h44)); clear * - zz; omega
          · rcases d36 with h45|h45
            · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h45)); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h13) (Nat.mul_le_mul_left 54 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h37) (Nat.mul_le_mul_left 54 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 12 h45))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 75 h12) (Nat.add_le_add (Nat.mul_le_mul_left 15 h15) (Nat.mul_le_mul_left 40 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h23) (Nat.add_le_add (Nat.mul_le_mul_left 24 h26) (Nat.mul_le_mul_left 20 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h29) (Nat.add_le_add (Nat.mul_le_mul_left 12 h30) (Nat.mul_le_mul_left 75 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h41) (Nat.add_le_add (Nat.mul_le_mul_left 36 h42) (Nat.mul_le_mul_left 48 h43))))); clear * - zz; omega
      · rcases d39 with h43|h43
        · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h43)); clear * - zz; omega
        · rcases d37 with h44|h44
          · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h44)); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h7) (Nat.add_le_add (Nat.mul_le_mul_left 42 h13) (Nat.mul_le_mul_left 60 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.add_le_add (Nat.mul_le_mul_left 14 h23) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 96 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h39) (Nat.mul_le_mul_left 60 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h42) (Nat.mul_le_mul_left 3 h44))))); clear * - zz; omega
      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h15) (Nat.mul_le_mul_left 6 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h22) (Nat.add_le_add (Nat.mul_le_mul_left 3 h23) h26))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h27) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h37) (Nat.mul_le_mul_left 9 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h41) (Nat.mul_le_mul_left 12 h42))))); clear * - zz; omega
    · rcases d102 with h42|h42
      · rcases d34 with h43|h43
        · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h43)); clear * - zz; omega
        · rcases d244 with h44|h44|h44
          · rcases d32 with h45|h45
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 24 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 24 h45))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 46 h12) (Nat.mul_le_mul_left 17 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 8 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h37) (Nat.mul_le_mul_left 8 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 12 h45))))); clear * - zz; omega
          · rcases d32 with h45|h45
            · rcases d33 with h46|h46
              · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h46)); clear * - zz; omega
              · rcases d240 with h47|h47|h47
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.mul_le_mul_left 21 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h17) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 63 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h44) (Nat.mul_le_mul_left 21 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h46) (Nat.mul_le_mul_left 6 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 18 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.mul_le_mul_left 6 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 18 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h46) (Nat.mul_le_mul_left 21 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h17) (Nat.mul_le_mul_left 4 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h23) (Nat.add_le_add h26 (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.mul_le_mul_left 3 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h45) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
            · rcases d30 with h46|h46
              · rcases d240 with h47|h47|h47
                · rcases d31 with h48|h48
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 24 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 12 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 24 h48))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.mul_le_mul_left 19 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 42 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 6 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.add_le_add (Nat.mul_le_mul_left 90 h12) (Nat.mul_le_mul_left 43 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h26) (Nat.mul_le_mul_left 20 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h29) (Nat.add_le_add (Nat.mul_le_mul_left 12 h30) (Nat.mul_le_mul_left 90 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h42) (Nat.mul_le_mul_left 6 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.mul_le_mul_left 42 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h17) (Nat.mul_le_mul_left 4 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h23) (Nat.add_le_add h26 (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.mul_le_mul_left 3 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h46) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
              · rcases d240 with h47|h47|h47
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 46 h12) (Nat.mul_le_mul_left 17 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 8 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h37) (Nat.mul_le_mul_left 8 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h46) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 48 h12) (Nat.mul_le_mul_left 20 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 6 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h37) (Nat.mul_le_mul_left 6 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h46) (Nat.mul_le_mul_left 21 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h17) (Nat.mul_le_mul_left 4 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h23) (Nat.add_le_add h26 (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 4 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h37) (Nat.mul_le_mul_left 9 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h42) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h17) (Nat.mul_le_mul_left 4 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h23) (Nat.add_le_add h26 (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 4 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h37) (Nat.mul_le_mul_left 9 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h42) (Nat.mul_le_mul_left 12 h44))))); clear * - zz; omega
      · rcases d174 with h43|h43
        · rcases d244 with h44|h44|h44
          · rcases d97 with h45|h45
            · rcases d180 with h46|h46
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 67 h12) (Nat.add_le_add (Nat.mul_le_mul_left 11 h15) (Nat.mul_le_mul_left 31 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 67 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h42) (Nat.mul_le_mul_left 18 h44)) (Nat.add_le_add h45 (Nat.mul_le_mul_left 12 h46))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 38 h12) (Nat.mul_le_mul_left 16 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 17 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 38 h37) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h45) (Nat.mul_le_mul_left 12 h46))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 234 h12) (Nat.add_le_add (Nat.mul_le_mul_left 33 h15) (Nat.mul_le_mul_left 106 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 19 h23) (Nat.add_le_add (Nat.mul_le_mul_left 42 h25) (Nat.mul_le_mul_left 35 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h29) (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.mul_le_mul_left 231 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 45 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h44) (Nat.mul_le_mul_left 84 h45))))); clear * - zz; omega
          · rcases d98 with h45|h45
            · rcases d31 with h46|h46
              · rcases d240 with h47|h47|h47
                · rcases d32 with h48|h48
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 48 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 12 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 24 h48))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 24 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 24 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 24 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.mul_le_mul_left 6 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 3 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h46) (Nat.mul_le_mul_left 21 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 153 h12) (Nat.add_le_add (Nat.mul_le_mul_left 30 h17) (Nat.mul_le_mul_left 16 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 33 h23) (Nat.add_le_add (Nat.mul_le_mul_left 7 h26) (Nat.mul_le_mul_left 35 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h29) (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.mul_le_mul_left 90 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h46) (Nat.mul_le_mul_left 84 h47))))); clear * - zz; omega
              · rcases d29 with h47|h47
                · rcases d240 with h48|h48|h48
                  · rcases d179 with h49|h49
                    · rcases d30 with h50|h50
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 24 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h48) (Nat.mul_le_mul_left 24 h50))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h6) (Nat.add_le_add (Nat.mul_le_mul_left 382 h12) (Nat.mul_le_mul_left 177 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 17 h23) (Nat.add_le_add (Nat.mul_le_mul_left 43 h25) (Nat.mul_le_mul_left 45 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h29) (Nat.add_le_add (Nat.mul_le_mul_left 27 h30) (Nat.mul_le_mul_left 382 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h47) (Nat.mul_le_mul_left 92 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h49) (Nat.mul_le_mul_left 108 h50))))); clear * - zz; omega
                    · rcases d178 with h50|h50
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 234 h12) (Nat.add_le_add (Nat.mul_le_mul_left 33 h15) (Nat.mul_le_mul_left 106 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 19 h23) (Nat.add_le_add (Nat.mul_le_mul_left 42 h25) (Nat.mul_le_mul_left 35 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h29) (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.mul_le_mul_left 231 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 60 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 84 h49) (Nat.mul_le_mul_left 45 h50))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 48 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 24 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h48) (Nat.mul_le_mul_left 12 h50))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 18 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.mul_le_mul_left 6 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 3 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h47) (Nat.mul_le_mul_left 21 h48))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h17) (Nat.mul_le_mul_left 4 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h23) (Nat.add_le_add h26 (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.mul_le_mul_left 3 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                · rcases d240 with h48|h48|h48
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 46 h12) (Nat.mul_le_mul_left 17 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 8 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h37) (Nat.mul_le_mul_left 8 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                  · rcases d28 with h49|h49
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.add_le_add (Nat.mul_le_mul_left 90 h12) (Nat.mul_le_mul_left 43 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h26) (Nat.mul_le_mul_left 20 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h29) (Nat.add_le_add (Nat.mul_le_mul_left 12 h30) (Nat.mul_le_mul_left 90 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h45) (Nat.mul_le_mul_left 6 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 42 h48) (Nat.mul_le_mul_left 9 h49))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 48 h12) (Nat.mul_le_mul_left 20 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 6 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h37) (Nat.mul_le_mul_left 6 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h48) (Nat.mul_le_mul_left 3 h49))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h17) (Nat.mul_le_mul_left 4 h22))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h23) (Nat.add_le_add h26 (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 4 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h37) (Nat.mul_le_mul_left 9 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
            · rcases d240 with h46|h46|h46
              · rcases d176 with h47|h47
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 234 h12) (Nat.add_le_add (Nat.mul_le_mul_left 33 h15) (Nat.mul_le_mul_left 106 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 19 h23) (Nat.add_le_add (Nat.mul_le_mul_left 42 h25) (Nat.mul_le_mul_left 35 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h29) (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.mul_le_mul_left 231 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 84 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h46) (Nat.mul_le_mul_left 45 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 234 h12) (Nat.add_le_add (Nat.mul_le_mul_left 33 h15) (Nat.mul_le_mul_left 106 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 19 h23) (Nat.add_le_add (Nat.mul_le_mul_left 42 h25) (Nat.mul_le_mul_left 35 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h29) (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.mul_le_mul_left 231 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 45 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h46) (Nat.mul_le_mul_left 84 h47))))); clear * - zz; omega
              · rcases d176 with h47|h47
                · rcases d27 with h48|h48
                  · rcases d177 with h49|h49
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 222 h12) (Nat.mul_le_mul_left 106 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 40 h23) (Nat.add_le_add (Nat.mul_le_mul_left 30 h26) (Nat.mul_le_mul_left 50 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h29) (Nat.add_le_add (Nat.mul_le_mul_left 30 h30) (Nat.mul_le_mul_left 222 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h45) (Nat.mul_le_mul_left 93 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h48) (Nat.mul_le_mul_left 24 h49))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 222 h12) (Nat.mul_le_mul_left 106 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 40 h23) (Nat.add_le_add (Nat.mul_le_mul_left 30 h26) (Nat.mul_le_mul_left 50 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h29) (Nat.add_le_add (Nat.mul_le_mul_left 30 h30) (Nat.mul_le_mul_left 222 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 93 h46) (Nat.mul_le_mul_left 24 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h48) (Nat.mul_le_mul_left 27 h49))))); clear * - zz; omega
                  · rcases d26 with h49|h49
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 96 h12) (Nat.mul_le_mul_left 46 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h26) (Nat.mul_le_mul_left 20 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h29) (Nat.add_le_add (Nat.mul_le_mul_left 12 h30) (Nat.mul_le_mul_left 96 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 39 h46) (Nat.mul_le_mul_left 6 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.mul_le_mul_left 18 h49))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 87 h12) (Nat.add_le_add (Nat.mul_le_mul_left 17 h17) (Nat.mul_le_mul_left 14 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h36) (Nat.add_le_add (Nat.mul_le_mul_left 18 h37) (Nat.mul_le_mul_left 9 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h39) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h47) (Nat.mul_le_mul_left 12 h49))))); clear * - zz; omega
                · rcases d175 with h48|h48
                  · rcases d26 with h49|h49
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 222 h12) (Nat.mul_le_mul_left 106 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 40 h23) (Nat.add_le_add (Nat.mul_le_mul_left 30 h26) (Nat.mul_le_mul_left 50 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h29) (Nat.add_le_add (Nat.mul_le_mul_left 30 h30) (Nat.mul_le_mul_left 222 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 93 h46) (Nat.mul_le_mul_left 27 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h48) (Nat.mul_le_mul_left 18 h49))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 87 h12) (Nat.add_le_add (Nat.mul_le_mul_left 17 h17) (Nat.mul_le_mul_left 14 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h36) (Nat.add_le_add (Nat.mul_le_mul_left 18 h37) (Nat.mul_le_mul_left 9 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h39) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.mul_le_mul_left 12 h49))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 17 h17) (Nat.mul_le_mul_left 14 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 42 h37) (Nat.mul_le_mul_left 9 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h39) (Nat.mul_le_mul_left 9 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h46) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h17) h22)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.add_le_add h26 (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 9 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.add_le_add (Nat.mul_le_mul_left 3 h43) (Nat.mul_le_mul_left 12 h46))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h17) h22)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.add_le_add h26 (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 9 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.add_le_add (Nat.mul_le_mul_left 3 h43) (Nat.mul_le_mul_left 12 h44))))); clear * - zz; omega
        · rcases d167 with h44|h44
          · rcases d170 with h45|h45
            · rcases d240 with h46|h46|h46
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 234 h12) (Nat.add_le_add (Nat.mul_le_mul_left 33 h15) (Nat.mul_le_mul_left 106 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 19 h23) (Nat.add_le_add (Nat.mul_le_mul_left 42 h25) (Nat.mul_le_mul_left 35 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h29) (Nat.add_le_add (Nat.mul_le_mul_left 21 h30) (Nat.mul_le_mul_left 231 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 84 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 45 h45) (Nat.mul_le_mul_left 60 h46))))); clear * - zz; omega
              · rcases d171 with h47|h47
                · rcases d173 with h48|h48
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 17 h17) (Nat.mul_le_mul_left 14 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 42 h37) (Nat.mul_le_mul_left 9 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h39) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h46) (Nat.mul_le_mul_left 9 h48))))); clear * - zz; omega
                  · rcases (show r ≤ 3 ∨ 4 ≤ r by clear * - r; omega) with h49|h49
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 51 h12) (Nat.add_le_add (Nat.mul_le_mul_left 14 h17) (Nat.mul_le_mul_left 11 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 48 h37) (Nat.mul_le_mul_left 3 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h46) (Nat.mul_le_mul_left 12 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.mul_le_mul_left 18 h49))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h12) (Nat.add_le_add (Nat.mul_le_mul_left 13 h17) (Nat.mul_le_mul_left 7 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 6 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h38) (Nat.mul_le_mul_left 9 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h48) (Nat.mul_le_mul_left 30 h49))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h12) (Nat.add_le_add (Nat.mul_le_mul_left 7 h17) (Nat.mul_le_mul_left 7 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 24 h37) (Nat.mul_le_mul_left 6 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h39) (Nat.mul_le_mul_left 6 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h46) (Nat.mul_le_mul_left 9 h47))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h22) (Nat.mul_le_mul_left 3 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h26) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 9 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.add_le_add (Nat.mul_le_mul_left 3 h45) (Nat.mul_le_mul_left 12 h46))))); clear * - zz; omega
            · rcases d169 with h46|h46
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h15) (Nat.mul_le_mul_left 11 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 14 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 51 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h38) (Nat.mul_le_mul_left 18 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h45) (Nat.mul_le_mul_left 15 h46))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h15) (Nat.mul_le_mul_left 11 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 14 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 51 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h38) (Nat.mul_le_mul_left 18 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h44) (Nat.mul_le_mul_left 24 h46))))); clear * - zz; omega
          · rcases d164 with h45|h45
            · rcases d165 with h46|h46
              · rcases (show x ≤ 10 ∨ 11 ≤ x by clear * - x; omega) with h47|h47
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h17) (Nat.mul_le_mul_left 7 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 26 h37) (Nat.mul_le_mul_left 7 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h46) (Nat.mul_le_mul_left 2 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.add_le_add (Nat.mul_le_mul_left 24 h15) (Nat.mul_le_mul_left 43 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 18 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h38) (Nat.mul_le_mul_left 9 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 30 h47))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h12) (Nat.add_le_add (Nat.mul_le_mul_left 3 h15) (Nat.mul_le_mul_left 11 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 14 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 51 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h38) (Nat.mul_le_mul_left 18 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h45) (Nat.mul_le_mul_left 24 h46))))); clear * - zz; omega
            · rcases d160 with h46|h46
              · rcases (show j ≤ 4 ∨ 5 ≤ j by clear * - j; omega) with h47|h47
                · rcases (show z ≤ 0 ∨ 1 ≤ z by clear * - z; omega) with h48|h48
                  · rcases (show u ≤ 11 ∨ 12 ≤ u by clear * - u; omega) with h49|h49
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 127 h12) (Nat.add_le_add (Nat.mul_le_mul_left 21 h23) (Nat.mul_le_mul_left 45 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h28) (Nat.add_le_add (Nat.mul_le_mul_left 18 h29) (Nat.mul_le_mul_left 9 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 h36) (Nat.add_le_add (Nat.mul_le_mul_left 26 h37) (Nat.mul_le_mul_left 55 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h45) (Nat.mul_le_mul_left 17 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h48) (Nat.mul_le_mul_left 22 h49))))); clear * - zz; omega
                    · rcases (show r ≤ 0 ∨ 1 ≤ r by clear * - r; omega) with h50|h50
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.add_le_add (Nat.mul_le_mul_left 15 h25) (Nat.mul_le_mul_left 5 h28))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 31 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h38) (Nat.add_le_add (Nat.mul_le_mul_left 12 h45) (Nat.mul_le_mul_left 13 h46))) (Nat.add_le_add (Nat.mul_le_mul_left 14 h47) (Nat.add_le_add (Nat.mul_le_mul_left 18 h48) (Nat.mul_le_mul_left 15 h50))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h12) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.mul_le_mul_left 15 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 31 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 25 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h47) (Nat.mul_le_mul_left 18 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h49) (Nat.mul_le_mul_left 50 h50))))); clear * - zz; omega
                  · rcases (show u ≤ 11 ∨ 12 ≤ u by clear * - u; omega) with h49|h49
                    · rcases (show w ≤ 4 ∨ 5 ≤ w by clear * - w; omega) with h50|h50
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h12) (Nat.add_le_add (Nat.mul_le_mul_left 14 h23) (Nat.mul_le_mul_left 5 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h28) (Nat.add_le_add (Nat.mul_le_mul_left 24 h29) (Nat.mul_le_mul_left 3 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h36) (Nat.add_le_add (Nat.mul_le_mul_left 18 h37) (Nat.mul_le_mul_left 38 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h45) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h48) (Nat.mul_le_mul_left 36 h50))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h12) (Nat.add_le_add (Nat.mul_le_mul_left 9 h17) h23)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.add_le_add h28 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h31) (Nat.add_le_add (Nat.mul_le_mul_left 12 h36) (Nat.mul_le_mul_left 6 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h46) (Nat.mul_le_mul_left 22 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 40 h49) (Nat.mul_le_mul_left 76 h50))))); clear * - zz; omega
                    · rcases (show r ≤ 0 ∨ 1 ≤ r by clear * - r; omega) with h50|h50
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 5 h28))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 31 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h39) (Nat.add_le_add (Nat.mul_le_mul_left 12 h45) (Nat.mul_le_mul_left 13 h46))) (Nat.add_le_add (Nat.mul_le_mul_left 14 h47) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 15 h50))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h12) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.mul_le_mul_left 5 h28))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 31 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h38) (Nat.add_le_add (Nat.mul_le_mul_left 15 h39) (Nat.mul_le_mul_left 25 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h47) (Nat.mul_le_mul_left 12 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h49) (Nat.mul_le_mul_left 50 h50))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.add_le_add (Nat.mul_le_mul_left 24 h15) (Nat.mul_le_mul_left 13 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 37 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 18 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h38) (Nat.mul_le_mul_left 9 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h45) (Nat.mul_le_mul_left 60 h47))))); clear * - zz; omega
              · rcases (show a ≤ 0 ∨ 1 ≤ a by clear * - a; omega) with h47|h47
                · rcases (show j ≤ 3 ∨ 4 ≤ j by clear * - j; omega) with h48|h48
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 37 h2) (Nat.add_le_add (Nat.mul_le_mul_left 55 h12) (Nat.mul_le_mul_left 13 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h36) (Nat.add_le_add (Nat.mul_le_mul_left 5 h37) (Nat.mul_le_mul_left 21 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 14 h48))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.mul_le_mul_left 13 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h23) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 18 h37) (Nat.mul_le_mul_left 21 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h2) (Nat.add_le_add (Nat.mul_le_mul_left 48 h12) (Nat.mul_le_mul_left 13 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h23) (Nat.add_le_add (Nat.mul_le_mul_left 21 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 6 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h37) (Nat.mul_le_mul_left 24 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h46) (Nat.mul_le_mul_left 30 h47))))); clear * - zz; omega
set_option maxHeartbeats 2400000 in
theorem close9Sparse {p f r x m j z a w u t e : ℕ} (h : Layout9 p f r x m j z a w u t e)
    (h36 : r+e ≤ p+f)
    (h37 : e ≤ p+6)
    (h38 : 2*p ≤ f+m)
    (h39 : 2*p+z+a ≤ f+m+1)
    : False := by
  obtain ⟨ox,l,ex,db,bo,fe,ja,za,ov,tr,se,fo,fi,co,sp,hi,fr,fa,ca,ro,ct,au,cr,re,ta⟩ := h
  apply solve9sparse_Solve9Sparse (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (t:=t) (e:=e)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h36
  · exact h37
  · exact h38
  · exact h39
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 41
    · have h := rho 41 (by decide) small
      rw [show slack9 41 = 24 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 42
    · have h := rho 42 (by decide) small
      rw [show slack9 42 = 26 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 43
    · have h := rho 43 (by decide) small
      rw [show slack9 43 = 27 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 44
    · have h := rho 44 (by decide) small
      rw [show slack9 44 = 29 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 45
    · have h := rho 45 (by decide) small
      rw [show slack9 45 = 32 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 47
    · have h := rho 47 (by decide) small
      rw [show slack9 47 = 35 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 48
    · have h := rho 48 (by decide) small
      rw [show slack9 48 = 38 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 49
    · have h := rho 49 (by decide) small
      rw [show slack9 49 = 40 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 51
    · have h := rho 51 (by decide) small
      rw [show slack9 51 = 46 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 32
    · have h := rho 32 (by decide) small
      rw [show slack9 32 = 12 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 33
    · have h := rho 33 (by decide) small
      rw [show slack9 33 = 13 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 37
    · have h := rho 37 (by decide) small
      rw [show slack9 37 = 18 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 20
    · have h := rho 20 (by decide) small
      rw [show slack9 20 = 3 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 22
    · have h := rho 22 (by decide) small
      rw [show slack9 22 = 4 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 24
    · have h := rho 24 (by decide) small
      rw [show slack9 24 = 5 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 25
    · have h := rho 25 (by decide) small
      rw [show slack9 25 = 6 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 26
    · have h := rho 26 (by decide) small
      rw [show slack9 26 = 7 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 28
    · have h := rho 28 (by decide) small
      rw [show slack9 28 = 8 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 29
    · have h := rho 29 (by decide) small
      rw [show slack9 29 = 9 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 30
    · have h := rho 30 (by decide) small
      rw [show slack9 30 = 10 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 31
    · have h := rho 31 (by decide) small
      rw [show slack9 31 = 11 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 32
    · have h := rho 32 (by decide) small
      rw [show slack9 32 = 12 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 33
    · have h := rho 33 (by decide) small
      rw [show slack9 33 = 13 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 34
    · have h := rho 34 (by decide) small
      rw [show slack9 34 = 14 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 35
    · have h := rho 35 (by decide) small
      rw [show slack9 35 = 15 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 20
    · have h := rho 20 (by decide) small
      rw [show slack9 20 = 3 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 30
    · have h := rho 30 (by decide) small
      rw [show slack9 30 = 10 by decide] at h
      omega
    omega
end Alpine

-- Solve9Strict
namespace Alpine
set_option maxHeartbeats 6000000 in
private theorem solve9strict_Solve9Strict {p f r x m j z a w u t e : ℕ}
    (h2 : 0 ≤ r)
    (h6 : 0 ≤ z)
    (h7 : 0 ≤ a)
    (h12 : f+1 ≤ p)
    (h13 : f ≤ 15)
    (h15 : p ≤ r+9)
    (h16 : p+f ≤ r+24)
    (h17 : x ≤ p)
    (h19 : 4*p+z ≤ f+x+m+e)
    (h20 : x+z ≤ e)
    (h22 : 2*j ≤ m)
    (h23 : 2*j ≤ p)
    (h24 : a ≤ j)
    (h25 : a ≤ z)
    (h26 : 2*j+z ≤ m+a)
    (h27 : 4*j+z+3*t ≤ 2*m+a)
    (h28 : x+2*j+3*t ≤ 2*p)
    (h29 : 2*m ≤ 2*j+z+a+2*w+t)
    (h30 : 8*p+4*m+z+4*w ≤ 2*f+2*x+4*j+3*a+4*u+3*t+2*e)
    (h32 : m+w ≤ j+u)
    (h33 : 4*p+z ≤ f+x+m+e)
    (h36 : r+e+1 ≤ p+f)
    (h37 : e ≤ p+5)
    (h38 : 2*p ≤ f+m)
    (d31 : r+29 ≤ f+e ∨ 4*p+u ≤ f+x+e+31)
    (d33 : r+31 ≤ f+e ∨ 4*p+u ≤ f+x+e+36)
    (d34 : r+32 ≤ f+e ∨ 4*p+u ≤ f+x+e+38)
    (d37 : r+35 ≤ f+e ∨ 4*p+u ≤ f+x+e+47)
    (d39 : r+37 ≤ f+e ∨ 4*p+u ≤ f+x+e+53)
    (d70 : r+46 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+30)
    (d79 : r+55 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+53)
    (d96 : x+32 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+e+9)
    (d101 : x+37 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+e+15)
    (d160 : p+x+16 ≤ f+3*r+m+e ∨ 2*p+2*r+u+2 ≤ f+x+e)
    (d164 : p+x+20 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e)
    (d167 : p+x+23 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+2)
    (d171 : p+x+27 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+5)
    (d178 : p+x+34 ≤ f+3*r+m+e ∨ 2*p+2*r+u ≤ f+x+e+11)
    (d240 : 4*p+j+z+a+16 ≤ f+x+2*m+e ∨ 4*p+2*a+u+2 ≤ f+x+2*m+e ∨ a+u ≤ j+z)
    (d247 : 4*p+j+z+a+23 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+2 ∨ a+u ≤ j+z)
    : False := by
  rcases d79 with h39|h39
  · have zz := (Nat.add_le_add (Nat.mul_le_mul_left 2 h16) (Nat.add_le_add h36 h39)); clear * - zz; omega
  · rcases d70 with h40|h40
    · rcases d39 with h41|h41
      · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h41)); clear * - zz; omega
      · rcases d247 with h42|h42|h42
        · rcases d37 with h43|h43
          · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h43)); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h13) (Nat.mul_le_mul_left 54 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h37) (Nat.mul_le_mul_left 54 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 12 h43))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h7) (Nat.add_le_add (Nat.mul_le_mul_left 18 h13) (Nat.mul_le_mul_left 24 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h17) (Nat.add_le_add (Nat.mul_le_mul_left 3 h20) (Nat.mul_le_mul_left 7 h23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h40) (Nat.mul_le_mul_left 12 h42))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h15) (Nat.mul_le_mul_left 12 h20))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h22) (Nat.add_le_add (Nat.mul_le_mul_left 8 h25) (Nat.mul_le_mul_left 5 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 6 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h37) (Nat.add_le_add (Nat.mul_le_mul_left 6 h40) (Nat.mul_le_mul_left 12 h42))))); clear * - zz; omega
    · rcases d101 with h41|h41
      · rcases d247 with h42|h42|h42
        · rcases d34 with h43|h43
          · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h43)); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 46 h12) (Nat.mul_le_mul_left 17 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 8 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h37) (Nat.mul_le_mul_left 8 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 12 h43))))); clear * - zz; omega
        · rcases d33 with h43|h43
          · have zz := (Nat.add_le_add h16 (Nat.add_le_add h37 h43)); clear * - zz; omega
          · rcases d31 with h44|h44
            · rcases d240 with h45|h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 24 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h44) (Nat.mul_le_mul_left 12 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 18 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h17) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.mul_le_mul_left 6 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.mul_le_mul_left 6 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h37) (Nat.mul_le_mul_left 3 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h44) (Nat.mul_le_mul_left 21 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 23 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h19) (Nat.mul_le_mul_left 8 h20))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h22) (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 30 h37))) (Nat.add_le_add (Nat.add_le_add h38 (Nat.mul_le_mul_left 3 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h44) (Nat.mul_le_mul_left 12 h45))))); clear * - zz; omega
            · rcases d240 with h45|h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 46 h12) (Nat.mul_le_mul_left 17 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 8 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h37) (Nat.mul_le_mul_left 8 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 12 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 48 h12) (Nat.mul_le_mul_left 20 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 6 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h37) (Nat.mul_le_mul_left 6 h41)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h44) (Nat.mul_le_mul_left 21 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 76 h12) (Nat.add_le_add (Nat.mul_le_mul_left 21 h19) (Nat.mul_le_mul_left 15 h20))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 8 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h37) (Nat.mul_le_mul_left 27 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h41) (Nat.mul_le_mul_left 24 h45))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 76 h12) (Nat.add_le_add (Nat.mul_le_mul_left 21 h19) (Nat.mul_le_mul_left 15 h20))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 8 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h37) (Nat.mul_le_mul_left 27 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h41) (Nat.mul_le_mul_left 24 h42))))); clear * - zz; omega
      · rcases d171 with h42|h42
        · rcases d240 with h43|h43|h43
          · rcases d96 with h44|h44
            · rcases d178 with h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 67 h12) (Nat.add_le_add (Nat.mul_le_mul_left 11 h15) (Nat.mul_le_mul_left 31 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 67 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h41) (Nat.mul_le_mul_left 18 h43)) (Nat.add_le_add h44 (Nat.mul_le_mul_left 12 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 38 h12) (Nat.mul_le_mul_left 16 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 17 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 38 h37) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h44) (Nat.mul_le_mul_left 12 h45))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 166 h12) (Nat.add_le_add (Nat.mul_le_mul_left 24 h15) (Nat.mul_le_mul_left 75 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h20) (Nat.add_le_add (Nat.mul_le_mul_left 13 h23) (Nat.mul_le_mul_left 31 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 25 h28) (Nat.add_le_add (Nat.mul_le_mul_left 30 h29) (Nat.mul_le_mul_left 15 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 168 h37) (Nat.mul_le_mul_left 32 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h43) (Nat.mul_le_mul_left 60 h44))))); clear * - zz; omega
          · rcases d96 with h44|h44
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.mul_le_mul_left 20 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 42 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h41) (Nat.add_le_add (Nat.mul_le_mul_left 21 h43) (Nat.mul_le_mul_left 6 h44))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h17) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 18 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h42) (Nat.add_le_add (Nat.mul_le_mul_left 9 h43) (Nat.mul_le_mul_left 3 h44))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 606 h12) (Nat.add_le_add (Nat.mul_le_mul_left 133 h19) (Nat.mul_le_mul_left 107 h20))) (Nat.add_le_add (Nat.mul_le_mul_left 232 h23) (Nat.add_le_add (Nat.mul_le_mul_left 48 h24) (Nat.mul_le_mul_left 80 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h29) (Nat.add_le_add (Nat.mul_le_mul_left 48 h30) (Nat.mul_le_mul_left 126 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 252 h37) (Nat.mul_le_mul_left 209 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 42 h42) (Nat.mul_le_mul_left 192 h43))))); clear * - zz; omega
        · rcases d240 with h43|h43|h43
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 30 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 25 h17) (Nat.add_le_add h23 (Nat.mul_le_mul_left 3 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.mul_le_mul_left 3 h30))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h37) (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 12 h43))))); clear * - zz; omega
          · rcases d164 with h44|h44
            · rcases d167 with h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h17) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 18 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h42) (Nat.add_le_add (Nat.mul_le_mul_left 9 h43) (Nat.mul_le_mul_left 3 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h17) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 18 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h43) (Nat.add_le_add (Nat.mul_le_mul_left 3 h44) (Nat.mul_le_mul_left 3 h45))))); clear * - zz; omega
            · rcases d160 with h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h17) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 18 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h43) (Nat.add_le_add (Nat.mul_le_mul_left 3 h44) (Nat.mul_le_mul_left 3 h45))))); clear * - zz; omega
              · rcases (show j ≤ 3 ∨ 4 ≤ j by clear * - j; omega) with h46|h46
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h2) (Nat.add_le_add (Nat.mul_le_mul_left 31 h12) (Nat.mul_le_mul_left 13 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.add_le_add (Nat.mul_le_mul_left 5 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 10 h36) (Nat.mul_le_mul_left 8 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h38) (Nat.mul_le_mul_left 9 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h45) (Nat.mul_le_mul_left 8 h46))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h2) (Nat.add_le_add (Nat.mul_le_mul_left 21 h12) (Nat.mul_le_mul_left 13 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h23) (Nat.add_le_add (Nat.mul_le_mul_left 3 h26) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 18 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h38) (Nat.mul_le_mul_left 9 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h45) (Nat.mul_le_mul_left 12 h46))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2 (Nat.add_le_add (Nat.mul_le_mul_left 7 h12) (Nat.mul_le_mul_left 3 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h24) (Nat.add_le_add (Nat.mul_le_mul_left 8 h26) (Nat.mul_le_mul_left 2 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h29) (Nat.add_le_add h30 (Nat.mul_le_mul_left 2 h32))) (Nat.add_le_add (Nat.add_le_add h36 h37) (Nat.add_le_add (Nat.mul_le_mul_left 4 h38) (Nat.mul_le_mul_left 6 h43))))); clear * - zz; omega
set_option maxHeartbeats 2400000 in
theorem close9Strict {p f r x m j z a w u t e : ℕ} (h : Layout9 p f r x m j z a w u t e)
    (h36 : r+e+1 ≤ p+f)
    (h37 : e ≤ p+5)
    (h38 : 2*p ≤ f+m)
    : False := by
  obtain ⟨ox,l,ex,db,bo,fe,ja,za,ov,tr,se,fo,fi,co,sp,hi,fr,fa,ca,ro,ct,au,cr,re,ta⟩ := h
  apply solve9strict_Solve9Strict (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (t:=t) (e:=e)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h36
  · exact h37
  · exact h38
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 48
    · have h := rho 48 (by decide) small
      rw [show slack9 48 = 38 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 49
    · have h := rho 49 (by decide) small
      rw [show slack9 49 = 40 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 45
    · have h := rho 45 (by decide) small
      rw [show slack9 45 = 32 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 31
    · have h := rho 31 (by decide) small
      rw [show slack9 31 = 11 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 36
    · have h := rho 36 (by decide) small
      rw [show slack9 36 = 17 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 22
    · have h := rho 22 (by decide) small
      rw [show slack9 22 = 4 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 26
    · have h := rho 26 (by decide) small
      rw [show slack9 26 = 7 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 33
    · have h := rho 33 (by decide) small
      rw [show slack9 33 = 13 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 22
    · have h := rho 22 (by decide) small
      rw [show slack9 22 = 4 by decide] at h
      omega
    omega
end Alpine

-- Solve9Two
namespace Alpine
set_option maxHeartbeats 6000000 in
private theorem solve9two_Solve9Two {p f r x m j z a w u t e : ℕ}
    (h6 : 0 ≤ z)
    (h7 : 0 ≤ a)
    (h12 : f+1 ≤ p)
    (h13 : f ≤ 15)
    (h15 : p ≤ r+9)
    (h16 : p+f ≤ r+24)
    (h17 : x ≤ p)
    (h19 : 4*p+z ≤ f+x+m+e)
    (h20 : x+z ≤ e)
    (h23 : 2*j ≤ p)
    (h25 : a ≤ z)
    (h26 : 2*j+z ≤ m+a)
    (h27 : 4*j+z+3*t ≤ 2*m+a)
    (h28 : x+2*j+3*t ≤ 2*p)
    (h29 : 2*m ≤ 2*j+z+a+2*w+t)
    (h30 : 8*p+4*m+z+4*w ≤ 2*f+2*x+4*j+3*a+4*u+3*t+2*e)
    (h36 : r+e ≤ p+f+1)
    (h37 : x+70 ≤ 3*p+r+u)
    (d0 : f+3 ≤ p ∨ f+x ≤ p+r+1)
    (d35 : r+32 ≤ f+e ∨ 4*p+u ≤ f+x+e+38)
    (d36 : r+33 ≤ f+e ∨ 4*p+u ≤ f+x+e+41)
    (d37 : r+34 ≤ f+e ∨ 4*p+u ≤ f+x+e+44)
    (d38 : r+35 ≤ f+e ∨ 4*p+u ≤ f+x+e+47)
    (d40 : r+37 ≤ f+e ∨ 4*p+u ≤ f+x+e+53)
    (d72 : r+47 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+31)
    (d78 : r+53 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+47)
    (d80 : r+55 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+e+53)
    (d245 : 4*p+j+z+a+20 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e ∨ a+u ≤ j+z)
    (d246 : 4*p+j+z+a+21 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+1 ∨ a+u ≤ j+z)
    (d248 : 4*p+j+z+a+23 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+2 ∨ a+u ≤ j+z)
    (d250 : 4*p+j+z+a+25 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+3 ∨ a+u ≤ j+z)
    (d254 : 4*p+j+z+a+29 ≤ f+x+2*m+e ∨ 4*p+2*a+u ≤ f+x+2*m+e+6 ∨ a+u ≤ j+z)
    : False := by
  rcases d80 with h38|h38
  · have zz := (Nat.add_le_add (Nat.mul_le_mul_left 2 h16) (Nat.add_le_add h36 h38)); clear * - zz; omega
  · rcases d72 with h39|h39
    · rcases d245 with h40|h40|h40
      · rcases d78 with h41|h41
        · have zz := (Nat.add_le_add (Nat.mul_le_mul_left 2 h16) (Nat.add_le_add h36 h41)); clear * - zz; omega
        · rcases d254 with h42|h42|h42
          · rcases d40 with h43|h43
            · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h43))); clear * - zz; omega
            · rcases d38 with h44|h44
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h44))); clear * - zz; omega
              · rcases d37 with h45|h45
                · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h45))); clear * - zz; omega
                · rcases d0 with h46|h46
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 54 h15) (Nat.mul_le_mul_left 25 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 42 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h39) (Nat.mul_le_mul_left 12 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h45) (Nat.mul_le_mul_left 84 h46))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 59 h12) (Nat.mul_le_mul_left 29 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 42 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h39) (Nat.mul_le_mul_left 12 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h45) (Nat.mul_le_mul_left 25 h46))))); clear * - zz; omega
          · rcases d40 with h43|h43
            · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h43))); clear * - zz; omega
            · rcases d38 with h44|h44
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h44))); clear * - zz; omega
              · rcases d37 with h45|h45
                · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h45))); clear * - zz; omega
                · rcases d36 with h46|h46
                  · rcases d250 with h47|h47|h47
                    · rcases d0 with h48|h48
                      · have zz := (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h36 (Nat.add_le_add h46 h48))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 83 h12) (Nat.mul_le_mul_left 53 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h45) (Nat.mul_le_mul_left 24 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 25 h48))))); clear * - zz; omega
                    · rcases d0 with h48|h48
                      · have zz := (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h36 (Nat.add_le_add h46 h48))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 83 h12) (Nat.mul_le_mul_left 53 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h40) (Nat.mul_le_mul_left 12 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h46) (Nat.mul_le_mul_left 25 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 125 h12) (Nat.add_le_add (Nat.mul_le_mul_left 15 h15) (Nat.mul_le_mul_left 55 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h20) (Nat.add_le_add (Nat.mul_le_mul_left 15 h23) (Nat.mul_le_mul_left 56 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h28) (Nat.add_le_add (Nat.mul_le_mul_left 36 h29) (Nat.mul_le_mul_left 18 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h36) (Nat.mul_le_mul_left 30 h37)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h40) (Nat.mul_le_mul_left 102 h47))))); clear * - zz; omega
                  · rcases d0 with h47|h47
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h15) (Nat.mul_le_mul_left 25 h17))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 42 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h37) (Nat.mul_le_mul_left 12 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h46) (Nat.mul_le_mul_left 84 h47))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 59 h12) (Nat.mul_le_mul_left 5 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 42 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h37) (Nat.mul_le_mul_left 12 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h46) (Nat.mul_le_mul_left 25 h47))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 125 h12) (Nat.add_le_add (Nat.mul_le_mul_left 15 h15) (Nat.mul_le_mul_left 55 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h20) (Nat.add_le_add (Nat.mul_le_mul_left 15 h23) (Nat.mul_le_mul_left 56 h26)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h28) (Nat.add_le_add (Nat.mul_le_mul_left 36 h29) (Nat.mul_le_mul_left 18 h30))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h36) (Nat.mul_le_mul_left 30 h37)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h40) (Nat.mul_le_mul_left 102 h42))))); clear * - zz; omega
      · rcases d40 with h41|h41
        · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h41))); clear * - zz; omega
        · rcases d38 with h42|h42
          · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h42))); clear * - zz; omega
          · rcases d37 with h43|h43
            · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h43))); clear * - zz; omega
            · rcases d36 with h44|h44
              · rcases d0 with h45|h45
                · have zz := (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h36 (Nat.add_le_add h44 h45))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h12) (Nat.add_le_add (Nat.mul_le_mul_left 26 h15) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h27) (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 30 h36) (Nat.mul_le_mul_left 9 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h43) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 16 h45))))); clear * - zz; omega
              · rcases d0 with h45|h45
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 36 h15) (Nat.mul_le_mul_left 26 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 45 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h37) (Nat.mul_le_mul_left 21 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 90 h45))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h15) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h27) (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 24 h36) (Nat.mul_le_mul_left 6 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h40) (Nat.add_le_add (Nat.mul_le_mul_left 9 h44) (Nat.mul_le_mul_left 16 h45))))); clear * - zz; omega
      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 81 h12) (Nat.add_le_add (Nat.mul_le_mul_left 117 h13) (Nat.mul_le_mul_left 70 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 88 h19) (Nat.add_le_add (Nat.mul_le_mul_left 20 h20) (Nat.mul_le_mul_left 59 h23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 h26) (Nat.add_le_add (Nat.mul_le_mul_left 30 h28) (Nat.mul_le_mul_left 36 h29))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h30) (Nat.mul_le_mul_left 144 h36)) (Nat.add_le_add (Nat.mul_le_mul_left 74 h37) (Nat.mul_le_mul_left 146 h40))))); clear * - zz; omega
    · rcases d246 with h40|h40|h40
      · rcases d35 with h41|h41
        · rcases d0 with h42|h42
          · have zz := (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h36 (Nat.add_le_add h41 h42))); clear * - zz; omega
          · rcases d248 with h43|h43|h43
            · rcases d37 with h44|h44
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h44))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 83 h12) (Nat.mul_le_mul_left 53 h15))) (Nat.add_le_add h23 (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.mul_le_mul_left 5 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h41) (Nat.mul_le_mul_left 25 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 12 h44))))); clear * - zz; omega
            · rcases d37 with h44|h44
              · have zz := (Nat.add_le_add (Nat.add_le_add h12 h15) (Nat.add_le_add h16 (Nat.add_le_add h36 h44))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.add_le_add (Nat.mul_le_mul_left 94 h12) (Nat.mul_le_mul_left 52 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add (Nat.mul_le_mul_left 10 h28) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.add_le_add (Nat.mul_le_mul_left 63 h36) (Nat.mul_le_mul_left 6 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h41) (Nat.mul_le_mul_left 32 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h43) (Nat.mul_le_mul_left 6 h44))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 98 h12) (Nat.add_le_add (Nat.mul_le_mul_left 32 h15) (Nat.mul_le_mul_left 6 h20))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h23) (Nat.add_le_add (Nat.mul_le_mul_left 30 h26) (Nat.mul_le_mul_left 20 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h29) (Nat.add_le_add (Nat.mul_le_mul_left 12 h30) (Nat.mul_le_mul_left 63 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h37) (Nat.mul_le_mul_left 33 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 57 h43))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h13) h36) (Nat.add_le_add h37 h41)); clear * - zz; omega
      · rcases d36 with h41|h41
        · rcases d0 with h42|h42
          · have zz := (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h36 (Nat.add_le_add h41 h42))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.add_le_add (Nat.mul_le_mul_left 82 h12) (Nat.mul_le_mul_left 52 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 10 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 6 h30) (Nat.mul_le_mul_left 54 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h39) (Nat.mul_le_mul_left 21 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h41) (Nat.mul_le_mul_left 26 h42))))); clear * - zz; omega
        · rcases d35 with h42|h42
          · rcases d0 with h43|h43
            · have zz := (Nat.add_le_add (Nat.add_le_add h15 h16) (Nat.add_le_add h36 (Nat.add_le_add h42 h43))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h15) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h27) (Nat.add_le_add (Nat.mul_le_mul_left 2 h28) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h30) (Nat.add_le_add (Nat.mul_le_mul_left 24 h36) (Nat.mul_le_mul_left 6 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h40) (Nat.add_le_add (Nat.mul_le_mul_left 9 h41) (Nat.mul_le_mul_left 16 h43))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h13) h36) (Nat.add_le_add h37 h42)); clear * - zz; omega
      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 81 h12) (Nat.add_le_add (Nat.mul_le_mul_left 117 h13) (Nat.mul_le_mul_left 70 h16))) (Nat.add_le_add (Nat.mul_le_mul_left 88 h19) (Nat.add_le_add (Nat.mul_le_mul_left 20 h20) (Nat.mul_le_mul_left 59 h23)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 h26) (Nat.add_le_add (Nat.mul_le_mul_left 30 h28) (Nat.mul_le_mul_left 36 h29))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h30) (Nat.mul_le_mul_left 144 h36)) (Nat.add_le_add (Nat.mul_le_mul_left 74 h37) (Nat.mul_le_mul_left 146 h40))))); clear * - zz; omega
set_option maxHeartbeats 2400000 in
theorem close9Two {p f r x m j z a w u t e : ℕ} (h : Layout9 p f r x m j z a w u t e)
    (h36 : r+e ≤ p+f+1)
    (h37 : x+70 ≤ 3*p+r+u)
    (d0 : f+3 ≤ p ∨ f+x ≤ p+r+1)
    : False := by
  obtain ⟨ox,l,ex,db,bo,fe,ja,za,ov,tr,se,fo,fi,co,sp,hi,fr,fa,ca,ro,ct,au,cr,re,ta⟩ := h
  apply solve9two_Solve9Two (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (t:=t) (e:=e)
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact h36
  · exact h37
  · exact d0
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 49
    · have h := rho 49 (by decide) small
      rw [show slack9 49 = 40 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 50
    · have h := rho 50 (by decide) small
      rw [show slack9 50 = 43 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 51
    · have h := rho 51 (by decide) small
      rw [show slack9 51 = 46 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,k2,k3,k4,sz,rho⟩ := cr
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 20
    · have h := rho 20 (by decide) small
      rw [show slack9 20 = 3 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 22
    · have h := rho 22 (by decide) small
      rw [show slack9 22 = 4 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 24
    · have h := rho 24 (by decide) small
      rw [show slack9 24 = 5 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 28
    · have h := rho 28 (by decide) small
      rw [show slack9 28 = 8 by decide] at h
      omega
    omega
end Alpine

-- Focus9
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n d : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {U S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 1300000 in
theorem exclude9 (reg : ∀ v, (G.neighborSet v).ncard = 3) (no : long G 7)
    (w : remaining16 col U S T i 9 d) : False := by
  obtain ⟨s,eq,anc,⟨f,img,adj,kind⟩,pref,shore,data,_,loss,_⟩ := w
  let D := sat G U
  let Q := roots G col i S
  let R := localRoots G col i D S
  let L := middle G col i D S T
  let F := farLinks G col i S T
  let p := cross G R (D ∩ T)
  let r := (doubleRoot G R L).card
  let A := core18 G col i D S T
  let e := cross G A Dᶜ
  change Data G D A 9 d F p r (p+F-r) at data
  have cap := data.cut
  have sr := data.small
  have pos := data.pos
  have cc := data.eq
  have lo := data.low
  unfold inward at cap
  have dec : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [dec] at cap
  have small : A.card ≤ 164 := Nat.le_of_lt_succ (s.short9 reg no eq data.subset data.half
    (cap.trans sr))
  obtain ⟨pay,fee⟩ : ∃ pay, tier9 U.card A.card pay := by
    unfold tier9
    by_cases h : U.card < 660 ∨ 897 ≤ U.card
    · exact ⟨0,.inl ⟨rfl,h⟩⟩
    by_cases a : A.card < 70
    · exact ⟨1,.inr (.inl ⟨rfl,by omega,by omega,a⟩)⟩
    exact ⟨2,.inr (.inr ⟨rfl,by omega,by omega,by omega⟩)⟩
  have strong : e+r+1 ≤ p+F+pay := by
    have u : e < cross G A (D \ A)+pay :=
      s.delete9 reg no eq fee small data.subset pos (by omega)
    clear * - u cap cc;omega
  have lim : pay ≤ 2 := by clear * - fee;unfold tier9 at fee;omega
  have rt : R ⊆ D ∩ T := fun _ h => mem_inter.mpr
    ⟨(mem_inter.mp h).2,shore.contains (mem_inter.mp h).1⟩
  have tree : ShortTree G col S R (D ∩ T) i 9 f :=
    ⟨reg,no,anc,img,fun a => adj a (a+1) (Grove.next (by decide) a),
     shore.off.mono_left inter_subset_right,rt,inter_subset_left,by decide,le_rfl⟩
  obtain ⟨x,m,j,z,a,v,u,t,layout,size,above,pair,bound⟩ :=
    s.layout9 reg no eq shore tree data small (show e+r ≤ p+F+1 by clear * - lim strong;omega)
  change Layout9 p F r x m j z a v u t e at layout
  change A.card+x = u+r+3*p at size
  change x+(poor G D Q 0).card ≤ (poor G D Q 2).card+r at above
  change 3*(9-d)+F ≤ p+(poor G D Q 0).card+(poor G D Q 1).card at loss
  have surplus := shore.surplus
  have first : 3+F ≤ p+(poor G D Q 0).card+(poor G D Q 1).card := by
    clear * - surplus loss;omega
  have basic (h : F+3 ≤ p ∨ F+x ≤ p+r+1) : False := by
    by_cases big : pay = 2
    · have large : A.card ≥ 70 := by clear * - big fee;unfold tier9 at fee;omega
      exact close9Two layout (by clear * - strong big;omega) (by clear * - large size;omega) h
    exact close9Center layout (by clear * - big strong lim;omega) h
  have off : ¬ ordinary16 G D 9 := by
    intro ord
    have t0 : (poor G D Q 0).card = 0 := ordinaryPoor reg anc (pref ord) 0 (by decide)
    have t1 : (poor G D Q 1).card = 0 := ordinaryPoor reg anc (pref ord) 1 (by decide)
    exact basic (.inl (by clear * - t0 t1 first;omega))
  have risk : (poor G D Q 0).card + (poor G D Q 1).card ≤ 2 := by
    have m : plain G col D S 9 ∨ ∃ f : Fin (2*9) ↪ Fin n, S = univ.image f ∧
        (∀ i j, (i.val+1=j.val ∨ i.val+1=2*9 ∧ j.val=0) → G.Adj (f i) (f j)) ∧ centered G D 9 f :=
      kind.imp_right (fun k => ⟨f,img,adj,k⟩)
    exact (Nat.add_le_add (poorBound reg anc rfl D 0) (poorBound reg anc rfl D 1)).trans
      (risk16 col reg S 9 (by decide) m i).1
  have all : Q ⊆ D := by
    by_contra miss
    obtain ⟨x0,q,o⟩ := not_subset.mp miss
    have t0 : 1 ≤ (poor G D Q 0).card := card_pos.mpr ⟨x0,mem_filter.mpr ⟨q,o⟩⟩
    have hc : centered G D 9 f := by
      rcases kind with (ord|⟨_,sub,_⟩|⟨bad,_⟩)|h
      · exact (off ⟨f,adj,img ▸ ord⟩).elim
      · obtain ⟨y,hy,ad⟩ := (root_mem q).2.2
        exact (o (depthStep (i:=0) reg (sub hy) ad.symm)).elim
      · omega
      exact h
    have t2 : (poor G D Q 2).card ≤ 3 := (poorBound reg anc rfl D 2).trans
      (center9 reg img tree.cyc hc)
    exact basic (.inr (by clear * - t0 t2 above lo;omega))
  have act : e ≤ p+5+pay := by
    obtain ⟨J,dj,jt,near,ex,jp,total⟩ := activeWitness9 reg all (s.closedDegree reg no) shore
    change Disjoint A J at dj
    change J.card ≤ (poor G D Q 1).card at jp
    change 3*(9-d)+F ≤ 9+J.card+r at total
    have sub : A ∪ J ⊆ D := union_subset data.subset (jt.trans inter_subset_left)
    have cnt := card_union_of_disjoint dj
    have strict := s.delete9 reg no eq fee small sub (by clear * - cnt pos;omega)
      (by clear * - jp cnt risk;omega)
    have h : e+J.card < cross G A (D \ A)+pay := adjustCut9 reg dj sub near ex strict
    clear * - h total surplus cap cc;omega
  unfold tier9 at fee
  rcases fee with ⟨rfl,out⟩|⟨rfl,low,hi,lt⟩|⟨rfl,_,_,lge⟩
  · have sep : separated9 G D := by
      intro x hx y hy edge outx
      apply independentExits reg hx hy edge _ outx
      exact s.delete9 reg no eq (pay:=0) (t:=0) (.inl ⟨rfl,out⟩) (by decide)
        (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [edge.ne]) (by simp [edge.ne])
    exact close9Strict layout (by clear * - strong;omega) act (pair sep)
  · have sp : sparse9 G D := spreadToSparse reg D (s.spread9 reg no eq off low hi)
    exact close9Sparse layout (by clear * - strong;omega) (by clear * - act;omega) (pair sp.1) (bound sp)
  exact close9Big layout (by clear * - strong;omega) (by clear * - act;omega)
    (by clear * - lge size;omega)
end Alpine
end

-- Transfer42
noncomputable section
namespace Splice
open Finset SimpleGraph Grove Classical Alpine Canopy
variable {n m k : ℕ} {G : SimpleGraph (Fin n)} {H : SimpleGraph (Fin m)}
    {W : Finset (Fin n)} {e : Fin n ↪ Fin m}
lemma contained42 {B U : Finset (Fin m)} (l : locked H B)
    (c : H.Coloring (Fin 2)) (r : Cubic H) (no : long H 7) (s : Seed c U)
    (sz : 165 ≤ B.card) (cut : boundary H B ≤ 42) : sat H U ⊆ B := by
  have size : U.card ≤ B.card := by
    by_contra! h
    have a := s.least B (by omega) h
    have b : 42 ≤ price16 c B := by
      unfold price16 offer
      exact (show 42 ≤ fee 8 B.card (q16 c B / 5) by simp [fee]).trans (feeRank (rankLow c _))
    omega
  have := s.half
  have := s.budget r
  exact l _ (by omega) (fun x hx => two.mpr (s.closedDegree r no x hx))
open Direct20
variable {S D B : Finset (Fin n)}
private lemma divide42_Transfer42 (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (block : Force.Blocked G col S) (a : Anchored G S k) (lo : 8 ≤ k) :
    ∃ T i d, Canopy.Shore G col D S T i k d := by
  have := a.size
  obtain ⟨i,j,X,Y,Z,W,d,ne,s,t,dj,all,l,u,_⟩ :=
    Force.divide col reg block (by omega : 7 ≤ S.card) a.out a.indep
  have card : (D ∩ (X ∪ Y)).card + (D ∩ (Z ∪ W)).card ≤ D.card := by
    rw [← card_union_of_disjoint (dj.mono inter_subset_right inter_subset_right)]
    exact card_le_card (union_subset inter_subset_left inter_subset_left)
  by_cases h : 2*(D ∩ (X ∪ Y)).card ≤ D.card
  · exact ⟨_,_,_,Canopy.toShore reg a ne s t all ⟨l,by omega⟩ h⟩
  rw [union_comm] at all
  exact ⟨_,_,_,Canopy.toShore reg a ne.symm t s all ⟨l,by omega⟩ (by omega)⟩
set_option maxHeartbeats 1300000 in
lemma localResult42 [NeZero n] (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7)
    (l : locked G B) (sz : 165 ≤ B.card) (cut : boundary G B ≤ 42)
    (bad : ∀ S ⊆ B, ∀ k, 8 ≤ k → Anchored G S k → Force.Blocked G col S)
    {U : Finset (Fin n)} (s : Seed col U) :
    ∃ S T i k d, remaining16 col U S T i k d := by
  let D := sat G U
  let k := rank16 col D
  have lo : 8 ≤ k := rankLow col D
  obtain ⟨S,anc,f,eq,adj,kind,pref⟩ := anchor16 col reg no (s.cycle reg no) rfl
  have sub : S ⊆ D := by
    rcases kind with (a|⟨_,a,_⟩|⟨_,_,a,_⟩)|⟨_,u,b,h⟩
    · exact a.trans (depth_bounds reg D _).1
    · exact a.trans (depth_bounds reg D _).1
    · exact a.trans (depth_bounds reg D _).1
    rw [eq]
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (depth_bounds reg D _).1 (h j)
  have incl := sub.trans (contained42 l col reg no s sz cut)
  obtain ⟨T,i,d,shore⟩ := divide42_Transfer42 (D:=D) col reg (bad S incl k lo anc) anc lo
  have risk := risk16 (D:=D) col reg S k lo (kind.imp_right fun h => ⟨f,eq,adj,h⟩) i
  obtain ⟨data,full,loss⟩ := collect16 reg anc (s.closedDegree reg no) risk shore
  refine ⟨S,T,i,k,d,s,rfl,anc,⟨f,eq,adj,kind⟩,pref,shore,data,full,loss,?_⟩
  let A := core18 G col i D S T
  have cap := data.cut.trans data.small
  unfold inward at cap
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at cap
  change cross G A (D \ A) ≤ 3*k-3 at cap
  by_cases sm : k ≤ 11
  · exact .inl ⟨lo,sm,s.smallShore reg lo sm data.subset data.half cap⟩
  have mid : 12 ≤ k := by omega
  by_cases m : k ≤ 18
  · exact .inr (.inl ⟨mid,m,s.shortShore reg no mid m data.subset data.pos data.half
      (cap.trans (by omega))⟩)
  have lim : k ≤ rankLimit D.card := s.levels reg no (show 14 ≤ k by omega)
  exact .inr (.inr ⟨by omega,highSize16 (by omega : 18 < k) lim,lim⟩)

open OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1 (coreRank)
set_option maxHeartbeats 2400000 in
lemma chosen {n : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7) :
    ∃ U, Seed col U ∧ rank16 col (sat G U) = Classical.choose (coreRank col (fun D j => (fun S : Finset (Fin n) => S.filter fun x => (S.filter (G.Adj x)).card = 3)^[j] D)) := by
  have eq : (fun (D : Finset (Fin n)) (j : ℕ) => (fun S : Finset (Fin n) => S.filter fun x =>
      (S.filter (G.Adj x)).card = 3)^[j] D) = Grove.depths G := by
    funext D j
    induction j with
    | zero => rfl
    | succ j ih =>
      change (Grove.inner G)^[j+1] D = Grove.depths G D (j+1)
      rw [Function.iterate_succ_apply',Grove.depths]
      exact congrArg (Grove.inner G) ih
  rw [congrArg (fun d => Classical.choose (coreRank col d)) eq]
  obtain ⟨U,s⟩ := selectSeed col reg no
  obtain ⟨V,p,a,b⟩ := (Classical.choose_spec (coreRank col (Grove.depths G)) ⟨U,s.start,s.cut⟩).1
  refine ⟨V,⟨p.1,p.2,?_⟩,b⟩
  exact fun W w lt => lt_of_not_ge (fun h => a W lt ⟨w,h⟩)

theorem localMatch42 [NeZero n] (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7)
    (l : locked G B) (sz : 165 ≤ B.card) (cut : boundary G B ≤ 42)
    (bound : (let k := Classical.choose (coreRank col (fun D j => (fun S : Finset (Fin n) => S.filter fun x => (S.filter (G.Adj x)).card = 3)^[j] D)); k = 9)) :
    ∃ S ⊆ B, S.Nonempty ∧ Dense G S ∧ ∃ m, Mate G m ∧ ∀ x ∈ S, m x ∉ S := by
  by_contra fail
  have bad (S : Finset (Fin n)) (sub : S ⊆ B) (k : ℕ) (lo : 8 ≤ k)
      (a : Anchored G S k) : Force.Blocked G col S := by
    by_contra free
    obtain ⟨M,hm,cross⟩ := Force.extend col reg free a.out a.indep
    rw [Subgraph.isPerfectMatching_iff] at hm
    choose m edge uniq using hm
    have := a.size
    apply fail
    refine ⟨S,sub,card_pos.mp (by omega),?_,m,⟨fun x => M.adj_sub (edge x),
      fun x => (uniq _ _ (edge x).symm).symm⟩,?_⟩
    · intro x hx
      have out : ((nbr G univ x) \ S).card = 1 := by
        rw [← Set.ncard_coe_finset]
        have e : (↑((nbr G univ x) \ S) : Set (Fin n)) = G.neighborSet x \ (↑S : Set (Fin n)) := by
          ext; simp [nbr]
        rw [e,a.out x hx]
      have h := card_sdiff_add_card_inter (nbr G univ x) S
      rw [out,degree reg,show nbr G univ x ∩ S = nbr G S x by ext; simp [nbr,and_comm]] at h
      exact two.mpr (by omega)
    intro x hx
    obtain ⟨y,g,ny⟩ := Set.nonempty_of_ncard_ne_zero (show
        (G.neighborSet x \ (S : Set (Fin n))).ncard ≠ 0 by rw [a.out x hx]; decide)
    have eq := uniq x y (cross x y g (fun h => ny (h.mp hx)))
    exact eq ▸ ny
  obtain ⟨U,s,eq⟩ := chosen col reg no
  obtain ⟨S,T,i,k,d,w⟩ := localResult42 col reg no l sz cut bad s
  dsimp only at bound
  rw [← eq, w.2.1] at bound
  obtain rfl : k = 9 := bound
  exact exclude9 reg no w
end Splice
end

open Splice Grove
theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1.H2 := by
  intro n inst G col reg no dense B l sz price bound
  have cut : boundary G B ≤ 42 := by
    unfold boundary nbr
    have eq : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
      Subsingleton.elim _ _
    rw [eq]
    exact price
  obtain ⟨S,sub,pos,den,m,hm,off⟩ := localMatch42 col reg no l sz cut bound
  exact ⟨S,sub,pos,den,m,hm.adj,hm.rev,off⟩
