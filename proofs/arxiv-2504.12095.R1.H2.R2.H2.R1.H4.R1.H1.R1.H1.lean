import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1

-- Credit: @ArneDeutsch
/-!
# Local matching at rank up to eight or from twelve to eighteen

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
lemma walkWithin (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (m : y ∈ depths G D (j+i)) (hp : p ∈ routes G T i x y) :
    p.toFinset ⊆ depths G D j ∧ p ∈ routes G (depths G D j) i x y := by
  induction i generalizing x y p with
  | zero =>
    rw [show p = [y] from mem_singleton.mp hp]
    simp [routes];exact m
  | succ i ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨ne,edge⟩ := mem_erase.mp hz
    have e := (mem_filter.mp edge).2
    have u : z ∈ depths G D (j+i) := depthStep reg m e
    obtain ⟨s,t⟩ := ih u hq
    rw [List.toFinset_cons]
    refine ⟨insert_subset (depth_mono reg D (by omega : j ≤ j+i.succ) m) s,?_⟩
    exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨ne,mem_filter.mpr
      ⟨depth_mono reg D (by omega : j ≤ j+i) u,e⟩⟩,mem_image.mpr ⟨q,t,rfl⟩⟩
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

-- Spacing
namespace Grove
open SimpleGraph Finset Classical
section Paths
variable {V : Type} [Fintype V] {G : SimpleGraph V} {D T : Finset V}
  {x y z : V} {i j a b : ℕ} {p : List V}
lemma depthBack (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hp : p ∈ routes G T i x y) (endp : p.getLast? = some z)
    (m : z ∈ depths G D (j+i)) : y ∈ depths G D j ∧ p.toFinset ⊆ depths G D j := by
  induction i generalizing x y p j with
  | zero =>
    rw [show p = [y] from mem_singleton.mp hp] at endp ⊢
    obtain rfl : y = z := by simpa using endp
    exact ⟨m,by simpa using m⟩
  | succ i ih =>
    obtain ⟨w,hw,t⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp t
    obtain ⟨u,rfl⟩ := starts hq
    rw [show j+i.succ=j+1+i by omega] at m
    obtain ⟨wm,s⟩ := ih hq endp m
    have e := (mem_filter.mp (mem_erase.mp hw).2).2
    have l := depthStep reg wm e.symm
    rw [List.toFinset_cons]
    exact ⟨l,insert_subset l (s.trans (depth_mono reg D (by omega : j ≤ j+1)))⟩
lemma depthBoth (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hp : p ∈ routes G T i x y) (endp : p.getLast? = some z)
    (l : y ∈ depths G D (j+a)) (r : z ∈ depths G D (j+b))
    (cap : i ≤ a+b) : p.toFinset ⊆ depths G D j := by
  induction i generalizing x y p a with
  | zero =>
    rw [show p = [y] from mem_singleton.mp hp]
    simpa using depth_mono reg D (Nat.le_add_right j a) l
  | succ i ih =>
    cases a with
    | zero =>
      exact (depthBack reg hp endp
        (depth_mono reg D (by omega : j+i.succ ≤ j+b) r)).2
    | succ a =>
      obtain ⟨w,hw,t⟩ := mem_biUnion.mp hp
      obtain ⟨q,hq,rfl⟩ := mem_image.mp t
      obtain ⟨u,rfl⟩ := starts hq
      have e := (mem_filter.mp (mem_erase.mp hw).2).2
      have wm : w ∈ depths G D (j+a) := depthStep reg l e
      rw [List.toFinset_cons]
      exact insert_subset (depth_mono reg D (Nat.le_add_right _ _) l)
        (ih hq endp wm (by omega))
lemma nearMeeting (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {w v : V} {q : List V}
    (hp : p ∈ routes G T i x y) (hq : q ∈ routes G T b w v)
    (eq : p.getLast? = q.getLast?) (l : y ∈ depths G D (j+a))
    (r : v ∈ depths G D (j+a)) (cap : i+b ≤ 2*a) :
    p.toFinset ⊆ depths G D j := by
  by_cases sm : i ≤ a
  · exact (walkWithin reg (depth_mono reg D (Nat.add_le_add_left sm j) l) hp).1
  obtain ⟨t,tend⟩ : ∃ t, p.getLast? = some t := by
    obtain ⟨u,rfl⟩ := starts hp
    exact ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  have sub := (walkWithin (j:=j+(a-b)) reg
    (depth_mono reg D (by omega : j+(a-b)+b ≤ j+a) r) hq).1
  have m : t ∈ q.toFinset := by
    obtain ⟨_,e⟩ := List.getLast?_eq_some_iff.mp (eq.symm.trans tend)
    rw [e];simp
  exact depthBoth reg hp tend l (sub m) (by omega)
end Paths
variable {n k i j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {y z : Fin n} {p q : List (Fin n)}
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
lemma sumPool (G : SimpleGraph V) (sub : R ⊆ T) (h : ℕ) (F : List V → ℕ) :
    ∑ p ∈ pool G R T h, F p = ∑ j ∈ range h, ∑ p ∈ stage G R T j, F p := by
  unfold pool
  apply sum_biUnion
  intro u _ v _ ne
  refine disjoint_left.mpr fun p hp hq => ne ?_
  exact Nat.succ.inj ((stageInfo sub hp).1.symm.trans (stageInfo sub hq).1)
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
def walks (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (S T : Finset (Fin n)) (i : Fin 2) (h : ℕ) :=
  pool G (roots G col i S) T h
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
def weightAt {V : Type} (m : ℕ) (p : List V) := if steps p ≤ m then 2 else 1
lemma fourSum {V : Type} {G : SimpleGraph V} {R T : Finset V} (sub : R ⊆ T) (m : ℕ) :
    ∑ p ∈ pool G R T 4, weightAt m p =
      ∑ j ∈ range 4, (stage G R T j).card * (if j+1 ≤ m then 2 else 1) := by
  rw [sumPool G sub]
  refine sum_congr rfl fun j _ => sum_const_nat ?_
  intro p hp
  rw [weightAt,(stageInfo sub hp).1]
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
lemma threeCross (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (xs : X ⊆ L)
    (ys : Y ⊆ L) (zs : Z ⊆ L) (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z) :
    cross G X T + cross G Y T + cross G Z T ≤ cross G L T := by
  rw [← splitLeft G T xy,← splitLeft G T (disjoint_union_left.mpr ⟨xz,yz⟩)]
  exact crossSub G (union_subset (union_subset xs ys) zs) Subset.rfl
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
lemma ShortTree.two (eight : k = 8) {U : Finset (List (Fin n))} (sub : U ⊆ pool G R T 4)
    (endp : ∀ p ∈ U, tip p = v) : U.card ≤ 2 := by
  have data (w : ↥U) := b.word (sub w.property)
  unfold fromRoot at data
  choose pos root m e path using data
  have len (w : ↥U) := (poolInfo b.sub (sub w.property)).2.1
  have last (w : ↥U) : w.val.getLast? = some v :=
    (tipSpec (path w)).trans (congrArg some (endp _ w.property))
  let a : Arrivals G T f col (↥U) 4 :=
    ⟨pos,root,fun w => w.val,b.cyc,b.out,fun w => b.sub (m w),e,
     fun u w => (b.color (m u)).trans (b.color (m w)).symm,
     fun w => toBall (path w) (len w),fun u w => (last u).trans (last w).symm,
     fun _ _ _ eq => Subtype.ext eq⟩
  have := b.hi
  have := b.lo
  have m := a.shortBound b.no b.anchor b.mem b.off (by decide) (by omega)
  rw [Fintype.card_coe] at m
  omega
theorem ShortTree.unique (hp : p ∈ pool G R T 4) (hq : q ∈ pool G R T 4)
    (len : steps p + steps q ≤ 5)
    (eq : tip p = tip q) : p = q := by
  by_contra ne
  obtain ⟨lim,⟨t,a⟩⟩ := b.collision (b.word hp) (b.word hq)
    (poolInfo b.sub hp).2.1 (poolInfo b.sub hq).2.1 eq ne
  have := b.hi
  omega
theorem ShortTree.weight (eight : k = 8) :
    ∑ p ∈ pool G R T 4, weightAt 1 p ≤ 2*(T \ R).card := by
  rw [← sum_fiberwise_of_maps_to (fun _ hp => b.middle hp),mul_comm]
  apply sum_le_card_nsmul
  intro v _
  let U := (pool G R T 4).filter (fun p => tip p = v)
  change ∑ p ∈ U, weightAt 1 p ≤ 2
  have sub : U ⊆ pool G R T 4 := filter_subset _ _
  have last : ∀ p ∈ U, tip p = v := fun _ h => (mem_filter.mp h).2
  by_cases early : ∃ p ∈ U, steps p ≤ 1
  · obtain ⟨p,hp,l⟩ := early
    have e : U = {p} := by
      ext q
      rw [mem_singleton]
      constructor
      · intro hq
        have := (poolInfo b.sub (sub hq)).2.1
        exact b.unique (sub hq) (sub hp) (by omega) ((last _ hq).trans (last _ hp).symm)
      · rintro rfl;exact hp
    rw [e,sum_singleton,weightAt,if_pos l]
  push Not at early
  rw [sum_const_nat (f:=weightAt 1) (s:=U) (m:=1) (fun p hp => if_neg (not_le_of_gt (early p hp)) :
    ∀ p ∈ U, weightAt 1 p = 1),mul_one]
  exact b.two eight sub last
theorem ShortTree.volume (eight : k = 8) :
    2*(stage G R T 0).card + (stage G R T 1).card + (stage G R T 2).card +
      (stage G R T 3).card ≤ 2*(T \ R).card := by
  have h := b.weight eight
  rw [fourSum b.sub] at h
  norm_num [sum_range_succ] at h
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
lemma ShortTree.four (v : Fin n) : (wordsAt G R T 3 v).card ≤ 2 :=
  b.two eight (fun _ m => inPool (by decide : 3 < 4) (mem_filter.mp m).1)
    (fun _ m => (mem_filter.mp m).2)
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
lemma ShortTree.atThird (v : Fin n) : (wordsAt G R T 2 v).card ≤ 2 :=
  b.two eight (fun _ m => inPool (by decide : 2 < 4) (mem_filter.mp m).1)
    (fun _ m => (mem_filter.mp m).2)
lemma ShortTree.fifth {U : Finset (List (Fin n))} (sub : U ⊆ pool G R T 5)
    (endp : ∀ p ∈ U, tip p = v) : U.card ≤ 4 := by
  have data (w : ↥U) := b.word (sub w.property)
  unfold fromRoot at data
  choose pos root m e path using data
  have len (w : ↥U) := (poolInfo b.sub (sub w.property)).2.1
  have last (w : ↥U) : w.val.getLast? = some v :=
    (tipSpec (path w)).trans (congrArg some (endp _ w.property))
  let a : Arrivals G T f col (↥U) 5 :=
    ⟨pos,root,fun w => w.val,b.cyc,b.out,fun w => b.sub (m w),e,
     fun u w => (b.color (m u)).trans (b.color (m w)).symm,
     fun w => toBall (path w) (len w),fun u w => (last u).trans (last w).symm,
     fun _ _ _ eq => Subtype.ext eq⟩
  have := b.hi
  have := b.lo
  have m := a.shortBound b.no b.anchor b.mem b.off (by decide) (by omega)
  rw [Fintype.card_coe] at m
  omega
lemma ShortTree.fiveCap (v : Fin n) : (wordsAt G R T 4 v).card ≤ 4 :=
  b.fifth eight (fun _ m => pool5 (mem_filter.mp m).1)
    (fun _ m => (mem_filter.mp m).2)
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
lemma ShortTree.paths (vz : v ∈ sites G R T 2) :
    (wordsAt G R T 2 v).card = 1 + flag (doubles G R T) v := by
  have := hasWord vz
  have := b.atThird eight v
  have e : v ∈ doubles G R T ↔ (wordsAt G R T 2 v).card = 2 := by
    simp [doubles,wordsAt,vz]
  unfold flag
  simp only [e]
  split <;> omega
lemma ShortTree.totalPaths :
    (stage G R T 2).card = (sites G R T 2).card + (doubles G R T).card := by
  have inc : ∀ p ∈ stage G R T 2, tip p ∈ sites G R T 2 :=
    fun _ h => mem_image_of_mem _ h
  have e := sum_fiberwise_of_maps_to inc (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [← e]
  change ∑ x ∈ sites G R T 2, (wordsAt G R T 2 x).card = _
  rw [sum_congr rfl (fun _ h => b.paths eight h), sum_add_distrib,
      sumFlag (show doubles G R T ⊆ sites G R T 2 from filter_subset _ _)]
  simp
lemma ShortTree.neighbors (be : B = ((T \ R) \ sites G R T 0) \ sites G R T 1)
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
    (b.parentCount vz).trans (b.paths eight vz)
  omega
end Alpine
end
end

-- Pressure8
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
lemma ShortTree.pressure (wt : W ⊆ T) (off : Disjoint W (sites G R T 1))
    (ez : Z = sites G R T 2) (hj : H ⊆ doubles G R T) (wW : w ∈ W) :
    (nbr G Z w).card + (nbr G H w).card ≤ (wordsAt G R T 3 w).card := by
  have hz : H ⊆ Z := by rw [ez];exact hj.trans (filter_subset _ _)
  have nh : nbr G H w ⊆ nbr G Z w := filter_subset_filter (G.Adj w) hz
  have t := grow (U:=Z) (wt wW) (disjoint_left.mp off wW)
  have h (z) (m : z ∈ nbr G Z w) :
      1 + flag (nbr G H w) z ≤ (wordsAt G R T 2 z).card := by
    obtain ⟨zz,wz⟩ := mem_filter.mp m
    rw [b.paths eight (ez ▸ zz)]
    by_cases h : z ∈ H
    · simp [flag,h,wz,nbr,hj h]
    simp [flag,h,nbr]
  have s := (sum_le_sum h).trans t
  rw [sum_add_distrib,sumFlag nh] at s
  simpa using s
lemma ShortTree.spread8 (bt : B ⊆ T) (off : Disjoint W (sites G R T 1))
    (ez : Z = sites G R T 2) (hj : H ⊆ doubles G R T) (zv : Z ⊆ V)
    (ev : V = B.filter fun x => col x ≠ i) (ew : W = B.filter fun x => col x = i) :
    cross G Z W + cross G H W ≤ 2*W.card ∧
    cross G Z W + 3*cross G H W ≤ 4*(V \ Z).card + 2*cross G W Bᶜ := by
  let E := V \ Z
  let mass := fun w => (nbr G Z w).card + (nbr G H w).card
  have wt : W ⊆ T := by rw [ew];exact (filter_subset _ _).trans bt
  have vt : V ⊆ T := by rw [ev];exact (filter_subset _ _).trans bt
  have hz : H ⊆ Z := by rw [ez];exact hj.trans (filter_subset _ _)
  have hit {w} (h : w ∈ W) := b.pressure eight wt off ez hj h
  have two (w) (m : w ∈ W) : mass w ≤ 2 := (hit m).trans (b.four eight w)
  rw [swapCross G Z W,swapCross G H W]
  constructor
  · have s := sum_le_card_nsmul W _ 2 two
    unfold mass at s
    rw [sum_add_distrib] at s
    exact s.trans (mul_comm _ _).le
  have traffic : ∑ w ∈ W, (nbr G E w).card * mass w ≤ E.card*4 := by
    refine totalSide G W E 4 mass ?_
    intro x hx
    obtain ⟨xv,xz⟩ := mem_sdiff.mp hx
    have g := (grow (U:=W) (vt xv) (show x ∉ sites G R T 2 by rw [← ez]; exact xz)).trans
      (b.fiveCap eight x)
    exact (sum_le_sum (fun w h => hit (mem_filter.mp h).1)).trans g
  have pay (w) (m : w ∈ W) :
      (nbr G Z w).card + 3*(nbr G H w).card ≤
      (nbr G E w).card * mass w + 2*(nbr G Bᶜ w).card := by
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
    have low : (nbr G Z w).card + (nbr G H w).card ≤ 2 := two w m
    by_cases zero : mass w = 0
    · unfold mass at zero;omega
    by_cases one : mass w = 1
    · rw [one,mul_one]
      unfold mass at one
      omega
    rw [show mass w = 2 by have := two w m;omega]
    unfold mass at zero one
    omega
  have result := sum_le_sum pay
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at result
  rw [mul_comm 4]
  exact result.trans (Nat.add_le_add_right traffic _)
end Alpine
end

-- Width8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
omit [NeZero (2*k)] [Nonempty (Fin n)] in
lemma trimLayer8 {J : Finset (Fin n)} {m d : ℕ}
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
    cross G Z W+J.card+cross G Z Tᶜ = 2*Z.card ∧ cross G H W = H.card := by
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
  refine ⟨H,P,a,pz,hj,ja,by omega,by omega,by omega,by omega,by omega,?_⟩
  have one (v) (hv : v ∈ H) : (nbr G W v).card = 1 := by
    obtain ⟨j,e⟩ := mem_sdiff.mp hv
    have s := jz j
    obtain ⟨eq,h⟩ := adj v s
    rw [cost v s,show flag E v = 0 by simp [flag,e],show flag J v = 1 by simp [flag,j]] at h
    omega
  unfold cross
  rw [sum_const_nat one,mul_one]
end Alpine
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
set_option maxHeartbeats 1000000 in
lemma ShortTree.width8 (b : ShortTree G col S R T i k f) (eight : k = 8) {m d j z : ℕ}
    (be : B = ((T \ R) \ sites G R T 0) \ sites G R T 1)
    (ez : Z = sites G R T 2) (sz : m = (stage G R T 2).card)
    (jj : j = (doubles G R T).card) (zz : z = cross G Z Tᶜ)
    (cap : boundary G B+d ≤ 2*m)
    (out : ∀ v ∈ Z, (nbr G Tᶜ v).card ≤ 1) :
    ∃ (C : Finset (Fin n)) (a w : ℕ), a ≤ j ∧ a ≤ z ∧
      C.card+j+z = B.card+a ∧ boundary G C+d+j+z+a ≤ 2*m ∧
      2*m ≤ 2*w+2*j+z+a ∧ 4*m+z+2*d+4*w ≤ 4*B.card+4*j+3*a ∧
      d+2*z+6*w ≤ 3*B.card ∧ m+w ≤ B.card+j ∧ z+2*j ≤ m+a := by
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
  have size : m = Z.card + (doubles G R T).card := by rw [sz,ez,b.totalPaths eight]
  obtain ⟨H,P,a,pz,hj,ja,le,cnt,cut,ex,zw,hw⟩ := trimLayer8 b.reg (zv.trans vb) jz cap size out
    (fun v h => b.neighbors eight be (W:=W) rfl (ez ▸ h))
  have off : Disjoint W (sites G R T 1) := by
    apply Disjoint.mono_left wb
    rw [be]
    exact disjoint_sdiff_self_left
  obtain ⟨spread,more⟩ := b.spread8 eight bt off ez hj zv rfl rfl
  have := card_le_card pz
  have := card_sdiff_add_card_eq_card (pz.trans (zv.trans vb))
  have := card_le_card zv
  obtain ⟨total,bd,diff⟩ := colorSides col i b.reg (V:=V) (W:=W) (B:=B) rfl rfl
  have sub := crossSub G zv (Subset.rfl : Bᶜ ⊆ Bᶜ)
  have rem := card_sdiff_add_card_eq_card zv
  exact ⟨B \ P,a,W.card,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
end Alpine
end
end

-- Partners8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (b : ShortTree G col S R T i k f)
include b
lemma ShortTree.partner (eight : k = 8) {a : Fin (2*k)} (ur : u ∈ R) (au : G.Adj (f a) u)
    (hp : p ∈ routes G T 3 u u) (dbl : doubledAt G R T p) :
    ∃ (l : Fin (2*k)) (v : Fin n) (s : List (Fin n)), v ∈ R ∧ G.Adj (f l) v ∧
      (l-a).val = 8 ∧ s ∈ routes G T 6 (f l) v ∧
      s.getLast? = some u ∧ s.reverse.take 4 = p := by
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
  refine ⟨l,v,[v,r,s,z,y,x,u],vr,lv,by omega,?_,rfl,rfl⟩
  exact prepend vr' rt (fun h => b.out l (h ▸ rt))
    (prepend rs st sv (prepend st' zt tr (prepend yz.symm yt neq
      (prepend xy.symm xt (Ne.symm zx) (prepend ux.symm (b.sub ur) (Ne.symm yu)
        (mem_singleton_self _))))))
lemma ShortTree.partnerUnique (eight : k = 8) (ur : u ∈ R) (hp : p ∈ routes G T 3 u u)
    (hq : q ∈ routes G T 3 u u) (dp : doubledAt G R T p) (dq : doubledAt G R T q) :
    p = q := by
  obtain ⟨a,au⟩ := b.source ur
  obtain ⟨l,v,s,vr,lv,lo,sv,es,p'⟩ := b.partner eight ur au hp dp
  obtain ⟨m,w,t,wr,mw,low,tw,et,q'⟩ := b.partner eight ur au hq dq
  have ends := es.trans et.symm
  have agree : l = m := sub_left_inj.mp (show l-a = m-a from Fin.ext (lo.trans low.symm))
  subst m
  have e := b.anchor.indep lv mw (fun h => disjoint_left.mp b.off (b.sub vr) (h.mp (b.mem l)))
    (fun h => disjoint_left.mp b.off (b.sub wr) (h.mp (b.mem l)))
  subst w
  have e := same (forest_of_no_ring col (b.no univ)) (mem_univ _) lv
    (globalBall (toBall sv le_rfl) (by decide)) (globalBall (toBall tw le_rfl) (by decide)) ends
  rw [← p',← q',e]
theorem ShortTree.doubles8 (eight : k = 8) :
    2*(doubles G R T).card + (doubleRoot G R (T \ R)).card ≤ cross G R T := by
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
  let L := T \ R
  let A := R.filter fun v => 0 < (nbr G L v).card
  have act (u) (ur : u ∈ R) (p) (hp : p ∈ routes G T 3 u u) : u ∈ A := by
    obtain ⟨a,_,_,_,at',_,_,ua,_⟩ := triple hp
    have free := rootFree (G:=G) (col:=col) (i:=i) (R:=R) (fun _ m => b.color m) ur a ua
    exact mem_filter.mpr ⟨ur,card_pos.mpr
      ⟨a,mem_filter.mpr ⟨mem_sdiff.mpr ⟨at',free⟩,ua⟩⟩⟩
  have le : W.card ≤ A.card := by
    have r (p) (hp : p ∈ W) : ∃ u ∈ R, p ∈ routes G T 3 u u :=
      inStage.mp (mem_filter.mp hp).1
    choose! parent m h using r
    exact card_le_card_of_injOn parent (fun p hp => act _ (m _ hp) p (h _ hp))
      (fun p hp q hq e =>
        b.partnerUnique eight (m _ hp) (h _ hp) (e.symm ▸ h _ hq) (dp _ hp) (dp _ hq))
  have bound : A.card + (doubleRoot G R L).card ≤ cross G R L := by
    unfold A doubleRoot cross
    rw [card_filter,card_filter,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    split_ifs <;> omega
  rw [← rootsCross b.eq (show L = T \ R from rfl)]
  change 2*Z.card + (doubleRoot G R L).card ≤ _
  omega
end Alpine
end

-- Delete8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A D U : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
theorem Seed.deleteFlat (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (sub : A ⊆ sat G U) (pos : 0 < A.card) (keep : 165 ≤ (U \ A).card)
    (flat : price16 col U ≤ offer col (rank16 col (sat G U)) (U \ A)) :
    cross G A (sat G U)ᶜ < cross G A (sat G U \ A) := by
  have dec := deltaCut reg (D:=sat G U) rfl sub
  by_cases sm : (U \ A).card < U.card
  · have := s.cut
    have := s.compare reg (sdiff_subset.trans subSat) keep sm
    omega
  have e := eq_of_subset_of_card_le (show U \ A ⊆ U from sdiff_subset) (le_of_not_gt sm)
  have off : A \ U = A := by
    ext x
    have f (m : x ∈ U) : x ∉ A :=
      (mem_sdiff.mp (show x ∈ U \ A by rwa [e])).2
    simp;tauto
  rw [e,off] at dec
  omega
theorem Seed.keep8 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (eq : rank16 col (sat G U) = 8) (sub : A ⊆ sat G U) (pos : 0 < A.card)
    (keep : 165 ≤ (U \ A).card) :
    cross G A (sat G U)ᶜ < cross G A (sat G U \ A) := by
  apply s.deleteFlat reg sub pos keep
  simp [price16,offer,eq,fee]
theorem Seed.extend8 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 8)
    (sub : A ⊆ sat G U) (pos : 0 < A.card) (sm : A.card ≤ 221) :
    cross G A (sat G U)ᶜ < cross G A (sat G U \ A) := by
  apply s.keep8 reg eq sub pos
  have := s.size reg no
  have := card_sdiff_add_card_inter U A
  have := card_le_card (show U ∩ A ⊆ A from inter_subset_right)
  omega
theorem Seed.delete8 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 8)
    (sub : A ⊆ sat G U) (pos : 0 < A.card) (sm : A.card ≤ 164) :
    cross G A (sat G U)ᶜ < cross G A (sat G U \ A) :=
  s.extend8 reg no eq sub pos (by omega)
theorem Seed.remain8 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 8)
    (sub : A ⊆ sat G U) (pos : 0 < A.card) (keep : 165 ≤ (sat G U \ A).card) :
    cross G A (sat G U)ᶜ < cross G A (sat G U \ A) := by
  have bud := s.budget reg
  simp [price16,offer,eq,fee] at bud
  have := card_sdiff_add_card_eq_card sub
  by_cases sm : (sat G U \ A).card < U.card
  · have cmp := s.compare reg sdiff_subset keep sm
    simp [offer,eq,fee] at cmp
    have := splitCut reg sub
    have e : Aᶜ = sat G U \ A ∪ (sat G U)ᶜ := by
      ext x; simp; specialize @sub x; tauto
    have a : boundary G A = cross G A (sat G U \ A) + cross G A (sat G U)ᶜ := by
      rw [outsideEdges,e,splitCross G A (disjoint_compl_right.mono_left sdiff_subset)]
    have := card_le_card (show U ⊆ sat G U from subSat)
    omega
  exact s.extend8 reg no eq sub pos (by omega)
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
theorem Seed.exits8 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 8) {x y : Fin n}
    (hx : x ∈ sat G U) (hy : y ∈ sat G U) (edge : G.Adj x y)
    (out : 0 < (nbr G (sat G U)ᶜ x).card) :
    (nbr G (sat G U)ᶜ y).card = 0 := by
  apply independentExits reg hx hy edge _ out
  exact s.delete8 reg no eq (insert_subset hx (singleton_subset_iff.mpr hy)) (by simp [edge.ne]) (by simp [edge.ne])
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
lemma ShortTree.third (eight : k = 8) :
    2*(stage G R T 2).card ≤ (stage G R T 3).card + 2*cross G (sites G R T 2) Tᶜ := by
  rw [← stageDouble b.reg b.sub]
  apply Nat.add_le_add_left
  rw [← sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem tip hp :
    ∀ p ∈ stage G R T 2, tip p ∈ sites G R T 2)]
  unfold cross
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  let M := (stage G R T 2).filter (fun p => tip p = v)
  have cnt : M.card ≤ 2 := b.two eight (fun _ h => inPool (by decide : 2 < 4)
    (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  apply le_trans _ (Nat.mul_le_mul_right (nbr G Tᶜ v).card cnt)
  apply sum_le_card_nsmul
  intro p hp
  have eq : tip p = v := (mem_filter.mp hp).2
  have := degreeSplit b.reg T v
  rw [escapes,eq]
  omega
omit b in
theorem grow8 {J L : Finset (Fin n)} {d : ℕ}
    (s : Seed col U) (eq : rank16 col (sat G U) = 8)
    (eight : k = 8) (shore : Shore G col (sat G U) S J i k d)
    (tree : ShortTree G col S R (sat G U ∩ J) i k f)
    (lr : L = (sat G U ∩ J) \ R) (sub : L ⊆ J \ roots G col i S) :
    11*cross G R (sat G U ∩ J) ≤
      2*L.card+3*farLinks G col i S J + 2*cross G L (sat G U)ᶜ := by
  let D := sat G U
  let H := D ∩ J
  let X := sites G R H 0
  let Y := sites G R H 1
  let Z := sites G R H 2
  have inside (j) (sm : j < 4) : sites G R H j ⊆ L := by
    rw [lr];exact tree.sitesIn sm
  have odd (j) (hj : j = 0 ∨ j = 2) : cross G (sites G R H j) Hᶜ =
      cross G (sites G R H j) Dᶜ := by
    apply sum_congr rfl
    intro v hv
    have m := (mem_sdiff.mp (sub (inside j (by omega) hv))).1
    apply congrArg Finset.card
    ext w
    by_cases edge : G.Adj v w
    · simp [nbr,H,edge,shore.closed v m (tree.other hj hv) w edge]
    simp [nbr,edge]
  have first := tree.exactStep (j:=0) (by decide)
  have second := tree.exactStep (j:=1) le_rfl
  have third := tree.third eight
  have vol := tree.volume eight
  rw [← lr,startCount] at vol
  rw [startCount,odd 0 (.inl rfl)] at first
  rw [odd 2 (.inr rfl)] at third
  have yy : cross G Y Hᶜ ≤ cross G Y Dᶜ + farLinks G col i S J :=
    (exitUnion G Y D J).trans (Nat.add_le_add_left
      (crossSub G ((inside 1 (by decide)).trans sub) Subset.rfl) _)
  have xyz : cross G X Dᶜ + cross G Y Dᶜ + cross G Z Dᶜ ≤ cross G L Dᶜ :=
    threeCross G _ (inside 0 (by decide)) (inside 1 (by decide)) (inside 2 (by decide))
      (tree.apart (by decide) (by decide)) (tree.apart (by decide) (by decide))
      (tree.apart (by decide) (by decide))
  have no := tree.no
  have reg := tree.reg
  have pair := firstPair8 reg tree inter_subset_left (s.closedDegree reg no)
    (fun _ hx _ hy => s.exits8 reg no eq hx hy)
  dsimp only [X,Y,Z,H,D] at yy xyz first third
  norm_num only [Nat.reduceAdd] at first second
  omega
end Alpine
end

-- Layout8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k i d : ℕ} [NeZero (2*k)] [Nonempty (Fin n)]
    {G : SimpleGraph (Fin n)} {col : G.Coloring (Fin 2)} {color : Fin 2}
    {U D S R L T J : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n}
structure Layout8 (p F r e t x m j z a w u d : ℕ) : Prop where
  size : u+3*p = t+x
  one : x ≤ p
  lower : 2*p ≤ m+F
  few : 2*j+r ≤ p
  odd : z+x ≤ e
  de : d+F+e+x = 4*p
  ja : a ≤ j
  overlap : z+2*j ≤ m+a
  four : 2*m ≤ 2*w+2*j+z+a
  extra : 4*m+z+2*d+4*w ≤ 4*u+4*j+3*a
  forest : u+a < 16+j+z → u+a ≤ j+z ∨ u+2*a+d+2 ≤ 2*m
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
set_option maxHeartbeats 850000 in
lemma ShortTree.layout8 (b : ShortTree G col S R T color k f) (eight : k = 8)
    {p F r e : ℕ} (tl : L = T \ R) (step : p = cross G R T)
    (rr : r = (doubleRoot G R L).card) (low : F+1 ≤ p) (strict : e+r < p+F)
    (side : boundary G L ≤ p+F+e)
    (lim : ∀ v ∈ sites G R T 2, (nbr G Tᶜ v).card ≤ 1)
    (odd : cross G (sites G R T 2) Tᶜ + cross G (sites G R T 0) Tᶜ ≤ e)
    (pair : cross G (sites G R T 1) Tᶜ + 2*cross G (sites G R T 0) Tᶜ ≤ 2*p+F)
    (one : cross G (sites G R T 0) Tᶜ ≤ p) :
    ∃ x m j z a w u g, Layout8 p F r e L.card x m j z a w u g := by
  let X := sites G R T 0
  let Y := sites G R T 1
  let Z := sites G R T 2
  let B := (L \ X) \ Y
  let x := cross G X Tᶜ
  let y := cross G Y Tᶜ
  let m := (stage G R T 2).card
  let z := cross G Z Tᶜ
  let j := (doubles G R T).card
  let g := 4*p-(F+e+x)
  have incl (i) (hi : i < 4) : sites G R T i ⊆ L := by rw [tl];exact b.sitesIn hi
  have rem : B.card + X.card + Y.card = L.card ∧
      boundary G B + 2*x + 2*y ≤ boundary G L + X.card + Y.card :=
    afterTwo b.reg b.sub tl (incl 0 (by decide)) (incl 1 (by decide))
      (b.apart (by decide) (by decide)) (fun _ h => firstSite h) (fun _ h => parentSite h)
  have cx : X.card = p := (b.siteCount (by decide : 0 ≤ 1)).trans
    ((startCount G R T).trans step.symm)
  have cy : Y.card = (stage G R T 1).card := b.siteCount le_rfl
  have s1 : Y.card+x = 2*p := by
    rw [cy,step,← startCount]
    exact b.exactStep (j:=0) (by decide)
  have s2 : m+y = 2*Y.card := by rw [cy]; exact b.exactStep (j:=1) le_rfl
  have few : 2*j+r ≤ p := by rw [rr,tl,step];exact b.doubles8 eight
  change x ≤ p at one
  change y + 2*x ≤ 2*p+F at pair
  have de : g+F+e+x = 4*p := by unfold g;omega
  have cap : boundary G B+g ≤ 2*m := by omega
  have be : B = ((T \ R) \ X) \ Y := by unfold B; rw [tl]
  obtain ⟨C,a,w,ja,_,cnt,cut,four,more,_,_,overlap⟩ :=
    b.width8 eight be (Z:=Z) rfl rfl rfl (z:=z) rfl cap lim
  refine ⟨x,m,j,z,a,w,B.card,g,by omega,one,by omega,few,odd,de,ja,overlap,four,more,?_⟩
  change C.card + j + z = B.card + a at cnt
  change boundary G C + g + j + z + a ≤ 2*m at cut
  intro small
  have := tailForest8 col b.reg b.no (show C.card < 16 by omega)
  omega
end Alpine
end

-- Region8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n d : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {U S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 650000 in
lemma Seed.layout8 (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 8)
    (shore : Shore G col (sat G U) S T i 8 d) {f : Fin (2*8) ↪ Fin n}
    (b : ShortTree G col S (localRoots G col i (sat G U) S) (sat G U ∩ T) i 8 f) :
    let D := sat G U
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let F := farLinks G col i S T
    let p := cross G R (D ∩ T)
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    let e := cross G A Dᶜ
    F+1 ≤ p → e+r < p+F → boundary G A ≤ p+F-r+e →
      ∃ x m j z a w u g, Layout8 p F r e L.card x m j z a w u g := by
  intro D R L F p r A e low strict cost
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
  have pair : cross G Y Hᶜ + 2*cross G X Hᶜ ≤ 2*p+F := by
    have yy : cross G Y Hᶜ ≤ cross G Y Dᶜ + F :=
      (exitUnion G Y D T).trans (Nat.add_le_add_left
        (crossSub G ((site 1 (by decide)).trans (show L ⊆ T \ roots G col i S from
          sdiff_subset_sdiff inter_subset_right Subset.rfl)) Subset.rfl) _)
    have z : cross G Y Dᶜ + 2*cross G X Dᶜ ≤ 2*p :=
      firstPair8 reg b inter_subset_left (s.closedDegree reg no)
        (fun _ hx _ hy => s.exits8 reg no eq hx hy)
    have xo : cross G X Hᶜ = cross G X Dᶜ := out 0 (.inl rfl)
    omega
  have cx : X.card = p := (b.siteCount (by decide : 0 ≤ 1)).trans (startCount G R H)
  have one : cross G X Hᶜ ≤ X.card*1 := sum_le_card_nsmul _ _ _ (each 0 (.inl rfl))
  exact b.layout8 rfl lr rfl rfl low strict (by omega) (each 2 (.inr rfl)) both pair
    (one.trans (by omega))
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
theorem activeWitness16 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (b : Shore G col D S T i k d) :
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let F := farLinks G col i S T
    let p := cross G R (D ∩ T)
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    ∃ J, Disjoint A J ∧ J ⊆ D ∩ T ∧ J.card ≤ cross G J A ∧
      J.card ≤ cross G J Dᶜ ∧ 3*(k-d) + F + p ≤ 2*k + J.card + 2*r := by
  intro R L F p r A
  let Q := roots G col i S
  let W := Q.filter fun x => x ∈ D ∧ (nbr G L x).card = 1
  let J := Q.filter fun x => (x ∈ D ∧ (nbr G L x).card = 1) ∧ (nbr G T x).card = 2
  have rq : R ⊆ Q := inter_subset_left
  have ls : Disjoint L S := b.off.mono_left (sdiff_subset.trans inter_subset_right)
  have singles : W.card + 2*r = p := by
    have e : W = R.filter (fun x => (nbr G L x).card = 1) := by
      ext; simp [W,R,Q,localRoots,and_assoc]
    rw [e]
    exact (singleRoots16 reg rq ls).trans (rootsCross rq (middleEq rfl))
  have count : cross G Q T + W.card ≤ 2*k + J.card := by
    have sz : (∑ _x ∈ Q, (2:ℕ)) = 2*k := by simp [Q,b.number,mul_comm]
    unfold W J cross
    rw [← sz,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    have := forward reg (col:=col) (i:=i) rfl b.off x hx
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
  refine ⟨J,disjoint_union_left.mpr ⟨jl,jk⟩,jt,?_,?_,by omega⟩
  · have one : cross G J L = J.card := by
      rw [cross,sum_const_nat (fun x hx => (step x hx).2.2.1),mul_one]
    exact one.ge.trans (crossSub G Subset.rfl subset_union_left)
  · have e : (∑ _x ∈ J, (1:ℕ)) = J.card := by simp
    rw [← e]
    apply sum_le_sum
    intro x hx
    obtain ⟨q,_,one,two⟩ := step x hx
    have free := rootFree (G:=G) (col:=col) (i:=i) (R:=Q)
      (fun v hv => (root_mem hv).2.1) q
    have inc : nbr G T x ⊆ nbr G L x ∪ nbr G Dᶜ x := by
      intro y hy
      obtain ⟨yt,edge⟩ := mem_filter.mp hy
      by_cases yd : y ∈ D
      · exact mem_union_left _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨mem_inter.mpr ⟨yd,yt⟩,free y edge⟩,edge⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr yd,edge⟩)
    have := (card_le_card inc).trans (card_union_le _ _)
    omega
lemma splitOuter16 (G : SimpleGraph (Fin n)) (sub : A ⊆ D) :
    boundary G A = cross G A (D \ A) + cross G A Dᶜ := by
  have e : Aᶜ = D \ A ∪ Dᶜ := by ext x; simp; specialize @sub x; tauto
  rw [outsideEdges,e,splitCross G A (disjoint_compl_right.mono_left sdiff_subset)]
lemma adjustCut16 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (off : Disjoint A J) (sub : A ∪ J ⊆ D) (near : J.card ≤ cross G J A)
    (out : J.card ≤ cross G J Dᶜ)
    (strict : cross G (A ∪ J) Dᶜ < cross G (A ∪ J) (D \ (A ∪ J))) :
    cross G A Dᶜ + J.card < cross G A (D \ A) := by
  have joined := joinCut16 reg off
  rw [swapCross G A J] at joined
  have ext : cross G (A ∪ J) Dᶜ = cross G A Dᶜ + cross G J Dᶜ := by
    rw [swapCross,splitCross G _ off,swapCross G _ A,swapCross G _ J]
  have := boundary_eq reg J
  have := splitOuter16 G sub
  have := splitOuter16 G (subset_union_left.trans sub)
  omega
theorem Seed.activeBound8 (s : Seed col U) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (eq : rank16 col (sat G U) = 8)
    (b : Shore G col (sat G U) S T i 8 d) :
    let D := sat G U
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    cross G A Dᶜ + 3*(8-d) < 16 + r := by
  intro D R L r A
  let F := farLinks G col i S T
  let p := cross G R (D ∩ T)
  obtain ⟨J,off,jt,near,out,cnt⟩ : ∃ J, Disjoint A J ∧ J ⊆ D ∩ T ∧
      J.card ≤ cross G J A ∧ J.card ≤ cross G J Dᶜ ∧
      3*(8-d) + F + p ≤ 2*8 + J.card + 2*r := activeWitness16 reg b
  obtain ⟨at',cut⟩ : A ⊆ D ∩ T ∧ inward G D A + r ≤ cross G R L + F :=
    trim18 reg (L:=L) (K:=doubleRoot G R L) rfl rfl rfl b.contains
  have rq : R ⊆ roots G col i S := inter_subset_left
  have le : cross G R L = p := rootsCross rq (middleEq rfl)
  unfold inward at cut
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at cut
  have sub : A ∪ J ⊆ D := (union_subset at' jt).trans inter_subset_left
  by_cases pos : 0 < (A ∪ J).card
  · have keep : 165 ≤ (D \ (A ∪ J)).card := by
      have := card_sdiff_add_card_eq_card sub
      have := card_le_card (union_subset at' jt)
      have := s.size reg no
      have := card_le_card (show U ⊆ D from subSat)
      have : 2*(D ∩ T).card ≤ D.card := b.half
      omega
    have := adjustCut16 reg off sub near out (s.remain8 reg no eq sub pos keep)
    omega
  have := card_le_card (show A ⊆ A ∪ J from subset_union_left)
  have := card_le_card (show J ⊆ A ∪ J from subset_union_right)
  have az : A = ∅ := card_eq_zero.mp (by omega)
  have zero : cross G A Dᶜ = 0 := by simp [az,cross]
  have : 2*r ≤ p := le ▸ (kept reg (sdiff_subset.trans inter_subset_right)
    (R:=R) (L:=L) rfl rq b.off).1
  omega
end Alpine
end

-- Bounds8
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
private lemma stop8_Bounds8 {n b u : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 188) (cost : boundary G B ≤ b)
    (seq : List ℕ) (cert : jumps 7 b (188+b) 188 (u+1) seq = true) :
    B.card ≤ u := by
  by_contra! h
  apply sm.not_gt
  apply jumps.sound cert h cost (by omega)
  intro x y den small cap
  apply moore col reg (by omega) den (by rw [mul_comm _ x];exact Nat.mul_le_mul small cap) (no B)
def cover8 (m b : ℕ) : Prop :=
  (b ≤ 20 → m ≤ 21) ∧
  (b ≤ 23 → m ≤ 26) ∧
  (b ≤ 25 → m ≤ 29) ∧
  (b ≤ 27 → m ≤ 33) ∧
  (b ≤ 28 → m ≤ 34) ∧
  (b ≤ 29 → m ≤ 36) ∧
  (b ≤ 30 → m ≤ 38) ∧
  (b ≤ 31 → m ≤ 40) ∧
  (b ≤ 32 → m ≤ 42) ∧
  (b ≤ 33 → m ≤ 44) ∧
  (b ≤ 34 → m ≤ 46) ∧
  (b ≤ 35 → m ≤ 48) ∧
  (b ≤ 36 → m ≤ 51) ∧
  (b ≤ 37 → m ≤ 53) ∧
  (b ≤ 38 → m ≤ 56) ∧
  (b ≤ 39 → m ≤ 58) ∧
  (b ≤ 40 → m ≤ 60) ∧
  (b ≤ 41 → m ≤ 63)
set_option maxHeartbeats 1000000 in
theorem bound8 {n b : ℕ} {G : SimpleGraph (Fin n)} {B : Finset (Fin n)}
    (col : G.Coloring (Fin 2)) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (no : long G 7) (sm : B.card ≤ 188) (cost : boundary G B ≤ b) :
    cover8 B.card b := by
  refine ⟨fun h => stop8_Bounds8 col reg no sm (cost.trans h) [24, 32, 69, 224] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [30, 41, 88, 243] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [32, 38, 61, 149, 328] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [36, 43, 69, 158, 325] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [36, 39, 49, 84, 194] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [38, 41, 51, 85, 189] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [40, 43, 53, 86, 184, 334] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [42, 45, 54, 84, 170, 311] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [44, 47, 56, 84, 163, 295] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [46, 49, 57, 82, 152, 276] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [48, 51, 59, 83, 149, 267] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [50, 52, 58, 75, 123, 227] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [54, 59, 73, 112, 202] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [55, 58, 66, 88, 143, 245] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [59, 65, 80, 120, 205] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [60, 63, 71, 91, 139, 230] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [62, 64, 69, 82, 114, 182, 274] (by decide),
          fun h => stop8_Bounds8 col reg no sm (cost.trans h) [65, 68, 75, 92, 132, 210] (by decide)⟩
end Alpine

-- Counts8
namespace Alpine
def narrow8 (p F r : ℕ) :=
  p = F+1 ∧ 6 ≤ p ∧ p ≤ 14 ∧ p ≤ 8+r ∧ r+6 ≤ p ∧
  (9 ≤ p → r+7 ≤ p) ∧ (13 ≤ p → p = r+7)
set_option maxHeartbeats 1500000 in
private theorem slopes8_Counts8 {m b : ℕ} (a : cover8 m b) (hi : b ≤ 41) :
    (b ≤ 20 ∧ m ≤ 21) ∨ (21 ≤ b ∧ m ≤ 26 ∧ b ≤ 23) ∨
    (24 ≤ b ∧ b ≤ 25 ∧ m ≤ 29) ∨ (26 ≤ b ∧ b ≤ 27 ∧ m ≤ 33) ∨
    (28 ≤ b ∧ b ≤ 35 ∧ m+22 ≤ 2*b) ∨ (36 ≤ b ∧ 2*m+78 ≤ 5*b) := by
  unfold cover8 at a
  by_cases h : b ≤ 20
  · exact .inl ⟨h,a.1 h⟩
  interval_cases b <;> norm_num at a ⊢ <;> omega
set_option maxHeartbeats 1500000 in
theorem counts8 {p F r e m b : ℕ} (a : cover8 m b) (first : F+1 ≤ p)
    (roots : p ≤ r+8) (far : F ≤ 13) (cut : b ≤ 16+F+e-r)
    (strict : e+r < p+F) (active : e ≤ 12+r)
    (growth : 13*p+32 ≤ 2*m+3*F+2*e+2*r) :
    narrow8 p F r ∧ 38 ≤ m ∧ m ≤ 63 := by
  have sides := slopes8_Counts8 a (by omega)
  have edge : b ≤ 40 → m ≤ 60 := by unfold cover8 at a; exact a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  clear a
  unfold narrow8
  rcases sides with h|h|h|h|h|h <;> omega
end Alpine

-- Close8
namespace Alpine
private theorem short8_Close8 {p F r e x u d : ℕ} (param : narrow8 p F r)
    (env : cover8 (u+4*p+16-r-x) (16+F+e-r))
    (cost : e+r < p+F) (active : e ≤ 12+r) (one : x ≤ p)
    (de : d+F+e+x = 4*p) : u ≤ 15 ∧ (d = 3 → u ≤ 9) := by
  obtain ⟨eq,lo,hi,_,roots,_⟩ := param
  have low : u+3*p+16 ≤ (u+4*p+16-r-x)+r := by clear * - one roots;omega
  have high : 16+F+e-r ≤ 3*p+13 := by clear * - cost eq;omega
  have limit : 16+F+e-r ≤ p+27 := by clear * - active eq;omega
  have deficit : d = 3 → r = 0 ∧ p ≤ 7 := by clear * - one de cost active eq;omega
  generalize u+4*p+16-r-x = M at env low
  generalize 16+F+e-r = B at env high limit
  clear * - roots hi lo low high limit deficit env
  unfold cover8 at env
  obtain ⟨_,_,_,_,_,_,_,b31,_,_,b34,_,b36,_,b38,b39,_,b41⟩ := env
  by_cases a : p ≤ 6
  · have s := b31 (by clear * - a limit high; omega)
    clear * - s lo roots low
    omega
  by_cases b : p ≤ 7
  · have s := b34 (by clear * - b limit; omega)
    clear * - s a roots low deficit
    omega
  have notThree : d ≠ 3 := fun e => b (deficit e).2
  refine ⟨?_,fun e => (notThree e).elim⟩
  by_cases c : p ≤ 9
  · have s := b36 (by clear * - c limit; omega)
    clear * - s b roots low
    omega
  by_cases h : p ≤ 11
  · have s := b38 (by clear * - h limit;omega)
    clear * - s c roots low
    omega
  by_cases g : p ≤ 12
  · have s := b39 (by clear * - g limit; omega)
    clear * - s h roots low
    omega
  have s := b41 (by clear * - hi limit;omega)
  clear * - s g roots low
  omega
theorem close8 {p F r e x m j z a w u d : ℕ} (param : narrow8 p F r)
    (env : cover8 (u+4*p+16-r-x) (16+F+e-r))
    (cost : e+r < p+F) (active : e ≤ 12+r) (one : x ≤ p)
    (lower : 2*p ≤ m+F) (few : 2*j+r ≤ p) (odd : z+x ≤ e)
    (de : d+F+e+x = 4*p) (ja : a ≤ j) (overlap : z+2*j ≤ m+a)
    (four : 2*m ≤ 2*w+2*j+z+a) (extra : 4*m+z+2*d+4*w ≤ 4*u+4*j+3*a)
    (forest : u+a < 16+j+z → u+a ≤ j+z ∨ u+2*a+d+2 ≤ 2*m) : False := by
  obtain ⟨sm,small⟩ := short8_Close8 param env cost active one de
  clear env
  obtain ⟨eq,lo,_,roots,_⟩ := param
  have large : 2*j < m := by clear * - lower few eq;omega
  rcases forest (by clear * - sm ja;omega) with low|high
  · have dj : j ≤ d := by
      clear * - few roots one de cost eq active
      omega
    clear * - low extra overlap large ja dj
    omega
  have tight : 6*d+3*a+8 ≤ 8*j+z := by clear * - high extra four;omega
  clear * - tight few de active eq odd one cost roots small lo overlap extra four
  have lim : j ≤ 3 := by
    clear * - tight few roots active one de eq odd
    by_contra! h
    have low : 5 ≤ d := by omega
    have up : z+1 ≤ d := by omega
    omega
  have up : z ≤ d+2 := by clear * - cost active odd eq de;omega
  have eqd : d = 3 := by clear * - tight lim up cost eq de one;omega
  have s := small eqd
  clear * - s tight lim eqd overlap extra four
  have hits : 3*a+2 ≤ z := by omega
  omega
end Alpine

-- Focus8
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n d : ℕ} [NeZero n] {G : SimpleGraph (Fin n)} {U S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 850000 in
theorem exclude8 (reg : ∀ v, (G.neighborSet v).ncard = 3) (no : long G 7)
    (w : remaining16 col U S T i 8 d) : False := by
  obtain ⟨s,eq,anc,⟨f,img,adj,_⟩,_,shore,data,_,_,_⟩ := w
  let D := sat G U
  let R := localRoots G col i D S
  let L := middle G col i D S T
  let F := farLinks G col i S T
  let p := cross G R (D ∩ T)
  let r := (doubleRoot G R L).card
  let A := core18 G col i D S T
  let e := cross G A Dᶜ
  change Data G D A 8 d F p r (p+F-r) at data
  have cap := data.cut.trans data.small
  unfold inward at cap
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at cap
  have small : A.card < 165 := (s.firstTwo reg eq (by decide) (by decide)
    data.subset data.half cap).1 rfl
  have strict : e+r < p+F := by
    have le := data.cut
    unfold inward at le
    rw [de] at le
    have lt : e < cross G A (D \ A) := s.delete8 reg no eq data.subset data.pos (by omega)
    omega
  have sur := shore.surplus
  have active : e ≤ 12+r := by
    have lim : e + 3*(8-d) < 16+r := s.activeBound8 reg no eq shore
    omega
  have rt : R ⊆ D ∩ T := fun _ h => mem_inter.mpr
    ⟨(mem_inter.mp h).2,shore.contains (mem_inter.mp h).1⟩
  have tree : ShortTree G col S R (D ∩ T) i 8 f :=
    ⟨reg,no,anc,img,fun a => adj a (a+1) (Grove.next (by decide) a),
     shore.off.mono_left inter_subset_right,rt,inter_subset_left,le_rfl,by decide⟩
  have lr : L = (D ∩ T) \ R := middleEq rfl
  have sub : L ⊆ T \ roots G col i S := sdiff_subset_sdiff inter_subset_right Subset.rfl
  have growth : 11*p ≤ 2*L.card + 3*F + 2*e := (grow8 s eq rfl shore tree lr sub).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (crossSub G (show L ⊆ A from subset_union_left)
      Subset.rfl)) _)
  have size : A.card = L.card+r := by
    apply card_union_of_disjoint
    change Disjoint L (doubleRoot G R L)
    rw [lr]
    exact Disjoint.mono Subset.rfl (filter_subset _ _) disjoint_sdiff_self_left
  obtain ⟨_,_,B,_,_,bb,bc⟩ := addCycle16 reg anc shore
  change B.card + 2*r = A.card + 2*8 + p at bb
  change boundary G B + p ≤ boundary G A + 2*8 at bc
  have root := data.roots
  have first := data.low
  have far := data.far
  have count := data.cap
  have tot : boundary G A = inward G D A + e := exitEq G data.subset
  have := data.cut
  have cost : boundary G B ≤ 16+F+e-r := by omega
  have bound := bound8 col reg no (show B.card ≤ 188 by omega) cost
  obtain ⟨params,sm,hi⟩ := counts8 (p:=p) (r:=r) (e:=e) bound first (by omega) (by omega)
    le_rfl strict active (by omega)
  obtain ⟨x,m,j,z,a,w,u,g,h⟩ := s.layout8 reg no eq shore tree first strict
    (show boundary G A ≤ p+F-r+e by omega)
  change Layout8 p F r e L.card x m j z a w u g at h
  have t := h.size
  have n : B.card = u + 4*p + 16 - r - x := by omega
  rw [n] at bound
  exact close8 params bound strict active h.one h.lower h.few h.odd h.de h.ja h.overlap
    h.four h.extra h.forest
end Alpine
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
variable (b : ShortTree G col S R T i k f) (nine : k = 9)
include b nine
end Alpine
end

-- TenGuard
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {n : ℕ}
def guarded (G : SimpleGraph (Fin n)) (U Y : Finset (Fin n)) (k : ℕ) (x y : Fin n) :=
  (ball G U k x y).filter (kept G Y)
end Alpine
end

-- MidWeight
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {V : Type} [Fintype V] (G : SimpleGraph V) (U Y : Finset V)
def ambientGain (i : ℕ) (x y : V) :=
  ∑ p ∈ routes G U i x y, wt G U p * score G Y p
def ambientRich := edges G U (fun x _ => branch G Y x)
def keptLevel (i : ℕ) (x y : V) := ((routes G U i x y).filter (kept G Y)).card
variable {G U Y} {x y : V} {i k : ℕ} {p : List V}
lemma guard_size (hy : y ∈ U) :
    ((Grove.ball G U k x y).filter (kept G Y)).card = ∑ i ∈ range (k+1), keptLevel G U Y i x y := by
  unfold Grove.ball keptLevel
  rw [filter_biUnion]
  apply card_biUnion
  intro i _ j _ ne
  exact disjoint_left.mpr fun p hp hq => ne (by
    have := (shape (mem_filter.mp hp).1 hy).1
    have := (shape (mem_filter.mp hq).1 hy).1
    omega)
lemma ambientNext (h : core G U) (hx : x ∈ U) (hy : y ∈ nbr G U x) :
    ambientGain G U Y (i+1) x y =
      2^(i+1) * branch G Y y +
        mult G U y * ∑ z ∈ (nbr G U y).erase x, ambientGain G U Y i y z := by
  rw [← unit h hx hy, ambientGain,mass,sum_routes,sum_routes,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [ambientGain,sum_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨_,rfl⟩ := starts hp
  rw [score,wt]
  ring
lemma ambientMean (h : core G U) (i : ℕ) :
    edges G U (ambientGain G U Y i) = 2^i * (i * ambientRich G U Y) := by
  induction i with
  | zero => simp [edges,ambientGain,routes,score]
  | succ i ih =>
    have step : edges G U (ambientGain G U Y (i+1)) =
        edges G U (fun x y => 2^(i+1) * branch G Y y +
          mult G U y * ∑ z ∈ (nbr G U y).erase x, ambientGain G U Y i y z) :=
      sum_congr rfl fun _ hx => sum_congr rfl fun _ hy => ambientNext h hx hy
    rw [step,add,scale,stationary h,ih,flip G U (fun _ y => branch G Y y)]
    unfold ambientRich
    ring
lemma ambientRoom (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : U ⊆ Y)
    (h : core G U) :
    ambientRich G U Y + 2 * marks G Y U = darts G U := by
  unfold ambientRich edges marks darts
  rw [card_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  have step : (nbr G U x).card ≤ (nbr G Y x).card :=
    card_le_card (filter_subset_filter _ sub)
  have := smallNbr reg Y x
  have := h x hx
  rw [sum_const,smul_eq_mul]
  unfold branch marked
  split_ifs <;> omega
lemma ambientRoute (sub : U ⊆ Y) (hp : p ∈ routes G U i x y) :
    p ∈ routes G Y i x y := by
  induction i generalizing x y p with
  | zero => exact hp
  | succ i ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    refine mem_biUnion.mpr ⟨z,?_,mem_image.mpr ⟨q,ih hq,rfl⟩⟩
    exact mem_erase.mpr ⟨(mem_erase.mp hz).1,filter_subset_filter _ sub (mem_erase.mp hz).2⟩
lemma ambientIncl (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : U ⊆ Y)
    (p : List V) : score G U p ≤ score G Y p := by
  induction p with
  | nil => exact le_rfl
  | cons x t ih =>
    cases t with
    | nil => exact le_rfl
    | cons y q =>
      rw [score,score]
      have : (nbr G U x).card ≤ (nbr G Y x).card :=
        card_le_card (filter_subset_filter _ sub)
      have := smallNbr reg Y x
      unfold branch
      split_ifs <;> omega
lemma ambientPath (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : U ⊆ Y)
    (hp : p ∈ routes G U i x y) {r : ℕ} (hr : r ≤ 2) :
    (2*r+4)*wt G U p + 2*(wt G U p * score G U p) + r*(wt G U p * score G Y p) ≤
      2^(r+2) * (if kept G Y p then 1 else 0) + (r+2)*(wt G U p*i) := by
  have b := score_bounds (ambientRoute sub hp)
  have e := cancel hp
  have a := ambientIncl reg sub p
  have reduce (h : (2*r+4) + 2*score G U p + r*score G Y p ≤ (r+2)*i) :
      (2*r+4)*wt G U p + 2*(wt G U p * score G U p) + r*(wt G U p * score G Y p) ≤
        (r+2)*(wt G U p*i) := by
    linarith only [Nat.mul_le_mul_right (wt G U p) h]
  by_cases k : kept G Y p
  · rw [if_pos k]
    by_cases large : score G U p + 4 ≤ i
    · exact (reduce (by interval_cases r <;> omega)).trans (Nat.le_add_left _ _)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show score G U p ≤ i by omega)
    rw [hj,pow_add,mul_comm (2^score G U p)] at e
    have w := Nat.eq_of_mul_eq_mul_right (show 0 < 2^score G U p by positivity) e
    rw [w]
    have : j ≤ 3 := by omega
    interval_cases r <;> interval_cases j <;> norm_num <;> omega
  · unfold kept at k
    exact (reduce (by interval_cases r <;> omega)).trans (Nat.le_add_left _ _)
end Alpine
end

-- MidLevel
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {V : Type} [Fintype V] {G : SimpleGraph V} {U Y : Finset V}
set_option maxHeartbeats 1400000 in
lemma ambientLevel (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : U ⊆ Y)
    (h : core G U) (i : ℕ) {r : ℕ} (hr : r ≤ 2) :
    2^i * ((r+2)*darts G U) ≤
      2^(r+1)*edges G U (keptLevel G U Y i) +
      2^i * (i*(2*boundary G U+r*marks G Y U)) := by
  have a : edges G U (fun x y => (2*r+4)*2^i + 2*gain G U i x y + r*ambientGain G U Y i x y) ≤
      edges G U (fun x y => 2^(r+2)*keptLevel G U Y i x y + (r+2)*(2^i*i)) := by
    refine Grove.mono G U fun x hx y hy => ?_
    have b := sum_le_sum (s:=routes G U i x y) fun _ hp => ambientPath reg sub hp hr
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
      ← mul_sum,← mul_sum,← mul_sum,← sum_mul,← card_filter] at b
    change (2*r+4)*mass G U i x y + 2*gain G U i x y + r*ambientGain G U Y i x y ≤
      2^(r+2)*keptLevel G U Y i x y + (r+2)*(mass G U i x y*i) at b
    rwa [unit h hx hy] at b
  rw [add,add,constant,scale,scale,mean h,ambientMean h,add,scale,constant] at a
  have miss : rich G U + 2*boundary G U = darts G U := by
    have := rich_eq h
    have := boundary_eq reg U
    omega
  rw [pow_succ (n:=r+1)] at a
  linarith only [a,congrArg (fun x => 2^i*i*2*x) miss,
    congrArg (fun x => 2^i*i*r*x) (ambientRoom reg sub h)]
def midTerm (D Q g i r : ℕ) :=
  if 2*Q+r*g ≤ D then 2^i * 2^(2-r) * ((r+2)*D-i*(2*Q+r*g)) else 0
def midLine (D Q g i : ℕ) :=
  max (midTerm D Q g i 0) (max (midTerm D Q g i 1) (midTerm D Q g i 2))
def MidWin (t C e g : ℕ) : Prop :=
  let N := t-e
  let Q := C+e
  let D := 3*N-Q
  Q < N ∧ 4*(N+g)*D < ∑ i ∈ range 10, midLine D Q g i
set_option maxHeartbeats 1400000 in
lemma scaleTerm {E D F B K i r : ℕ} (hr : r ≤ 2)
    (frac : F*D ≤ B*E)
    (count : 2^i*((r+2)*E) ≤ 2^(r+1)*K + 2^i*(i*F)) :
    2^i*2^(2-r)*((r+2)*D-i*B)*E ≤ 8*K*D := by
  by_cases sm : (r+2)*D ≤ i*B
  · rw [Nat.sub_eq_zero_of_le sm]; simp
  have h : 2^(2-r)*2^(r+1) = 8 := by interval_cases r <;> decide
  have eq := Nat.sub_add_cancel (le_of_not_ge sm)
  linarith only [Nat.mul_le_mul_right (2^i*2^(2-r)*i) frac,
    Nat.mul_le_mul_left (D*2^(2-r)) count,
    congrArg (fun x => x*2^i*2^(2-r)*E) eq,
    congrArg (fun x => x*K*D) h]
set_option maxHeartbeats 1400000 in
lemma countMid (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : U ⊆ Y)
    (h : core G U) {D Q g : ℕ}
    (frac : ∀ r ≤ 2, 2*Q+r*g ≤ D →
      (2*boundary G U+r*marks G Y U)*D ≤ (2*Q+r*g)*darts G U)
    (i : ℕ) :
    midLine D Q g i * darts G U ≤ 8 * edges G U (keptLevel G U Y i) * D := by
  have le (r : ℕ) (hr : r ≤ 2) :
      midTerm D Q g i r * darts G U ≤ 8 * edges G U (keptLevel G U Y i) * D := by
    unfold midTerm
    split
    · exact scaleTerm hr (frac r hr ‹_›) (ambientLevel reg sub h i hr)
    simp
  unfold midLine
  have a := le 0 (by decide)
  have b := le 1 (by decide)
  have c := le 2 (by decide)
  rcases max_choice (midTerm D Q g i 0) (max (midTerm D Q g i 1) (midTerm D Q g i 2)) with l|l
  · rwa [l]
  rw [l]
  rcases max_choice (midTerm D Q g i 1) (midTerm D Q g i 2) with t|t <;> rwa [t]
set_option maxHeartbeats 1400000 in
lemma capMid (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : U ⊆ Y)
    (h : core G U) {D Q g cap : ℕ}
    (frac : ∀ r ≤ 2, 2*Q+r*g ≤ D →
      (2*boundary G U+r*marks G Y U)*D ≤ (2*Q+r*g)*darts G U)
    (slots : ∀ x ∈ U, ∀ y ∈ nbr G U x,
      ((Grove.ball G U 9 x y).filter (kept G Y)).card +
      ((Grove.ball G U 9 y x).filter (kept G Y)).card ≤ cap) :
    (∑ i ∈ range 10, midLine D Q g i) * darts G U ≤ 4*cap*D*darts G U := by
  let F (x y : V) := ∑ i ∈ range 10, keptLevel G U Y i x y
  have top : edges G U (fun x y => F x y + F y x) ≤ edges G U (fun _ _ => cap) := by
    refine Grove.mono G U fun x hx y hy => ?_
    have a := slots x hx y hy
    rwa [guard_size (back hx hy).1,guard_size hx] at a
  rw [add,← flip G U F,constant] at top
  have E : edges G U F = ∑ i ∈ range 10, edges G U (keptLevel G U Y i) := by
    unfold F edges
    rw [sum_comm (s:=range 10)]
    exact sum_congr rfl fun _ _ => sum_comm
  have bot := sum_le_sum (s:=range 10) (fun i _ => countMid reg sub h frac i)
  rw [← sum_mul,← sum_mul,← mul_sum,← E] at bot
  linarith only [bot,Nat.mul_le_mul_right D top]
end Alpine
end

-- TenSafe
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
local instance (priority := high) {m : ℕ} : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
variable {n k j : ℕ} {G : SimpleGraph (Fin n)} {D U Y : Finset (Fin n)}
    {x y : Fin n} {p : List (Fin n)}
private lemma routeLift_TenSafe (sub : U ⊆ Y) (hp : p ∈ routes G U j x y) :
    p ∈ routes G Y j x y := by
  induction j generalizing x y p with
  | zero => exact hp
  | succ j ih =>
    obtain ⟨z,h,t⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp t
    obtain ⟨ne,g⟩ := mem_erase.mp h
    exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨ne,filter_subset_filter _ sub g⟩,
      mem_image.mpr ⟨q,ih hq,rfl⟩⟩
private lemma guardLift_TenSafe (sub : U ⊆ Y) (hp : p ∈ guarded G U Y k x y) :
    p ∈ fan G Y k x y := by
  obtain ⟨b,t⟩ := mem_filter.mp hp
  obtain ⟨j,l,a⟩ := extract b
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),routeLift_TenSafe sub a⟩,t⟩
private def localSlots_TenSafe (G : SimpleGraph (Fin n)) (U Y : Finset (Fin n)) :=
  U.biUnion fun a => (labels G Y a).image (Prod.mk a)
private lemma localCount_TenSafe (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    (localSlots_TenSafe G U Y).card ≤ U.card + marks G Y U := by
  refine card_biUnion_le.trans ?_
  unfold marks
  rw [card_filter]
  have one : (∑ _x ∈ U, (1:ℕ)) = U.card := by simp
  rw [← one,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  refine card_image_le.trans ?_
  unfold labels
  split
  · have := smallNbr reg Y x
    unfold marked at *
    omega
  simp_all
private lemma localAccept_TenSafe (sub : U ⊆ Y) (hx : x ∈ U) (hy : y ∈ nbr G U x)
    (hp : p ∈ guarded G U Y k x y) :
    ∃ t, accepts G Y p t ∧ t ∈ localSlots_TenSafe G U Y := by
  obtain ⟨t,a⟩ := tag_exists (sub hx) (filter_subset_filter _ sub hy) (guardLift_TenSafe sub hp)
  obtain ⟨j,_,r⟩ := extract (mem_filter.mp hp).1
  have inside := (shape r (mem_filter.mp hy).1).2
  have m : t.1 ∈ U := by
    obtain ⟨w,e⟩ := List.getLast?_eq_some_iff.mp a.2.1
    exact inside (by simp [e])
  obtain ⟨u,_,h⟩ := mem_biUnion.mp a.1
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  subst t
  exact ⟨_,a,mem_biUnion.mpr ⟨u,m,mem_image.mpr ⟨v,hv,rfl⟩⟩⟩
private theorem localCapacity_TenSafe (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : U ⊆ Y) (h : safe G Y k) (x : Fin n) (hx : x ∈ U)
    (y : Fin n) (hy : y ∈ nbr G U x) :
    (guarded G U Y k x y).card + (guarded G U Y k y x).card ≤ U.card + marks G Y U := by
  obtain ⟨ys,xy⟩ := back hx hy
  have adj := (mem_filter.mp hy).2
  have dis : Disjoint (guarded G U Y k x y) (guarded G U Y k y x) := by
    refine disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨_,_,a⟩ := extract (mem_filter.mp hp).1
    obtain ⟨_,_,b⟩ := extract (mem_filter.mp hq).1
    obtain ⟨_,rfl⟩ := starts a
    obtain ⟨_,e⟩ := starts b
    exact adj.ne (List.cons.inj e).1.symm
  rw [← card_union_of_disjoint dis]
  let V := guarded G U Y k x y ∪ guarded G U Y k y x
  have ex (p : List (Fin n)) (hp : p ∈ V) :
      ∃ t, accepts G Y p t ∧ t ∈ localSlots_TenSafe G U Y :=
    (mem_union.mp hp).elim (localAccept_TenSafe sub hx hy) (localAccept_TenSafe sub ys xy)
  let f (p : List (Fin n)) := if hp : p ∈ V then (ex p hp).choose else (x,y)
  have ok (p : List (Fin n)) (hp : p ∈ V) :
      accepts G Y p (f p) ∧ f p ∈ localSlots_TenSafe G U Y := by
    simp only [f,dif_pos hp]
    exact (ex p hp).choose_spec
  refine (card_le_card_of_injOn f (fun p hp => (ok p hp).2) ?_).trans (localCount_TenSafe reg)
  intro p hp q hq e
  have a := (ok p hp).1
  have b := (ok q hq).1
  rw [e] at a
  rcases mem_union.mp hp with g|g <;> rcases mem_union.mp hq with l|l
  · exact tag_unique h adj (sub ys) (sub ys) (.inl ⟨rfl,rfl⟩) (guardLift_TenSafe sub g) (guardLift_TenSafe sub l) a b
  · exact tag_unique h adj (sub ys) (sub hx) (.inr ⟨rfl,rfl⟩) (guardLift_TenSafe sub g) (guardLift_TenSafe sub l) a b
  · exact tag_unique h adj.symm (sub hx) (sub ys) (.inr ⟨rfl,rfl⟩) (guardLift_TenSafe sub g) (guardLift_TenSafe sub l) a b
  · exact tag_unique h adj.symm (sub hx) (sub hx) (.inl ⟨rfl,rfl⟩) (guardLift_TenSafe sub g) (guardLift_TenSafe sub l) a b
theorem guardedSlots (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (hi : 10 ≤ rank16 col D) (sub : U ⊆ inner G D) (_c : core G U)
    (x : Fin n) (hx : x ∈ U) (y : Fin n) (hy : y ∈ nbr G U x) :
    (guarded G U (inner G D) 9 x y).card + (guarded G U (inner G D) 9 y x).card ≤
      U.card + marks G (inner G D) U := by
  apply localCapacity_TenSafe reg sub _ x hx y hy
  intro B bs sz weak
  by_contra bad
  obtain ⟨m,le,ev,r⟩ := cycle col bad
  rcases weak with small|few
  · exact no B m (by omega) r
  have bound : m ≤ 2*9 := by obtain ⟨j,e⟩ := ev; omega
  have := rankMarked col no (D:=D) ⟨B,bs,few,m,bound,ev,r⟩
  omega
end Alpine
end

-- MidPrune
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove
variable {V : Type} [Fintype V] {G : SimpleGraph V} {S : Finset V}
lemma midTrim (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (den : boundary G S < S.card) :
    ∃ U ⊆ S, core G U ∧ 0 < darts G U ∧ boundary G U + S.card ≤ boundary G S + U.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have bc := boundary_eq reg S
    by_cases h : core G S
    · exact ⟨S,Subset.rfl,h,by omega,le_rfl⟩
    unfold core at h
    push Not at h
    obtain ⟨x,hx,a,b⟩ := h
    have := smallNbr reg S x
    have := card_erase_add_one hx
    have := erase_darts G hx
    have := boundary_eq reg (S.erase x)
    obtain ⟨U,sub,c,p,b⟩ := ih _ (erase_ssubset hx) (by omega)
    exact ⟨U,sub.trans (erase_subset _ _),c,p,by omega⟩
lemma midFrac {a b d Q r g u v D : ℕ} (ub : b+a ≤ Q)
    (db : D ≤ d+2*a) (cap : 2*Q+r*g ≤ D) (lt : u ≤ g) (eq : v = 2*b+r*u) :
    v*D ≤ (2*Q+r*g)*d := by
  have sm : v+2*a ≤ 2*Q+r*g := by have := Nat.mul_le_mul_left r lt; omega
  linarith only [Nat.mul_le_mul_right D sm,Nat.mul_le_mul_right (2*Q+r*g) db,
    Nat.mul_le_mul_right (2*a) cap]
theorem genuine9 {n : ℕ} {G : SimpleGraph (Fin n)} {D A : Finset (Fin n)} {e g C : ℕ}
    (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (low : 10 ≤ rank16 col D) (sub : A ⊆ D)
    (cut : boundary G A ≤ C) (out : (A \ depths G D 1).card = e)
    (genuine : ((A ∩ depths G D 1) \ depths G D 2).card ≤ g)
    (win : MidWin A.card C e g) : False := by
  let S := A ∩ depths G D 1
  let Q := C+e
  let m := A.card-e
  let B := 3*m-Q
  have sz : S.card = m := by
    have := card_sdiff_add_card_inter A (depths G D 1)
    unfold S m
    omega
  have c : boundary G S ≤ Q := by
    have := relativeStrip reg sub 1
    have := card_sdiff_add_card_inter A (depths G D 1)
    unfold S Q
    omega
  obtain ⟨den,win⟩ : Q < m ∧ 4*(m+g)*B < ∑ i ∈ range 10, midLine B Q g i := win
  obtain ⟨U,us,h,pos,decr⟩ := midTrim reg (show boundary G S < S.card by omega)
  have incl : U ⊆ inner G D := us.trans inter_subset_right
  have graph : marks G (inner G D) U ≤ g := by
    refine le_trans (card_le_card ?_) genuine
    intro x hx
    obtain ⟨u,ne⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨us u,fun a => ne (mem_filter.mp a).2⟩
  have less := card_le_card us
  have cap (r : ℕ) (_hr : r ≤ 2) (cond : 2*Q+r*g ≤ B) :
      (2*boundary G U+r*marks G (inner G D) U)*B ≤ (2*Q+r*g)*darts G U := by
    have := boundary_eq reg U
    exact midFrac (a:=m-U.card) (b:=boundary G U) (by omega) (by unfold B; omega)
      cond graph rfl
  have upper := capMid reg incl h cap (cap:=m+g) (fun x hx y hy =>
    (guardedSlots col reg no low incl h x hx y hy).trans (by omega))
  exact (not_lt_of_ge upper) (Nat.mul_lt_mul_of_pos_right win pos)
end Alpine
end

-- HighForest
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
  {x y : (Fin n)} {i j k : ℕ} {p q : List (Fin n)}
structure HighChoice (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D S : Finset (Fin n)) (k : ℕ) : Prop where
  rank : rank16 col D = k
  deep : S ⊆ depths G D (level k)
  no : long G 7
end Alpine.High
end

-- HighPath
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {V : Type} {k i j : ℕ} {G : SimpleGraph V}
    {D S T : Finset V} {f : Fin (2*k) ↪ V} {a b : Fin (2*k)}
    {y z : V} {p q : List V}
structure Segment (G : SimpleGraph V) (T : Finset V) (y z : V)
    (r : ℕ) (Q : ℕ → V) : Prop where
  start : Q 0 = y
  stop : Q r = z
  mem : ∀ t ≤ r, Q t ∈ T
  step : ∀ t < r, G.Adj (Q t) (Q (t+1))
  single : ∀ u v, u ≤ r → v ≤ r → Q u = Q v → u = v
lemma segment (left : y ∈ T) (right : z ∈ T)
    (route₁ : p ∈ routes G T i (f a) y) (route₂ : q ∈ routes G T j (f b) z)
    (eq : p.getLast? = q.getLast?) :
    ∃ r ≤ i+j, ∃ Q, Segment G T z y r Q := by
  let W := p.toFinset ∪ q.toFinset
  have sp := shape route₁ left
  have sq := shape route₂ right
  have sub : W ⊆ T := union_subset sp.2 sq.2
  obtain ⟨t,tend⟩ : ∃ t, p.getLast? = some t := by
    obtain ⟨w,rfl⟩ := starts route₁
    exact ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  have oth := eq.symm.trans tend
  have both : (p.toFinset ∩ q.toFinset).Nonempty := by
    obtain ⟨_,e₁⟩ := List.getLast?_eq_some_iff.mp tend
    obtain ⟨_,e₂⟩ := List.getLast?_eq_some_iff.mp oth
    exact ⟨t,mem_inter.mpr ⟨by rw [e₁];simp,by rw [e₂];simp⟩⟩
  have size : W.card ≤ i+j+1 := by
    have := card_union_add_card_inter p.toFinset q.toFinset
    have := card_pos.mpr both
    have := List.toFinset_card_le p
    have := List.toFinset_card_le q
    unfold W
    omega
  have l : (inside G W).Reachable y t :=
    routeReach route₁ tend (fun _ u _ v e => ⟨e,mem_union_left _ u,mem_union_left _ v⟩)
  have r : (inside G W).Reachable z t :=
    routeReach route₂ oth (fun _ u _ v e => ⟨e,mem_union_right _ u,mem_union_right _ v⟩)
  obtain ⟨P,hP⟩ := (r.trans l.symm).exists_walk_length_eq_dist
  have valid (u : ℕ) (hu : u ≤ P.length) : P.getVert u ∈ W := by
    rcases hu.eq_or_lt with rfl|e
    · rw [P.getVert_length]
      exact mem_union_left _ (by obtain ⟨_,rfl⟩ := starts route₁; simp)
    exact (P.adj_getVert_succ e).2.1
  have inj (u v : ℕ) (hu : u ≤ P.length) (hv : v ≤ P.length) :=
    (P.isPath_of_length_eq_dist hP).getVert_injOn hu hv
  let F : Fin (P.length+1) ↪ V :=
    ⟨fun u => P.getVert u.val,fun u v e => Fin.ext (inj u.val v.val (by omega) (by omega) e)⟩
  have card : P.length+1 ≤ W.card := by
    simpa using card_le_card_of_injOn (s:=univ) (t:=W) F
      (fun i _ => valid i.val (by omega)) F.injective.injOn
  exact ⟨P.length,by omega,P.getVert,P.getVert_zero,P.getVert_length,fun u v => sub (valid u v),
    fun _ e => (P.adj_getVert_succ e).1,inj⟩
end Alpine.High
end

-- HighSplice
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k i j m r : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {y z : Fin n} {p q : List (Fin n)} {Q : ℕ → Fin n}
lemma splice (h : Meeting G T f a b y z p q i j) (s : Segment G T z y r Q)
    (len : m = (b-a).val+r+2) :
    ∃ g : Fin m ↪ Fin n, (∀ i j, (i.val+1=j.val ∨ i.val+1=m ∧ j.val=0) → G.Adj (g i) (g j)) ∧
      ∀ t : Fin m, (∃ u, g t = f u) ∨ ∃ u ≤ r, t.val = (b-a).val+1+u ∧ g t = Q u := by
  let L := (b-a).val
  have length : m = L+r+2 := len
  have tiny : L < 2*k := (b-a).isLt
  let g (t : Fin m) :=
    if e : t.val ≤ L then f (a + ⟨t.val,by omega⟩) else Q (t.val-L-1)
  have arc (t : Fin m) (e : t.val ≤ L) : g t = f (a+⟨t.val,by omega⟩) := dif_pos e
  have ext (t : Fin m) (e : L < t.val) : g t = Q (t.val-L-1) := dif_neg (by omega)
  have inject : Function.Injective g := by
    intro u v e
    by_cases U : u.val ≤ L
    · rw [arc _ U] at e
      by_cases V : v.val ≤ L
      · rw [arc _ V] at e
        have Z := congrArg Fin.val (add_left_cancel (f.injective e))
        exact Fin.ext Z
      rw [ext _ (by omega)] at e
      exact False.elim (h.dis _ (e.symm ▸ s.mem _ (by omega)))
    rw [ext _ (by omega)] at e
    by_cases V : v.val ≤ L
    · rw [arc _ V] at e
      exact False.elim (h.dis _ (e ▸ s.mem _ (by omega)))
    rw [ext _ (by omega)] at e
    have := s.single _ _ (by omega) (by omega) e
    exact Fin.ext (by omega)
  refine ⟨⟨g,inject⟩,?_,?_⟩
  · intro u v E
    change G.Adj (g u) (g v)
    rcases E with E|⟨J,I⟩
    · by_cases V : v.val ≤ L
      · rw [arc _ (by omega),arc _ V]
        rw [show (⟨v.val,by omega⟩ : Fin (2*k)) = ⟨u.val,by omega⟩ + 1 by
          apply Fin.ext; rw [Fin.val_add_one_of_lt' (by simp; omega)]; exact E.symm,← add_assoc]
        exact h.cyc _
      rw [ext v (by omega)]
      by_cases U : u.val ≤ L
      · rw [arc _ U,show (⟨u.val,by omega⟩ : Fin (2*k)) = b-a by
          apply Fin.ext;change u.val = L;omega,add_sub_cancel,show v.val-L-1=0 by omega,s.start]
        exact h.second
      rw [ext _ (by omega),show v.val-L-1=u.val-L-1+1 by omega]
      exact s.step _ (by omega)
    rw [ext _ (by omega),arc _ (by omega),show u.val-L-1=r by omega,s.stop,
      show (⟨v.val,by omega⟩ : Fin (2*k)) = 0 from Fin.ext I,add_zero]
    exact h.first.symm
  intro t
  by_cases e : t.val ≤ L
  · exact .inl ⟨_,arc t e⟩
  exact .inr ⟨t.val-L-1,by omega,by omega,ext t (by omega)⟩
end Alpine.High
end

-- HighCenter
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k i j m r : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {y z : Fin n} {p q : List (Fin n)} {Q : ℕ → Fin n}
lemma Segment.depth (s : Segment G T z y r Q) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {d t e : ℕ} (start : z ∈ depths G D d) (stop : y ∈ depths G D d)
    (ht : t ≤ r) (cap : e + min t (r-t) ≤ d) : Q t ∈ depths G D e := by
  have front (u w : ℕ) (hu : u ≤ r) (hw : w + u ≤ d) : Q u ∈ depths G D w := by
    induction u generalizing w with
    | zero => rw [s.start];exact depth_mono reg D (by omega : w ≤ d) start
    | succ u ih => exact depthStep reg (ih _ (by omega) (by omega)) (s.step u hu)
  have back (u w : ℕ) (hu : u ≤ r) (hw : w + u ≤ d) : Q (r-u) ∈ depths G D w := by
    induction u generalizing w with
    | zero => rw [Nat.sub_zero,s.stop];exact depth_mono reg D (by omega : w ≤ d) stop
    | succ u ih =>
      apply depthStep reg _ (s.step (r-u.succ) (by omega)).symm
      rw [show r-u.succ+1=r-u by omega]
      exact ih _ (by omega) (by omega)
  by_cases sm : t ≤ r-t
  · exact front t e ht (by omega)
  simpa [Nat.sub_sub_self ht] using back (r-t) e (by omega) (by omega)
theorem centeredGap (h : Meeting G T f a b y z p q i j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) {col : G.Coloring (Fin 2)}
    (sel : HighChoice G col D S k) (mem : ∀ r, f r ∈ S)
    (basic cap : ℕ) (low : cap < k) (hi : cap ≤ 15)
    (dep : i+j+2*basic+2 ≤ 2*level k)
    (fit : ∀ l, 8 ≤ l → l ≤ cap → ∀ w, bandDepth l w false ≤ min (level k) (basic+w)) :
    2*cap ≤ (b-a).val+i+j := by
  by_contra! hsmall
  obtain ⟨r,rr,Q,s⟩ := segment h.left h.right h.route₁ h.route₂ h.eq
  let L := (b-a).val
  have pos : 0 < L := by
    by_contra! n
    exact h.diff (sub_eq_zero.mp (show b-a=0 from Fin.ext (Nat.eq_zero_of_le_zero n))).symm
  have ring : ringIn G univ ((b-a).val+r+2) := by
    obtain ⟨g,cyc,_⟩ := splice h s rfl
    exact ⟨by omega,g,fun _ => mem_univ _,cyc⟩
  obtain ⟨l,e⟩ := evenRing col ring
  have lower : 8 ≤ l := by
    by_contra! small
    exact sel.no _ _ (by omega) ring
  have upper : l ≤ cap := by omega
  obtain ⟨g,cyc,part⟩ := splice h s (by omega : 2*l = (b-a).val+r+2)
  have impossible : ¬ candidate G col D l := by
    intro c
    have := rankMin c
    rw [sel.rank] at this
    omega
  apply impossible
  refine ⟨lower,g,cyc,.inr ⟨by omega,⟨L+1+r/2,by omega⟩,false,?_⟩⟩
  intro t
  let j' := (t.val-(L+1+r/2))+(L+1+r/2-t.val)
  let w := min j' (2*l-j')
  change g t ∈ depths G D (bandDepth l w false)
  have bd := fit l lower upper w
  rcases part t with ⟨u,uEq⟩|⟨u,ur,index,uEq⟩
  · rw [uEq]
    exact depth_mono reg D (le_trans bd (min_le_left _ _)) (sel.deep (mem u))
  rw [uEq]
  have sub : level k-1+1 ≤ level k := by omega
  have Y := depthStep reg (depth_mono reg D sub (sel.deep (mem a))) h.first
  have Z := depthStep reg (depth_mono reg D sub (sel.deep (mem b))) h.second
  apply s.depth reg Z Y ur
  have d : w ≤ j' := min_le_left _ _
  have small : j' + min u (r-u) ≤ (r+1)/2 := by
    unfold j' L
    omega
  omega
end Alpine.High
end

-- MidDepth
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy High
variable {n k i j m r : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {y z : Fin n} {p q : List (Fin n)} {Q : ℕ → Fin n}
    {col : G.Coloring (Fin 2)}
private def road_MidDepth (a b : Fin (2*k)) : ℕ :=
  let u := (a.val-b.val)+(b.val-a.val)
  min u (2*k-u)
set_option maxHeartbeats 850000 in
omit [NeZero (2*k)] in
private lemma roadTriangle_MidDepth (a b c : Fin (2*k)) : road_MidDepth a b ≤ road_MidDepth a c + road_MidDepth b c := by
  unfold road_MidDepth
  dsimp only
  rcases le_total a.val b.val with x|x <;>
    rcases le_total a.val c.val with y|y <;>
    rcases le_total b.val c.val with z|z <;> omega
set_option maxHeartbeats 850000 in
private lemma roadGirth_MidDepth (h : Meeting G T f a b y z p q i j)
    (col : G.Coloring (Fin 2)) (no : long G 7) : 14 ≤ road_MidDepth a b + i + j := by
  have x := h.girth col no
  have y := h.swap.girth col no
  have u := gaps a b h.diff
  unfold road_MidDepth
  dsimp only
  rcases le_total a b with l|l
  · rw [Fin.sub_val_of_le l] at x u
    change a.val ≤ b.val at l
    omega
  rw [Fin.sub_val_of_le l] at y u
  change b.val ≤ a.val at l
  omega
set_option maxHeartbeats 850000 in
private lemma longDepth_MidDepth (s : Segment G T z y r Q) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    {d d' t e : ℕ} (start : z ∈ depths G D d) (stop : y ∈ depths G D d')
    (ht : t ≤ r) (cap : 2*e+r ≤ d+d'+1) : Q t ∈ depths G D e := by
  have front (u w : ℕ) (hu : u ≤ r) (hw : w + u ≤ d) : Q u ∈ depths G D w := by
    induction u generalizing w with
    | zero => rw [s.start];exact depth_mono reg D (by omega : w ≤ d) start
    | succ u ih => exact depthStep reg (ih _ (by omega) (by omega)) (s.step u hu)
  have back (u w : ℕ) (hu : u ≤ r) (hw : w + u ≤ d') : Q (r-u) ∈ depths G D w := by
    induction u generalizing w with
    | zero => rw [Nat.sub_zero,s.stop];exact depth_mono reg D (by omega : w ≤ d') stop
    | succ u ih =>
      apply depthStep reg _ (s.step (r-u.succ) (by omega)).symm
      rw [show r-u.succ+1=r-u by omega]
      exact ih _ (by omega) (by omega)
  by_cases sm : e+t ≤ d
  · exact front t e ht sm
  simpa [Nat.sub_sub_self ht] using back (r-t) e (by omega) (by omega)
set_option maxHeartbeats 850000 in
omit [NeZero (2*k)] in
lemma midLevel (lo : 12 ≤ k) (hi : k ≤ 15) : level k = if k ≤ 13 then 4 else 5 := by
  interval_cases k <;> decide
set_option maxHeartbeats 850000 in
omit [NeZero (2*k)] in
private lemma midBand_MidDepth (lo : 12 ≤ k) (hi : k ≤ 15) (j : ℕ) (b : Bool) :
    bandDepth k j b = min (level k-1+j) (level k+4) := by
  rw [midLevel lo hi]
  unfold bandDepth
  split_ifs <;> omega
set_option maxHeartbeats 850000 in
omit [NeZero (2*k)] in
lemma midAll (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 12 ≤ k) (hi : k ≤ 15)
    (img : S = univ.image f) (kind : plain G col D S k ∨ centered G D k f) :
    S ⊆ depths G D (level k-1) ∧ (S \ depths G D (level k)).card ≤ 1 := by
  rcases kind with (x|x|x)|⟨_,u,v,t⟩
  · exact ⟨x.trans (depth_mono reg _ (by omega)),by simp [sdiff_eq_empty_iff_subset.mpr x]⟩
  · have := x.1; omega
  · have := x.2.1; omega
  have d (z) : f z ∈ depths G D (min (level k-1+road_MidDepth z u) (level k+4)) := by
    rw [← midBand_MidDepth lo hi _ v]
    exact t z
  constructor
  · intro x hx
    rw [img] at hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact depth_mono reg _ (by omega) (d z)
  refine le_trans (b:=({f u} : Finset _).card) (card_le_card ?_) (by simp)
  intro x hx
  obtain ⟨m,off⟩ := mem_sdiff.mp hx
  rw [img] at m
  obtain ⟨z,_,rfl⟩ := mem_image.mp m
  by_cases h : 0 < road_MidDepth z u
  · exact (off (depth_mono reg _ (by omega) (d z))).elim
  unfold road_MidDepth at h
  dsimp only at h
  exact mem_singleton.mpr (congrArg f (show z = u from Fin.ext (by omega)))
set_option maxHeartbeats 850000 in
lemma midGap (h : Meeting G T f a b y z p q i j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7)
    (rank : rank16 col D = k) (lo : 12 ≤ k) (hi : k ≤ 15)
    (img : S = univ.image f) (kind : plain G col D S k ∨ centered G D k f)
    (basic cap : ℕ) (par : basic = 0 ∧ cap = 9 ∨ basic = 1 ∧ cap = 11)
    (capd : basic + 4 ≤ level k)
    (dep : i+j+2*basic+2 ≤ 2*level k) :
    2*cap ≤ (b-a).val+i+j := by
  have lk := midLevel lo hi
  have rng : 4 ≤ level k ∧ level k ≤ 5 := by split at lk <;> omega
  clear lk
  rcases kind with (x|x|x)|⟨_,u,v,t⟩
  · refine centeredGap h reg (col:=col) ⟨rank,x,no⟩
      (fun r => img ▸ mem_image_of_mem f (mem_univ _)) basic cap (by omega) (by omega) dep ?_
    intro l low high w
    apply le_min <;> simp only [bandDepth, Bool.false_eq_true, if_false] <;> split_ifs <;> omega
  · have := x.1; omega
  · have := x.2.1; omega
  by_contra! hsmall
  let d (a) := min (level k-1+road_MidDepth a u) (level k+4)
  have ds (z) : f z ∈ depths G D (d z) := by
    unfold d
    rw [← midBand_MidDepth lo hi _ v]
    exact t z
  have bound : level cap = basic+2 := by
    rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨r,rr,Q,s⟩ := segment h.left h.right h.route₁ h.route₂ h.eq
  obtain ⟨g,cyc,part⟩ := splice h s rfl
  have pos : 0 < (b-a).val := by
    by_contra! n
    exact h.diff (sub_eq_zero.mp (show b-a=0 from Fin.ext (Nat.eq_zero_of_le_zero n))).symm
  have ring : ringIn G (depths G D (level cap)) ((b-a).val+r+2) := by
    refine ⟨by omega,g,?_,cyc⟩
    intro w
    rcases part w with ⟨j,e⟩|⟨j,hj,_,e⟩
    · rw [e]
      have m : level k-1 ≤ d j := by unfold d;omega
      exact depth_mono reg _ (by omega) (ds j)
    rw [e]
    have low (z) : d z-1+1 ≤ d z := by unfold d;omega
    have Y := depthStep reg (depth_mono reg D (low a) (ds a)) h.first
    have Z := depthStep reg (depth_mono reg D (low b) (ds b)) h.second
    apply longDepth_MidDepth s reg Z Y hj
    have := roadGirth_MidDepth h col no
    have := roadTriangle_MidDepth a b u
    have sum : 2*level k+3 ≤ d a + d b := by unfold d; omega
    omega
  have le : (b-a).val+r+2 ≤ 2*cap := by
    obtain ⟨j,e⟩ := evenRing col ring
    omega
  have := rankRegular col reg no le ring
  omega
end Alpine
end

-- MidTree
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v : Fin n}
    [Nonempty (Fin n)]
structure MidTree (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D S R T : Finset (Fin n)) (i : Fin 2) (k : ℕ) [NeZero (2*k)]
    (f : Fin (2*k) ↪ Fin n) : Prop where
  reg : ∀ x, (G.neighborSet x).ncard = 3
  no : long G 7
  anchor : Anchored G S k
  image : S = univ.image f
  cyc : ∀ a, G.Adj (f a) (f (a+1))
  off : Disjoint T S
  sub : R ⊆ T
  eq : R ⊆ roots G col i S
  lo : 12 ≤ k
  hi : k ≤ 15
  rk : rank16 col D = k
  kind : plain G col D S k ∨ centered G D k f
variable (b : MidTree G col D S R T i k f)
include b
set_option maxHeartbeats 650000 in
omit [Nonempty (Fin n)] in
lemma MidTree.mem (a) : f a ∈ S := b.image ▸ mem_image_of_mem f (mem_univ _)
set_option maxHeartbeats 650000 in
omit [Nonempty (Fin n)] in
lemma MidTree.out (a) : f a ∉ T := fun m => disjoint_left.mp b.off m (b.mem a)
set_option maxHeartbeats 650000 in
omit [Nonempty (Fin n)] in
lemma MidTree.source (m : v ∈ R) : ∃ a, G.Adj (f a) v := by
  have m := b.eq m
  obtain ⟨_,_,u,us,e⟩ := root_mem m
  rw [b.image] at us
  obtain ⟨a,_,rfl⟩ := mem_image.mp us
  exact ⟨a,e.symm⟩
set_option maxHeartbeats 650000 in
omit [Nonempty (Fin n)] in
lemma MidTree.color (m : v ∈ R) : col v = i := by
  have m := b.eq m
  exact (root_mem m).2.1
set_option maxHeartbeats 650000 in
omit [Nonempty (Fin n)] in
lemma MidTree.word {h : ℕ} (m : p ∈ pool G R T h) : fromRoot G R T f p := by
  obtain ⟨pos,_,y,hy,r⟩ := poolInfo b.sub m
  obtain ⟨a,e⟩ := b.source hy
  refine ⟨a,y,hy,e,?_⟩
  generalize steps p = j at r pos ⊢
  cases j with
  | zero => omega
  | succ j => exact useSpoke (b.out a) r
variable {a c : Fin (2*k)} {h l : ℕ}
set_option maxHeartbeats 650000 in
omit [Nonempty (Fin n)] in
lemma MidTree.trace (m : p ∈ stage G R T h) : ∃ a, trace9 G R T f a (h+1) p := by
  obtain ⟨u,ur,r⟩ := inStage.mp m
  obtain ⟨a,e⟩ := b.source ur
  exact ⟨a,u,ur,e,useSpoke (b.out a) r⟩
set_option maxHeartbeats 650000 in
lemma MidTree.tipIn (m : trace9 G R T f a h p) : tip p ∈ T := by
  obtain ⟨u,ur,_,r⟩ := m
  exact (shape r (b.sub ur)).2 (tipMem (tipSpec r))
set_option maxHeartbeats 650000 in
omit [Nonempty (Fin n)] in
lemma MidTree.position (hp : trace9 G R T f a h p) (hq : trace9 G R T f c l p) :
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
set_option maxHeartbeats 650000 in
lemma MidTree.separate (hp : trace9 G R T f a h p) (hq : trace9 G R T f c l q)
    (sm : h ≤ 7) (low : l ≤ 7) (eq : tip p = tip q) (ne : p ≠ q) :
    a ≠ c ∧
    (h+l ≤ 6 ∨ 14 ≤ k ∧ h+l ≤ 8 → 18 ≤ (c-a).val+h+l ∧ (c-a).val+h+l+18 ≤ 2*k+2*(h+l)) ∧
    (h+l ≤ 5 → False) ∧ (14 ≤ k → h+l ≤ 7 → False) := by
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
  have := gaps a c diff
  have K := b.hi
  have rng := midLevel b.lo b.hi
  have small : 4 ≤ level k := by split at rng <;> omega
  have big : 14 ≤ k → 5 ≤ level k := by split at rng <;> omega
  have even := hit.parity col ((b.color ur).trans (b.color vr).symm)
  obtain ⟨m,ev⟩ := even
  have sep (t : h+l ≤ 6 ∨ 14 ≤ k ∧ h+l ≤ 8) :
      18 ≤ (c-a).val+h+l ∧ (c-a).val+h+l+18 ≤ 2*k+2*(h+l) := by
    have d : h+l+2*0+2 ≤ 2*level k := by omega
    have := midGap hit b.reg b.no b.rk b.lo b.hi b.image b.kind 0 9 (by omega) small d
    have := midGap hit.swap b.reg b.no b.rk b.lo b.hi b.image b.kind 0 9 (by omega) small (by omega)
    omega
  have strong (t : 14 ≤ k) (s : h+l ≤ 7) : False := by
    have := midGap hit b.reg b.no b.rk b.lo b.hi b.image b.kind 1 11 (by omega) (big t) (by omega)
    have := midGap hit.swap b.reg b.no b.rk b.lo b.hi b.image b.kind 1 11 (by omega) (big t) (by omega)
    omega
  refine ⟨diff,sep,fun u => ?_,strong⟩
  have := sep (.inl (by omega))
  by_cases z : 14 ≤ k
  · exact strong z (by omega)
  omega
set_option maxHeartbeats 650000 in
lemma MidTree.middle (hp : p ∈ pool G R T 4) : tip p ∈ T \ R := by
  obtain ⟨pos,le,y,m,r⟩ := poolInfo b.sub hp
  refine mem_sdiff.mpr ⟨(shape r (b.sub m)).2 (tipMem (tipSpec r)),?_⟩
  intro t
  obtain ⟨u,g⟩ := b.source t
  have z : trace9 G R T f u 0 [tip p] := ⟨tip p,t,g,mem_singleton_self _⟩
  have zero : steps [tip p] = 0 := rfl
  have ne : p ≠ [tip p] := fun e => by have := congrArg steps e;omega
  obtain ⟨a,r⟩ := b.word hp
  exact (b.separate (a:=a) (h:=steps p) r z (by omega) (by decide)
    (by simp [tip]) ne).2.2.1 (by omega)
set_option maxHeartbeats 650000 in
theorem MidTree.unique (hp : p ∈ pool G R T 4) (hq : q ∈ pool G R T 4)
    (len : steps p + steps q ≤ 5 ∨ 14 ≤ k ∧ steps p + steps q ≤ 7)
    (eq : tip p = tip q) : p = q := by
  by_contra ne
  obtain ⟨a,r⟩ := b.word hp
  obtain ⟨c,t⟩ := b.word hq
  have := (poolInfo b.sub hp).2.1
  have := (poolInfo b.sub hq).2.1
  have := b.separate (a:=a) (c:=c) (h:=steps p) (l:=steps q) r t (by omega) (by omega) eq ne
  rcases len with u|⟨u,v⟩
  · exact this.2.2.1 u
  exact this.2.2.2 u v
set_option maxHeartbeats 650000 in
lemma MidTree.sitesIn (low : j < 4) : sites G R T j ⊆ T \ R := by
  intro v hv
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  exact b.middle (inPool low hp)
set_option maxHeartbeats 650000 in
lemma MidTree.apart {a : ℕ} (diff : a ≠ j) (low : a+j ≤ 3 ∨ 14 ≤ k ∧ a+j ≤ 5 ∧ a < 4 ∧ j < 4) :
    Disjoint (sites G R T a) (sites G R T j) := by
  apply Finset.disjoint_left.mpr
  intro v ha hj
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
  obtain ⟨q,hq,e⟩ := mem_image.mp hj
  have lp := (stageInfo b.sub hp).1
  have lq := (stageInfo b.sub hq).1
  have eq := b.unique (inPool (by omega) hq) (inPool (by omega) hp) (by omega) e
  subst q;omega
set_option maxHeartbeats 650000 in
lemma MidTree.injectSite (low : j ≤ 1 ∨ 14 ≤ k ∧ j ≤ 2) :
    Set.InjOn tip (↑(stage G R T j) : Set (List (Fin n))) := by
  intro p hp q hq same
  have := (stageInfo b.sub hp).1
  have := (stageInfo b.sub hq).1
  exact b.unique (inPool (by omega) hp) (inPool (by omega) hq) (by omega) same
set_option maxHeartbeats 650000 in
lemma MidTree.siteCount (low : j ≤ 1 ∨ 14 ≤ k ∧ j ≤ 2) :
    (sites G R T j).card = (stage G R T j).card :=
  card_image_of_injOn (b.injectSite low)
set_option maxHeartbeats 650000 in
lemma MidTree.exactStep (low : j ≤ 1 ∨ 14 ≤ k ∧ j ≤ 2) :
    (stage G R T (j+1)).card + cross G (sites G R T j) Tᶜ = 2*(stage G R T j).card := by
  rw [← stageDouble b.reg b.sub]
  congr 1
  unfold cross sites
  rw [sum_image (b.injectSite low)]
  refine sum_congr rfl fun p _ => ?_
  have := degreeSplit b.reg T (tip p)
  unfold escapes
  omega
set_option maxHeartbeats 650000 in
lemma MidTree.other
    (odd : j = 0 ∨ j = 2) (m : v ∈ sites G R T j) : col v ≠ i := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp m
  obtain ⟨_,u,hu,r⟩ := stageInfo b.sub hp
  have co := b.color hu
  have h := colorRoute col r (tipSpec r)
  rw [co] at h
  omega
end Alpine
end

-- MidPair
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D R S T B W : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (b : MidTree G col D S R T i k f)
include b
lemma MidTree.partner9 (sm : k ≤ 13) {a : Fin (2*k)} (ur : u ∈ R) (au : G.Adj (f a) u)
    (hp : p ∈ routes G T 3 u u) (dbl : doubledAt G R T p) :
    ∃ (l : Fin (2*k)) (v : Fin n) (s : List (Fin n)), v ∈ R ∧ G.Adj (f l) v ∧
      12 ≤ (l-a).val ∧ (l-a).val ≤ 14 ∧ s ∈ routes G T 5 (f l) v ∧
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
  have rng := midLevel b.lo b.hi
  rw [if_pos sm] at rng
  have := midGap meet b.reg b.no b.rk b.lo b.hi b.image b.kind 0 9 (by omega) (by omega) (by omega)
  have := midGap meet.swap b.reg b.no b.rk b.lo b.hi b.image b.kind 0 9 (by omega) (by omega) (by omega)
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
    have h := b.injectSite (.inl (by decide : 1 ≤ 1)) right left (by simp [tip])
    apply ne
    simpa using congrArg (fun w => w ++ [z]) h
  refine ⟨l,v,[v,r,s,z,y,x],vr,lv,by omega,by omega,?_,rfl,rfl⟩
  exact prepend vr' rt (fun h => b.out l (h ▸ rt))
    (prepend rs st sv (prepend st' zt tr (prepend yz.symm yt neq
      (prepend xy.symm xt (Ne.symm zx) (mem_singleton_self _)))))
lemma MidTree.pairNine (sm : k ≤ 13) (ur : u ∈ R) (hp : p ∈ routes G T 3 u u)
    (hq : q ∈ routes G T 3 u u) (dp : doubledAt G R T p) (dq : doubledAt G R T q)
    (eq : p[1]? = q[1]?) :
    p = q := by
  obtain ⟨a,au⟩ := b.source ur
  obtain ⟨l,v,s,vr,lv,lo,hi,sv,es,p'⟩ := b.partner9 sm ur au hp dp
  obtain ⟨m,w,t,wr,mw,low,high,tw,et,q'⟩ := b.partner9 sm ur au hq dq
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
theorem MidTree.doubles9 (sm : k ≤ 13) :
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
    exact b.pairNine sm (ur _ hp) (t _ hp).1 (r.symm ▸ (t _ hq).1)
      (dp _ hp) (dp _ hq) ((t _ hp).2.1.trans (s.symm ▸ (t _ hq).2.1.symm))
  rw [startCount] at le
  change 2*Z.card ≤ _
  omega
lemma MidTree.parentCount (vz : v ∈ sites G R T 2) :
    (nbr G (sites G R T 1) v).card = (wordsAt G R T 2 v).card := by
  have vt := (mem_sdiff.mp (b.sitesIn (by decide) vz)).1
  apply Nat.le_antisymm
  · have off := disjoint_right.mp (b.apart (by decide : 0 ≠ 2) (.inl (by decide))) vz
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
  have := b.injectSite (.inl le_rfl) (m p hp) (m q hq) same
  exact (e p hp).2.trans ((congrArg (fun t => t ++ [v]) this).trans (e q hq).2.symm)
lemma MidTree.atThird9 (sm : k ≤ 13) (v : Fin n) : (wordsAt G R T 2 v).card ≤ 2 := by
  by_contra! h
  obtain ⟨p,hp⟩ := card_pos.mp (by omega : 0 < (wordsAt G R T 2 v).card)
  obtain ⟨q,hq,nq⟩ := exists_mem_ne (by omega : 1 < (wordsAt G R T 2 v).card) p
  obtain ⟨r,hr,nr⟩ := exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset _).card < (wordsAt G R T 2 v).card by rw [card_pair nq.symm];omega)
  simp at nr
  obtain ⟨a,ap⟩ := b.trace (mem_filter.mp hp).1
  obtain ⟨c,cq⟩ := b.trace (mem_filter.mp hq).1
  obtain ⟨d,dr⟩ := b.trace (mem_filter.mp hr).1
  have sep {a c : Fin (2*k)} {p q : List (Fin n)} (x : trace9 G R T f a 3 p)
      (y : trace9 G R T f c 3 q) (e : tip p = tip q) (diff : p ≠ q) :
      12 ≤ (c-a).val ∧ (c-a).val ≤ 14 := by
    have := (b.separate x y (by decide) (by decide) e diff).2.1 (.inl (by decide))
    omega
  have eq := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
  have e := (mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm
  have := sep ap cq eq nq.symm
  have := sep ap dr e (Ne.symm nr.1)
  rcases le_total (c-a) (d-a) with l|l
  · have u := sep cq dr (eq.symm.trans e) (Ne.symm nr.2)
    rw [show d-c = (d-a)-(c-a) from (sub_sub_sub_cancel_right _ _ _).symm,Fin.sub_val_of_le l] at u
    omega
  have u := sep dr cq (e.symm.trans eq) nr.2
  rw [show c-d = (c-a)-(d-a) from (sub_sub_sub_cancel_right _ _ _).symm,Fin.sub_val_of_le l] at u
  omega
variable (sm : k ≤ 13)
include sm
lemma MidTree.paths9 (vz : v ∈ sites G R T 2) :
    (wordsAt G R T 2 v).card = 1 + flag (doubles G R T) v := by
  have := hasWord vz
  have := b.atThird9 sm v
  have e : v ∈ doubles G R T ↔ (wordsAt G R T 2 v).card = 2 := by
    simp [doubles,wordsAt,vz]
  unfold flag
  simp only [e]
  split <;> omega
lemma MidTree.totalPaths9 :
    (stage G R T 2).card = (sites G R T 2).card + (doubles G R T).card := by
  have inc : ∀ p ∈ stage G R T 2, tip p ∈ sites G R T 2 :=
    fun _ h => mem_image_of_mem _ h
  have e := sum_fiberwise_of_maps_to inc (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  rw [← e]
  change ∑ x ∈ sites G R T 2, (wordsAt G R T 2 x).card = _
  rw [sum_congr rfl (fun _ h => b.paths9 sm h), sum_add_distrib,
      sumFlag (show doubles G R T ⊆ sites G R T 2 from filter_subset _ _)]
  simp
lemma MidTree.neighbors9 (be : B = ((T \ R) \ sites G R T 0) \ sites G R T 1)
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
      exact disjoint_right.mp (b.apart (by decide : 0 ≠ 2) (.inl (by decide))) vz
        (mem_image.mpr ⟨[x,v],inStage.mpr ⟨x,xr,prepend vx.symm vt vx.ne
          (mem_singleton_self _)⟩,rfl⟩)
    intro xx
    have := b.other (.inl rfl) xx
    have := col.valid vx
    omega
  have t := degreeSplit b.reg T v
  rw [← e,nb_union G v dj] at t
  have h : (nbr G Y v).card = 1 + flag (doubles G R T) v :=
    (b.parentCount vz).trans (b.paths9 sm vz)
  omega
end Alpine
end

-- MidTriple
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k h l : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v x : Fin n}
    {a c : Fin (2*k)} [Nonempty (Fin n)]
variable {d : Fin (2*k)} {r : List (Fin n)}
variable (b : MidTree G col D S R T i k f) (high : 14 ≤ k)
include b high
set_option maxHeartbeats 800000 in
lemma MidTree.offset (hp : trace9 G R T f a 4 p) (hq : trace9 G R T f c 4 q)
    (hr : trace9 G R T f d 4 r) (eq : tip p = tip q) (e : tip p = tip r)
    (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    (c-a).val = 10 ∧ (d-a).val = 20 ∨ (c-a).val = 20 ∧ (d-a).val = 10 := by
  have cap := b.hi
  have := (b.separate hp hq (by decide) (by decide) eq pq).2.1 (.inr ⟨high,by decide⟩)
  have := (b.separate hp hr (by decide) (by decide) e pr).2.1 (.inr ⟨high,by decide⟩)
  rcases le_total (c-a) (d-a) with h|h
  · have u := (b.separate hq hr (by decide) (by decide) (eq.symm.trans e) qr).2.1 (.inr ⟨high,by decide⟩)
    rw [show d-c = (d-a)-(c-a) from (sub_sub_sub_cancel_right _ _ _).symm,Fin.sub_val_of_le h] at u
    omega
  have u := (b.separate hr hq (by decide) (by decide) (e.symm.trans eq) qr.symm).2.1 (.inr ⟨high,by decide⟩)
  rw [show c-d = (c-a)-(d-a) from (sub_sub_sub_cancel_right _ _ _).symm,Fin.sub_val_of_le h] at u
  omega
set_option maxHeartbeats 800000 in
lemma MidTree.carry (hp : trace9 G R T f a 4 p) (m : p ∈ wordsAt G R T 3 v)
    (large : 3 ≤ (wordsAt G R T 3 v).card) (o : ℕ) (oo : o = 10 ∨ o = 20) :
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
    have j := b.offset high hp hc hd eq e nq.symm (Ne.symm no.1) (Ne.symm no.2)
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
    exact this.2.2.2 high (by decide)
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
set_option maxHeartbeats 800000 in
lemma MidTree.backThree (hp : trace9 G R T f a 4 p) (m : p ∈ wordsAt G R T 3 v)
    (large : 3 ≤ (wordsAt G R T 3 v).card) :
    ∃ (c : Fin (2*k)) (q : List (Fin n)), (c-a).val = 10 ∧
      trace9 G R T f c 7 (q ++ [tip p.dropLast,tip p.dropLast.dropLast,
        tip p.dropLast.dropLast.dropLast]) ∧ tip q = tip p := by
  obtain ⟨c,q,off,t,last⟩ := b.carry high hp m large 10 (.inl rfl)
  obtain ⟨p3,pz,ep⟩ := hp.prev
  obtain ⟨p2,zy,ez⟩ := p3.prev
  obtain ⟨p1,yx,ey⟩ := p2.prev
  have ne : tip p.dropLast ≠ tip p.dropLast.dropLast.dropLast := by
    intro e
    have h := b.separate p3 p1 (by decide) (by decide) e (by
      intro id
      obtain ⟨x,u,_,ax⟩ := p3
      obtain ⟨y,v,_,ay⟩ := p1
      have lx := (shape ax (b.sub u)).1
      have ly := (shape ay (b.sub v)).1
      rw [id] at lx
      omega)
    exact h.1 rfl
  refine ⟨c,q,off,?_,last⟩
  simpa only [List.append_assoc,List.cons_append,List.nil_append] using
    t.extend (b.tipIn p1) (by simpa [tip] using yx) (by simpa [tip] using ne)
set_option maxHeartbeats 800000 in
lemma MidTree.noRepeat (hp : p ∈ wordsAt G R T 3 v)
    (hx : 3 ≤ (wordsAt G R T 3 v).card) (hq : q ∈ wordsAt G R T 3 x)
    (hy : 3 ≤ (wordsAt G R T 3 x).card)
    (eq : p.dropLast.dropLast.dropLast = q.dropLast.dropLast.dropLast) : p = q := by
  obtain ⟨a,ap⟩ := b.trace (mem_filter.mp hp).1
  obtain ⟨c,cq⟩ := b.trace (mem_filter.mp hq).1
  have same := b.position (eq ▸ ap.prev.1.prev.1.prev.1) cq.prev.1.prev.1.prev.1
  subst c
  obtain ⟨d,r,dr,ar,er⟩ := b.backThree high ap hp hx
  obtain ⟨g,s,gs,as',es⟩ := b.backThree high cq hq hy
  have sg := sub_left_inj.mp (show d-a = g-a from Fin.ext (dr.trans gs.symm))
  subst g
  rw [eq] at ar
  have id : r ++ [tip p.dropLast,tip p.dropLast.dropLast,tip q.dropLast.dropLast.dropLast] =
      s ++ [tip q.dropLast,tip q.dropLast.dropLast,tip q.dropLast.dropLast.dropLast] := by
    by_contra neq
    exact (b.separate ar as' (by decide) (by decide) (by simp [tip]) neq).1 rfl
  have h : tip p.dropLast.dropLast = tip q.dropLast.dropLast ∧
      tip p.dropLast = tip q.dropLast ∧ r = s := by
    have := congrArg List.reverse id
    simpa using this
  have z := ap.prev.2.2
  rw [← ap.prev.1.prev.2.2,← ap.prev.1.prev.1.prev.2.2,eq,h.1,h.2.1,← er,h.2.2,es,
    cq.prev.1.prev.1.prev.2.2,cq.prev.1.prev.2.2,cq.prev.2.2] at z
  exact z.symm
set_option maxHeartbeats 800000 in
lemma MidTree.four (v : Fin n) : (wordsAt G R T 3 v).card ≤ 3 := by
  refine le_trans (b:=(nbr G T v).card) ?_ (smallNbr b.reg _ _)
  have pre (p) (hp : p ∈ wordsAt G R T 3 v) :
      tip p.dropLast ∈ nbr G T v ∧ p.dropLast ++ [v] = p := by
    obtain ⟨a,t⟩ := b.trace (mem_filter.mp hp).1
    have e := (mem_filter.mp hp).2
    exact ⟨mem_filter.mpr ⟨b.tipIn t.prev.1,e ▸ t.prev.2.1⟩,by rw [← e,t.prev.2.2]⟩
  refine card_le_card_of_injOn (fun p => tip p.dropLast) (fun p h => (pre p h).1) ?_
  intro p hp q hq same
  have := b.injectSite (.inr ⟨high,le_rfl⟩) (priorStage (mem_filter.mp hp).1)
    (priorStage (mem_filter.mp hq).1) same
  exact (pre p hp).2.symm.trans ((congrArg (fun s => s ++ [v]) this).trans (pre q hq).2)
set_option maxHeartbeats 800000 in
lemma MidTree.countFourth :
    3*(stage G R T 3).card ≤ 6*(sites G R T 3).card + cross G R T := by
  let V := (sites G R T 3).filter fun z => (wordsAt G R T 3 z).card = 3
  let K := (stage G R T 3).filter (fun p => tip p ∈ V)
  have good (p) (hp : p ∈ K) : p ∈ wordsAt G R T 3 (tip p) ∧
      3 ≤ (wordsAt G R T 3 (tip p)).card :=
    ⟨mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩,(mem_filter.mp (mem_filter.mp hp).2).2.ge⟩
  have t : K.card ≤ (stage G R T 0).card := by
    refine card_le_card_of_injOn (fun p => p.dropLast.dropLast.dropLast)
      (fun p hp => priorStage (priorStage (priorStage (mem_filter.mp hp).1))) ?_
    intro p hp q hq eq
    exact b.noRepeat high (good p hp).1 (good p hp).2 (good q hq).1 (good q hq).2 eq
  have nk : K.card = 3*V.card := chargePaths (fun _ m => (mem_filter.mp m).2)
  rw [startCount,nk] at t
  have inc : ∀ p ∈ stage G R T 3, tip p ∈ sites G R T 3 :=
    fun _ h => mem_image_of_mem _ h
  have e := sum_fiberwise_of_maps_to inc (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  have u : (stage G R T 3).card ≤ 2*(sites G R T 3).card + V.card := by
    rw [← e,← sumFlag (show V ⊆ sites G R T 3 from filter_subset _ _),mul_comm]
    change ∑ x ∈ sites G R T 3, (wordsAt G R T 3 x).card ≤ _
    rw [← smul_eq_mul,← sum_const,← sum_add_distrib]
    apply sum_le_sum
    intro x h
    have := b.four high x
    simp only [flag,V,mem_filter,h,true_and]
    split <;> omega
  omega
end Alpine
end

-- MidLoss
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D R S T H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {v : Fin n}
    [Nonempty (Fin n)]
variable (b : MidTree G col D S R T i k f)
include b
set_option maxHeartbeats 650000 in
lemma MidTree.outer (td : T ⊆ D) (degree : ∀ x ∈ D, 2 ≤ (nbr G D x).card) (sm : j < 4) :
    cross G (sites G R T j) Dᶜ ≤ 2^(j+1) * (S \ depths G D (j+3)).card := by
  let P := poor G D R (1+(j+1))
  let Z := sites G R T j
  let E := Z \ depths G D 1
  have ps : P ⊆ R := filter_subset _ _
  have sub : P ⊆ T := ps.trans b.sub
  have initial : P.card ≤ (S \ depths G D (j+3)).card := by
    refine le_trans (b:=(poor G D (roots G col i S) (1+(j+1))).card)
      (card_le_card (filter_subset_filter _ b.eq)) ?_
    have a := poorBound b.reg b.anchor (col:=col) (i:=i) rfl D (1+(j+1))
    refine a.trans (card_le_card ?_)
    intro x h
    obtain ⟨m,_,off⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨m,fun e => off (depth_mono b.reg D (by omega) e)⟩
  have cost : cross G Z Dᶜ ≤ E.card := by
    refine le_trans (b:=∑ x ∈ Z, flag E x) (sum_le_sum ?_) (sumFlag sdiff_subset).le
    intro x hx
    have := degreeSplit b.reg D x
    have := degree x (td (mem_sdiff.mp (b.sitesIn sm hx)).1)
    by_cases h : x ∈ depths G D 1
    · have h' : (nbr G D x).card = 3 := (mem_filter.mp h).2
      omega
    rw [flag,if_pos (show x ∈ E from mem_sdiff.mpr ⟨hx,h⟩)]
    omega
  have lost : E ⊆ sites G P T j := by
    intro x hx
    obtain ⟨m,off⟩ := mem_sdiff.mp hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp m
    obtain ⟨u,ur,t⟩ := inStage.mp hp
    have bad : u ∈ P := by
      refine mem_filter.mpr ⟨ur,fun h => off ?_⟩
      exact (walkWithin b.reg h t).1 (tipMem (tipSpec t))
    exact mem_image.mpr ⟨p,inStage.mpr ⟨u,bad,t⟩,rfl⟩
  have cnt (h : ℕ) : (stage G P T h).card ≤ 2^(h+1) * P.card := by
    induction h with
    | zero =>
      rw [startCount]
      have lo : (∑ _x ∈ P, (2:ℕ)) = 2^(0+1)*P.card := by simp [mul_comm]
      rw [← lo]
      exact sum_le_sum (fun x hx => forward b.reg (col:=col) (i:=i) rfl b.off x (b.eq (ps hx)))
    | succ h ih =>
      have := stageDouble b.reg sub h
      rw [pow_succ,mul_comm _ (2:ℕ),mul_assoc]
      omega
  exact cost.trans ((card_le_card lost).trans (card_image_le.trans
    ((cnt j).trans (Nat.mul_le_mul_left _ initial))))
set_option maxHeartbeats 650000 in
lemma MidTree.outerFee (td : T ⊆ D) (degree : ∀ x ∈ D, 2 ≤ (nbr G D x).card) (sm : j < 4)
    (low : j+3 ≤ level k) : cross G (sites G R T j) Dᶜ ≤ 2^(j+1) ∧
    (j+3 < level k → cross G (sites G R T j) Dᶜ = 0) := by
  obtain ⟨deep,few⟩ := midAll b.reg b.lo b.hi b.image b.kind
  have fee := b.outer td degree sm
  refine ⟨fee.trans ?_,fun near => ?_⟩
  · have := card_le_card (sdiff_subset_sdiff (Subset.refl S) (depth_mono b.reg D low))
    simpa using Nat.mul_le_mul_left (2^(j+1)) (this.trans few)
  have incl := deep.trans (depth_mono b.reg D (by omega : j+3 ≤ level k-1))
  simpa [sdiff_eq_empty_iff_subset.mpr incl] using fee
set_option maxHeartbeats 650000 in
lemma MidTree.minority (h : Shore G col D S H i k d) (e : T = D ∩ H)
    (odd : j = 0 ∨ j = 2) :
    cross G (sites G R T j) Tᶜ ≤ cross G (sites G R T j) Dᶜ := by
  apply sum_le_sum
  intro x hx
  have t := (mem_sdiff.mp (b.sitesIn (by omega) hx)).1
  have c := b.other odd hx
  rw [e] at t
  apply card_le_card
  intro y hy
  obtain ⟨out,edge⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨mem_compl.mpr (fun yd => mem_compl.mp out ?_),edge⟩
  rw [e]
  exact mem_inter.mpr ⟨yd,h.closed x (mem_inter.mp t).2 c y edge⟩
set_option maxHeartbeats 650000 in
lemma MidTree.majority (e : T = D ∩ H) (r : R = localRoots G col i D S) :
    cross G (sites G R T 1) Tᶜ ≤ cross G (sites G R T 1) Dᶜ + farLinks G col i S H := by
  let Y := sites G R T 1
  have sub : Y ⊆ H \ roots G col i S := by
    have t : Y ⊆ T \ R := b.sitesIn (by decide)
    rw [e,← middleEq r] at t
    exact t.trans (sdiff_subset_sdiff inter_subset_right Subset.rfl)
  have inc : Tᶜ ⊆ Dᶜ ∪ (Hᶜ \ Dᶜ) := by
    intro x hx
    rw [e] at hx
    simp at hx ⊢
    tauto
  have le := crossSub G (Subset.refl Y) inc
  rw [splitCross G Y disjoint_sdiff_self_right] at le
  exact le.trans (Nat.add_le_add_left (crossSub G sub sdiff_subset) _)
end Alpine
end

-- MidTangent
namespace Alpine
open Finset
structure MidAffine where
  a : ℕ
  b : ℕ
  h : ℕ
  r : ℕ
def midFit (i j : ℕ) (u : MidAffine) : MidAffine :=
  let w := 2^i*2^(2-j)
  if j ≤ 2 then ⟨u.a+w*(j+2),u.b+w*i*2,u.h+w*i*j,max u.r j⟩ else u
def midForm : ℕ → ℕ → MidAffine
  | 0, _ => ⟨0,0,0,0⟩
  | i+1, z => midFit i (z%4) (midForm i (z/4))
set_option maxHeartbeats 1600000 in
lemma midPush {i j D Q g : ℕ} (hj : j ≤ 2) (ok : 2*Q+j*g ≤ D) :
    2^i*2^(2-j)*((j+2)*D) ≤ midLine D Q g i + 2^i*2^(2-j)*(i*(2*Q+j*g)) := by
  have le : midTerm D Q g i j ≤ midLine D Q g i := by
    unfold midLine
    interval_cases j <;> omega
  rw [midTerm,if_pos ok] at le
  have := Nat.mul_le_mul_left (2^i*2^(2-j)) (show (j+2)*D ≤ (j+2)*D - i*(2*Q+j*g) + i*(2*Q+j*g) by omega)
  rw [mul_add] at this
  exact this.trans (Nat.add_le_add_right le _)
set_option maxHeartbeats 1600000 in
lemma midFormBound (i z D Q g : ℕ)
    (ok : 2*Q+(midForm i z).r*g ≤ D) :
    (midForm i z).a*D ≤ (∑ j ∈ range i, midLine D Q g j) +
      (midForm i z).b*Q + (midForm i z).h*g := by
  induction i generalizing z with
  | zero => simp [midForm]
  | succ i ih =>
    rw [sum_range_succ]
    simp only [midForm,midFit] at ok ⊢
    split_ifs at ok ⊢
    · dsimp only at ok ⊢
      have a := ih (z/4) (by
        have := Nat.mul_le_mul_right g (le_max_left (midForm i (z/4)).r (z%4))
        omega)
      have b := midPush (i:=i) (j:=z%4) (D:=D) (Q:=Q) (g:=g) ‹_› (by
        have := Nat.mul_le_mul_right g (le_max_right (midForm i (z/4)).r (z%4))
        omega)
      linarith only [a,b]
    · have := ih (z/4) ok
      omega
def midTrial (Q g n : ℕ) (a : MidAffine) : Bool :=
  let D := 3*n-Q
  decide (4*(n+g)*D+a.b*Q+a.h*g<a.a*D)
def midRange (l u Q g z : ℕ) : Bool :=
  let a := midForm 10 z
  decide (Q < l) && decide (2*Q+a.r*g ≤ 3*l-Q) &&
    midTrial Q g l a && midTrial Q g u a
set_option maxHeartbeats 1600000 in
lemma midArc {l u m Q g : ℕ} (a : MidAffine)
    (small : Q < l) (lo : l ≤ m) (hi : m ≤ u)
    (x : midTrial Q g l a = true) (y : midTrial Q g u a = true) :
    4*(m+g)*(3*m-Q)+a.b*Q+a.h*g < a.a*(3*m-Q) := by
  simp only [midTrial,decide_eq_true_eq] at x y
  by_cases e : m=u
  · exact e.symm ▸ y
  have a1 := Nat.sub_add_cancel (show Q ≤ 3*l by omega)
  have a2 := Nat.sub_add_cancel (show Q ≤ 3*m by omega)
  have a3 := Nat.sub_add_cancel (show Q ≤ 3*u by omega)
  have z : 4*(m+g)*(3*m-Q)+a.b*Q+a.h*g < a.a*(3*m-Q) := by
    rw [show 4*(m+g)*(3*m-Q)+a.b*Q+a.h*g < a.a*(3*m-Q) ↔
        4*(m+g)*(3*m)+a.b*Q+a.h*g+a.a*Q < a.a*(3*m)+4*(m+g)*Q by
      conv_rhs => rw [← a2]
      simp only [mul_add,add_mul]; omega]
    have xl : 4*(l+g)*(3*l)+a.b*Q+a.h*g+a.a*Q < a.a*(3*l)+4*(l+g)*Q := by
      conv => lhs; lhs; lhs; lhs; rhs; rw [← a1]
      conv => rhs; lhs; rhs; rw [← a1]
      simp only [mul_add,add_mul] at x ⊢; omega
    have yl : 4*(u+g)*(3*u)+a.b*Q+a.h*g+a.a*Q < a.a*(3*u)+4*(u+g)*Q := by
      conv => lhs; lhs; lhs; lhs; rhs; rw [← a3]
      conv => rhs; lhs; rhs; rw [← a3]
      simp only [mul_add,add_mul] at y ⊢; omega
    by_contra! h
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le lo
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi
    have pos : 0 < d := by omega
    clear x y
    subst u m
    linarith only [Nat.mul_lt_mul_of_pos_right xl pos, Nat.mul_le_mul_right b yl.le,
      Nat.mul_le_mul_right (b+d) h, Nat.zero_le (b*d*(b+d))]
  exact z
set_option maxHeartbeats 1600000 in
lemma midRangeSound {l u Q g z m w b e : ℕ}
    (pass : midRange l u Q g z = true)
    (lo : l ≤ m-e) (hi : m-e ≤ u) (cut : b+e ≤ Q) (marks : w ≤ g) :
    MidWin m b e w := by
  let a := midForm 10 z
  simp only [midRange,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨sm,ok⟩,x⟩,y⟩ := pass
  have trial := midArc a sm lo hi x y
  let N := m-e
  let D := 3*N-(b+e)
  have den : 3*(m-e)-Q ≤ D := by unfold D N; omega
  have ok' : 2*(b+e)+a.r*w ≤ D := by
    have := Nat.mul_le_mul_left a.r marks
    change 2*Q+a.r*g ≤ 3*l-Q at ok
    omega
  have lower := midFormBound 10 z D (b+e) w ok'
  have cmp : 4*(m-e+g)<a.a := by
    by_contra! h
    have := Nat.mul_le_mul_right (3*(m-e)-Q) h
    omega
  refine ⟨by omega,?_⟩
  change 4*(N+w)*D < ∑ i ∈ range 10, midLine D (b+e) w i
  change a.a*D ≤ _ + a.b*(b+e)+a.h*w at lower
  unfold N
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le den
  have := Nat.mul_le_mul_right j cmp.le
  rw [hj] at lower ⊢
  linarith only [trial,lower,this,Nat.mul_le_mul_left a.b cut,Nat.mul_le_mul_left a.h marks,
    Nat.mul_le_mul_right (3*(m-e)-Q+j) marks]
end Alpine

-- MidRules
namespace Alpine
open Grove Canopy
def MidBlock (t c a b h : ℕ) :=
  ∃ C p g w v : ℕ,
    C < 2*c ∧ c+p ≤ C ∧ 2*p+g+5*C < 10*c ∧ g ≤ C+p ∧
    w ≤ C ∧ w%2 = t%2 ∧
    (∀ x y : ℕ, y < x → x ≤ t → w ≤ y →
       total (3*(x-y)) (3*x-y) 7 ≤ t*(3*x-y)) ∧
    (∀ B ≥ C, ¬MidWin t B p g) ∧ a ≤ v ∧ v ≤ b ∧ ∀ B ≥ C+h, ¬MidWin (t+v) B p g
variable {l u c d a b h t q C p g v : ℕ}
lemma MidBlock.relax {z : ℕ} (f : MidBlock t c a b h) (le : c ≤ z) :
    MidBlock t z 0 0 0 := by
  obtain ⟨B,p,g,w,v,h₁,h₂,h₃,h₄,h₅,h₆,den,no,_⟩ := f
  refine ⟨B+(z-c),p,g,w,0,by omega,by omega,by omega,by omega,by omega,h₆,den,
    fun X hx => no X (by omega),le_rfl,le_rfl,fun X hx => no X (by omega)⟩
abbrev MidCert := ℕ × Bool × ℕ
def checkMark (l u c d a b h : ℕ) : ℕ → List MidCert → Bool
  | q, [] => decide (2*c ≤ d ∨ 7*q+2 > 17*c ∨ 2*q+3*d+1 > 10*c)
  | q, (Q,w,z)::xs =>
    let P := min (Q-d) ((Q-c)/2)
    let G := min Q (min (10*c-1-2*q-3*d) ((17*c-2-7*q)/2))
    (if w then midRange (l+a-P) (u+b) (Q+h) G z else midRange (l-P) u Q G z) &&
    checkMark l u c d a b h (Q+1) xs
set_option maxHeartbeats 1300000 in
lemma checkMarkSound {xs : List MidCert}
    (pass : checkMark l u c d a b h q xs = true)
    (lo : l ≤ t) (hi : t ≤ u)
    (upper : C < 2*c) (lower : c+p ≤ C) (credit : 2*p+g+5*C < 10*c) (bound : g ≤ C+p)
    (first : ¬ MidWin t C p g) (vl : a ≤ v) (vu : v ≤ b) (second : ¬ MidWin (t+v) (C+h) p g)
    (floor : d ≤ C) (base : q ≤ C+p) : False := by
  induction xs generalizing q with
  | nil =>
    simp only [checkMark,decide_eq_true_eq] at pass
    omega
  | cons x xs ih =>
    obtain ⟨Q,w,z⟩ := x
    simp only [checkMark,Bool.and_eq_true] at pass
    by_cases small : C+p ≤ Q
    · cases w
      · exact first (midRangeSound pass.1 (by omega) (by omega) small (by omega))
      · exact second (midRangeSound pass.1 (by omega) (by omega) (by omega) (by omega))
    exact ih pass.2 (by omega)
def midCover (l u c a b h d : ℕ) (js : List ℕ) (xs : List MidCert) :=
  let w := if l = u ∧ l%2 = d%2 then d-2 else d-1
  (decide (d ≤ c) || jumps 7 w (u+w) u l js) && checkMark l u c d a b h (max c d) xs
set_option maxHeartbeats 1300000 in
lemma MidBlock.advance (f : MidBlock t c a b h) (lo : l ≤ t) (u d : ℕ)
    (js : List ℕ) (xs : List MidCert)
    (ok : midCover l u c a b h d js xs = true) : u+1 ≤ t := by
  by_contra! hi
  obtain ⟨C,p,g,w,v,h₁,h₂,h₃,h₄,h₅,h₆,den,first,vl,vu,second⟩ := f
  simp only [midCover,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have floor : d ≤ C := by
    by_contra! h
    rcases ok.1 with h|jump
    · omega
    let W := if l = u ∧ l%2 = d%2 then d-2 else d-1
    have cap : w ≤ W := by unfold W; split <;> omega
    have := jumps.sound jump lo cap (by change w+t ≤ u+W;omega) den
    omega
  exact checkMarkSound ok.2 lo (by omega) h₁ h₂ h₃ h₄ (first C le_rfl) vl vu
    (second _ le_rfl) floor (by omega)
end Alpine

-- MidBands
namespace Alpine
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid51at435to1550plus0 {t : ℕ} (p : MidBlock t 51 0 0 0) (lo : 435 ≤ t) : 1551 ≤ t := by
  have lo := p.advance lo 1028 51 []
    [(104, false, 0), (112, false, 21), (120, false, 85), (121, false, 342), (123, false, 342)] (by decide)
  have lo := p.advance lo 1550 51 []
    [(107, false, 0), (122, false, 0), (123, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid2at17to434plus0 {t : ℕ} (p : MidBlock t 2 0 0 0) (lo : 17 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 4 [318, 501]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid3at17to434plus0 {t : ℕ} (p : MidBlock t 3 0 0 0) (lo : 17 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 6 [221, 487]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid4at17to434plus0 {t : ℕ} (p : MidBlock t 4 0 0 0) (lo : 17 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 8 [148, 461]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid5at17to434plus0 {t : ℕ} (p : MidBlock t 5 0 0 0) (lo : 17 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 10 [97, 412, 488]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid6at18to434plus0 {t : ℕ} (p : MidBlock t 6 0 0 0) (lo : 18 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 12 [73, 348, 478]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid7at21to434plus0 {t : ℕ} (p : MidBlock t 7 0 0 0) (lo : 21 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 14 [71, 311, 467]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid8at24to434plus0 {t : ℕ} (p : MidBlock t 8 0 0 0) (lo : 24 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 16 [69, 276, 454]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid9at27to434plus0 {t : ℕ} (p : MidBlock t 9 0 0 0) (lo : 27 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 18 [68, 251, 439]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid10at30to434plus0 {t : ℕ} (p : MidBlock t 10 0 0 0) (lo : 30 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 20 [67, 228, 423, 464]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid11at33to434plus0 {t : ℕ} (p : MidBlock t 11 0 0 0) (lo : 33 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 22 [66, 204, 401, 456]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid12at36to434plus0 {t : ℕ} (p : MidBlock t 12 0 0 0) (lo : 36 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 24 [66, 184, 377, 447]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid13at39to434plus0 {t : ℕ} (p : MidBlock t 13 0 0 0) (lo : 39 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 26 [65, 161, 343, 434, 450]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid14at43to434plus0 {t : ℕ} (p : MidBlock t 14 0 0 0) (lo : 43 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 28 [69, 158, 325, 423, 444]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid15at47to434plus0 {t : ℕ} (p : MidBlock t 15 0 0 0) (lo : 47 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 30 [71, 149, 297, 407, 436]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid16at50to434plus0 {t : ℕ} (p : MidBlock t 16 0 0 0) (lo : 50 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 32 [71, 136, 267, 387, 426, 434, 435]
    [] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid17at54to434plus0 {t : ℕ} (p : MidBlock t 17 0 0 0) (lo : 54 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 429 34 [73, 129, 247, 367, 415, 427, 429, 430]
    [] (by decide)
  have lo := p.advance lo 434 32 [435]
    [(36, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid18at58to434plus0 {t : ℕ} (p : MidBlock t 18 0 0 0) (lo : 58 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 422 36 [75, 123, 227, 344, 403, 419, 422, 423]
    [] (by decide)
  have lo := p.advance lo 434 32 [433, 435]
    [(41, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid19at61to434plus0 {t : ℕ} (p : MidBlock t 19 0 0 0) (lo : 61 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 416 38 [74, 109, 190, 297, 377, 406, 414, 416, 417]
    [] (by decide)
  have lo := p.advance lo 434 32 [432, 435]
    [(45, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid20at65to434plus0 {t : ℕ} (p : MidBlock t 20 0 0 0) (lo : 65 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 409 40 [75, 101, 160, 256, 346, 390, 404, 408, 409, 410]
    [] (by decide)
  have lo := p.advance lo 434 32 [431, 435]
    [(48, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid21at69to434plus0 {t : ℕ} (p : MidBlock t 21 0 0 0) (lo : 69 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 401 42 [77, 96, 140, 222, 309, 368, 392, 399, 401, 402]
    [] (by decide)
  have lo := p.advance lo 434 32 [429, 435]
    [(50, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid22at74to434plus0 {t : ℕ} (p : MidBlock t 22 0 0 0) (lo : 74 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 393 44 [81, 97, 133, 201, 279, 344, 377, 389, 393, 394]
    [] (by decide)
  have lo := p.advance lo 434 32 [428, 434, 435]
    [(53, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid23at82to434plus0 {t : ℕ} (p : MidBlock t 23 0 0 0) (lo : 82 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 385 46 [91, 111, 151, 218, 285, 340, 369, 380, 384, 385, 386]
    [] (by decide)
  have lo := p.advance lo 434 32 [426, 434, 435]
    [(55, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid24at90to434plus0 {t : ℕ} (p : MidBlock t 24 0 0 0) (lo : 90 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 381 47 [104, 133, 186, 253, 312, 352, 370, 378, 380, 381, 382]
    [(47, false, 5803), (49, false, 5803)] (by decide)
  have lo := p.advance lo 434 32 [425, 434, 435]
    [(58, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid25at97to434plus0 {t : ℕ} (p : MidBlock t 25 0 0 0) (lo : 97 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 371 49 [111, 138, 184, 243, 294, 333, 355, 365, 369, 371, 372]
    [(50, false, 5803), (51, false, 5802)] (by decide)
  have lo := p.advance lo 434 32 [423, 433, 435]
    [(60, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid26at105to434plus0 {t : ℕ} (p : MidBlock t 26 0 0 0) (lo : 105 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 366 50 [123, 154, 204, 258, 303, 335, 353, 361, 365, 366, 367]
    [(50, false, 5547), (51, false, 5547), (52, false, 5802), (54, false, 5803)] (by decide)
  have lo := p.advance lo 434 32 [421, 433, 435]
    [(62, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid27at113to434plus0 {t : ℕ} (p : MidBlock t 27 0 0 0) (lo : 113 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 355 52 [130, 157, 200, 248, 286, 316, 336, 347, 352, 354, 355, 356]
    [(53, false, 5546), (56, false, 5803)] (by decide)
  have lo := p.advance lo 434 32 [419, 433, 435]
    [(65, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid28at120to434plus0 {t : ℕ} (p : MidBlock t 28 0 0 0) (lo : 120 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 349 53 [137, 164, 205, 249, 283, 310, 328, 339, 345, 348, 349, 350]
    [(53, false, 1450), (54, false, 1450), (55, false, 5546), (56, false, 5546), (57, false, 5546), (59, false, 5803), (60, false, 5802)] (by decide)
  have lo := p.advance lo 434 32 [417, 432, 435]
    [(67, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid29at128to434plus0 {t : ℕ} (p : MidBlock t 29 0 0 0) (lo : 128 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 335 55 [143, 165, 198, 235, 266, 288, 305, 318, 326, 331, 334, 335, 336]
    [(56, false, 1450), (58, false, 5546), (61, false, 5802), (62, false, 5802)] (by decide)
  have lo := p.advance lo 434 32 [413, 432, 435]
    [(70, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid30at136to434plus0 {t : ℕ} (p : MidBlock t 30 0 0 0) (lo : 136 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 327 56 [151, 173, 205, 238, 265, 284, 298, 309, 316, 321, 324, 326, 327, 328]
    [(56, false, 1386), (57, false, 1386), (58, false, 1450), (59, false, 1450), (61, false, 5546), (63, false, 5546), (65, false, 5802)] (by decide)
  have lo := p.advance lo 434 32 [410, 431, 435]
    [(72, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid31at143to434plus0 {t : ℕ} (p : MidBlock t 31 0 0 0) (lo : 143 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 307 58 [154, 169, 191, 218, 243, 262, 276, 285, 291, 296, 300, 303, 305, 306, 307, 308]
    [(59, false, 1386), (61, false, 1450), (63, false, 1450), (66, false, 5546), (67, false, 5802)] (by decide)
  have lo := p.advance lo 434 32 [404, 430, 435]
    [(75, false, 0)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid32at151to434plus0 {t : ℕ} (p : MidBlock t 32 0 0 0) (lo : 151 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 291 59 [161, 176, 197, 220, 241, 258, 270, 278, 284, 287, 289, 290, 291, 292]
    [(59, false, 362), (60, false, 1386), (61, false, 1386), (62, false, 1386), (63, false, 1450), (65, false, 1450), (67, false, 5546), (69, false, 5546), (71, false, 5802)] (by decide)
  have lo := p.advance lo 434 32 []
    [(76, false, 0), (77, false, 341)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid33at159to434plus0 {t : ℕ} (p : MidBlock t 33 0 0 0) (lo : 159 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 275 61 [165, 174, 186, 201, 218, 233, 246, 256, 262, 266, 269, 271, 273, 274, 275, 276]
    [(62, false, 362), (64, false, 1386), (66, false, 1450), (69, false, 1450), (72, false, 5546), (73, false, 5546)] (by decide)
  have lo := p.advance lo 434 33 []
    [(72, false, 0), (79, false, 86)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid34at166to434plus0 {t : ℕ} (p : MidBlock t 34 0 0 0) (lo : 166 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 256 63 [167, 168, 170, 173, 177, 183, 190, 199, 209, 219, 228, 235, 241, 246, 250, 253, 255, 256, 257]
    [(64, false, 362), (67, false, 1386), (70, false, 1450), (74, false, 5546), (75, false, 5546)] (by decide)
  have lo := p.advance lo 434 34 []
    [(69, false, 0), (77, false, 86), (82, false, 346)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid35at174to434plus0 {t : ℕ} (p : MidBlock t 35 0 0 0) (lo : 174 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 247 64 [175, 176, 178, 180, 183, 187, 192, 198, 204, 211, 218, 224, 229, 233, 237, 240, 242, 244, 245, 246, 247, 248]
    [(64, false, 346), (65, false, 362), (67, false, 362), (69, false, 1386), (71, false, 1386), (74, false, 1450), (77, false, 5546), (78, false, 5546)] (by decide)
  have lo := p.advance lo 434 35 []
    [(67, false, 0), (68, false, 1), (69, false, 5), (71, false, 22), (74, false, 86), (80, false, 346), (84, false, 1386)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid36at182to434plus26 {t : ℕ} (p : MidBlock t 36 26 26 0) (lo : 182 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 264 62 [193, 206, 219, 231, 241, 249, 255, 259, 261, 263, 264, 265]
    [(63, true, 6), (65, true, 22), (67, true, 86), (69, true, 90), (71, true, 346), (73, true, 346), (76, true, 1386), (79, true, 1386), (83, true, 1450), (86, true, 5546)] (by decide)
  have lo := p.advance lo 434 36 []
    [(76, true, 0), (87, true, 86)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid36at222to434plus0 {t : ℕ} (p : MidBlock t 36 0 0 0) (lo : 222 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 283 60 [240, 254, 264, 271, 276, 279, 281, 282, 283, 284]
    [(64, false, 1), (67, false, 22), (69, false, 86), (71, false, 90), (73, false, 346), (76, false, 346), (79, false, 1386), (83, false, 1386), (87, false, 1450)] (by decide)
  have lo := p.advance lo 434 36 []
    [(74, false, 0), (86, false, 86), (87, false, 1370)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid37at232to434plus0 {t : ℕ} (p : MidBlock t 37 0 0 0) (lo : 232 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 275 61 [245, 255, 262, 266, 269, 271, 273, 274, 275, 276]
    [(65, false, 0), (67, false, 5), (69, false, 22), (71, false, 22), (72, false, 86), (74, false, 90), (76, false, 346), (78, false, 346), (80, false, 362), (83, false, 1386), (87, false, 1386), (89, false, 1450)] (by decide)
  have lo := p.advance lo 434 37 []
    [(73, false, 0), (77, false, 22), (85, false, 90), (89, false, 1370)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid38at242to434plus0 {t : ℕ} (p : MidBlock t 38 0 0 0) (lo : 242 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 264 62 [250, 255, 259, 261, 263, 264, 265]
    [(68, false, 0), (70, false, 5), (71, false, 22), (72, false, 22), (73, false, 22), (74, false, 86), (75, false, 86), (76, false, 90), (77, false, 90), (78, false, 90), (79, false, 346), (80, false, 346), (82, false, 346), (84, false, 362), (87, false, 1386), (92, false, 1386)] (by decide)
  have lo := p.advance lo 291 59 [275, 282, 286, 288, 290, 291, 292]
    [(71, false, 0), (74, false, 5), (76, false, 22), (78, false, 22), (79, false, 86), (81, false, 86), (85, false, 346), (92, false, 1386)] (by decide)
  have lo := p.advance lo 434 38 []
    [(76, false, 0), (83, false, 22), (92, false, 346)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid39at252to434plus28 {t : ℕ} (p : MidBlock t 39 28 28 0) (lo : 252 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 291 59 [265, 275, 282, 286, 288, 290, 291, 292]
    [(74, true, 0), (76, true, 5), (77, true, 5), (78, true, 5), (79, true, 22), (81, true, 22), (84, true, 86), (91, true, 346), (94, false, 1386)] (by decide)
  have lo := p.advance lo 434 39 []
    [(82, true, 0), (94, true, 86)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid39at252to434plus30 {t : ℕ} (p : MidBlock t 39 30 33 3) (lo : 252 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 275 61 [260, 265, 269, 271, 273, 274, 275, 276]
    [(73, true, 0), (76, true, 5), (78, true, 22), (80, true, 86), (82, true, 86), (84, true, 90), (89, true, 346), (94, false, 1386)] (by decide)
  have lo := p.advance lo 434 39 []
    [(77, true, 0), (82, true, 21), (91, true, 90), (94, false, 1386)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid40at262to434plus30 {t : ℕ} (p : MidBlock t 40 30 32 2) (lo : 262 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 264 62 [263, 264, 265]
    [(76, true, 0), (79, true, 5), (81, true, 22), (83, true, 22), (85, true, 86), (89, true, 346), (96, true, 346)] (by decide)
  have lo := p.advance lo 275 61 [269, 271, 273, 274, 275, 276]
    [(76, true, 0), (78, true, 5), (79, true, 5), (80, true, 21), (81, true, 22), (82, true, 22), (84, true, 86), (88, true, 86), (96, true, 346)] (by decide)
  have lo := p.advance lo 434 40 []
    [(78, true, 0), (81, true, 5), (85, true, 22), (93, true, 346), (96, false, 1386)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid41at272to434plus31 {t : ℕ} (p : MidBlock t 41 31 31 1) (lo : 272 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 272 62 [273]
    [(78, true, 0), (80, true, 5), (81, true, 5), (82, true, 5), (83, true, 21), (85, true, 22), (88, true, 86), (95, true, 346), (99, false, 1386)] (by decide)
  have lo := p.advance lo 434 41 []
    [(78, true, 0), (79, true, 1), (80, true, 1), (81, true, 5), (82, true, 5), (83, true, 21), (85, true, 22), (89, true, 86), (98, true, 346), (99, false, 1386)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid42at282to434plus30 {t : ℕ} (p : MidBlock t 42 30 30 0) (lo : 282 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 42 []
    [(81, true, 0), (82, true, 1), (83, true, 5), (84, true, 5), (86, true, 21), (89, true, 22), (95, true, 86), (101, false, 1386)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid39at267to434plus32 {t : ℕ} (p : MidBlock t 39 32 38 6) (lo : 267 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 283 60 [273, 277, 280, 282, 283, 284]
    [(73, true, 0), (76, true, 5), (78, true, 21), (80, true, 22), (82, true, 86), (86, true, 90), (94, true, 346)] (by decide)
  have lo := p.advance lo 434 39 []
    [(76, true, 0), (80, true, 5), (87, true, 86), (94, false, 346)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid40at278to434plus32 {t : ℕ} (p : MidBlock t 40 32 37 5) (lo : 278 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 40 []
    [(76, true, 0), (77, true, 1), (78, true, 5), (79, true, 5), (80, true, 5), (82, true, 22), (86, true, 86), (95, true, 346), (96, false, 1386)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid41at289to434plus32 {t : ℕ} (p : MidBlock t 41 32 36 4) (lo : 289 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 41 []
    [(79, true, 0), (81, true, 5), (84, true, 21), (88, true, 86), (97, true, 346), (99, false, 1386)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid42at299to434plus32 {t : ℕ} (p : MidBlock t 42 32 35 3) (lo : 299 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 42 []
    [(82, true, 0), (85, true, 5), (89, true, 21), (97, true, 86), (101, false, 1370)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid43at310to434plus32 {t : ℕ} (p : MidBlock t 43 32 34 2) (lo : 310 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 43 []
    [(85, true, 0), (90, true, 5), (98, true, 86), (104, false, 1370)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid44at321to434plus32 {t : ℕ} (p : MidBlock t 44 32 33 1) (lo : 321 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 44 []
    [(88, true, 0), (94, true, 21), (105, true, 86), (106, false, 1370)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid45at331to434plus32 {t : ℕ} (p : MidBlock t 45 32 32 0) (lo : 331 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 45 []
    [(91, true, 0), (98, true, 21), (109, true, 342)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid39at290to434plus0 {t : ℕ} (p : MidBlock t 39 0 0 0) (lo : 290 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 39 []
    [(76, false, 0), (79, false, 5), (83, false, 22), (92, false, 346), (94, false, 1370)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid40at302to434plus0 {t : ℕ} (p : MidBlock t 40 0 0 0) (lo : 302 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 40 []
    [(79, false, 0), (83, false, 5), (90, false, 86), (96, false, 346)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid41at314to434plus0 {t : ℕ} (p : MidBlock t 41 0 0 0) (lo : 314 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 41 []
    [(81, false, 0), (85, false, 5), (92, false, 86), (99, false, 346)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid42at327to434plus0 {t : ℕ} (p : MidBlock t 42 0 0 0) (lo : 327 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 42 []
    [(84, false, 0), (89, false, 21), (99, false, 86), (101, false, 346)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid43at339to434plus0 {t : ℕ} (p : MidBlock t 43 0 0 0) (lo : 339 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 43 []
    [(86, false, 0), (92, false, 21), (103, false, 346), (104, false, 1370)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid44at351to434plus0 {t : ℕ} (p : MidBlock t 44 0 0 0) (lo : 351 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 44 []
    [(89, false, 0), (96, false, 21), (106, false, 342)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid45at363to434plus0 {t : ℕ} (p : MidBlock t 45 0 0 0) (lo : 363 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 45 []
    [(91, false, 0), (98, false, 21), (109, false, 342)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid46at376to434plus0 {t : ℕ} (p : MidBlock t 46 0 0 0) (lo : 376 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 46 []
    [(93, false, 0), (101, false, 21), (111, false, 342)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid47at388to434plus0 {t : ℕ} (p : MidBlock t 47 0 0 0) (lo : 388 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 47 []
    [(96, false, 0), (104, false, 21), (113, false, 342)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid48at400to434plus0 {t : ℕ} (p : MidBlock t 48 0 0 0) (lo : 400 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 48 []
    [(98, false, 0), (107, false, 21), (116, false, 342)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid49at412to434plus0 {t : ℕ} (p : MidBlock t 49 0 0 0) (lo : 412 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 49 []
    [(100, false, 0), (108, false, 21), (118, false, 86)] (by decide)
  exact lo
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma mid50at425to434plus0 {t : ℕ} (p : MidBlock t 50 0 0 0) (lo : 425 ≤ t) : 435 ≤ t := by
  have lo := p.advance lo 434 50 []
    [(103, false, 0), (112, false, 21), (121, false, 342)] (by decide)
  exact lo
def MidSize (t c k : ℕ) :=
  17 ≤ t ∧ 3*c ≤ t ∧ 11*c ≤ 3*t+26 ∧ 23*c ≤ 3*t+284 ∧
  (14 ≤ k → 10*c ≤ t+138) ∧ (16 ≤ k → 32*c ≤ 3*t+447) ∧
  (17 ≤ k → 49*c ≤ 4*t+753)
def MidPlus (t c k : ℕ) :=
  let a := if k = 15 ∧ c = 41 then 31 else 2*k
  MidBlock t c a (2*k+(3*k-3-c)) (3*k-3-c)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma midShort {t c k : ℕ} (size : MidSize t c k) (cap : c ≤ 3*k-3)
    (lo : 12 ≤ k) (hi : k ≤ 18) (full : MidPlus t c k) : 435 ≤ t := by
  have p := MidBlock.relax full (le_refl c)
  unfold MidSize at size
  by_cases z : c ≤ 2
  · exact mid2at17to434plus0 (p.relax z) (by omega)
  have bound : 3 ≤ c := by omega
  clear z
  by_cases z : c ≤ 3
  · exact mid3at17to434plus0 (p.relax z) (by omega)
  have bound : 4 ≤ c := by omega
  clear z
  by_cases z : c ≤ 4
  · exact mid4at17to434plus0 (p.relax z) (by omega)
  have bound : 5 ≤ c := by omega
  clear z
  by_cases z : c ≤ 5
  · exact mid5at17to434plus0 (p.relax z) (by omega)
  have bound : 6 ≤ c := by omega
  clear z
  by_cases z : c ≤ 6
  · exact mid6at18to434plus0 (p.relax z) (by omega)
  have bound : 7 ≤ c := by omega
  clear z
  by_cases z : c ≤ 7
  · exact mid7at21to434plus0 (p.relax z) (by omega)
  have bound : 8 ≤ c := by omega
  clear z
  by_cases z : c ≤ 8
  · exact mid8at24to434plus0 (p.relax z) (by omega)
  have bound : 9 ≤ c := by omega
  clear z
  by_cases z : c ≤ 9
  · exact mid9at27to434plus0 (p.relax z) (by omega)
  have bound : 10 ≤ c := by omega
  clear z
  by_cases z : c ≤ 10
  · exact mid10at30to434plus0 (p.relax z) (by omega)
  have bound : 11 ≤ c := by omega
  clear z
  by_cases z : c ≤ 11
  · exact mid11at33to434plus0 (p.relax z) (by omega)
  have bound : 12 ≤ c := by omega
  clear z
  by_cases z : c ≤ 12
  · exact mid12at36to434plus0 (p.relax z) (by omega)
  have bound : 13 ≤ c := by omega
  clear z
  by_cases z : c ≤ 13
  · exact mid13at39to434plus0 (p.relax z) (by omega)
  have bound : 14 ≤ c := by omega
  clear z
  by_cases z : c ≤ 14
  · exact mid14at43to434plus0 (p.relax z) (by omega)
  have bound : 15 ≤ c := by omega
  clear z
  by_cases z : c ≤ 15
  · exact mid15at47to434plus0 (p.relax z) (by omega)
  have bound : 16 ≤ c := by omega
  clear z
  by_cases z : c ≤ 16
  · exact mid16at50to434plus0 (p.relax z) (by omega)
  have bound : 17 ≤ c := by omega
  clear z
  by_cases z : c ≤ 17
  · exact mid17at54to434plus0 (p.relax z) (by omega)
  have bound : 18 ≤ c := by omega
  clear z
  by_cases z : c ≤ 18
  · exact mid18at58to434plus0 (p.relax z) (by omega)
  have bound : 19 ≤ c := by omega
  clear z
  by_cases z : c ≤ 19
  · exact mid19at61to434plus0 (p.relax z) (by omega)
  have bound : 20 ≤ c := by omega
  clear z
  by_cases z : c ≤ 20
  · exact mid20at65to434plus0 (p.relax z) (by omega)
  have bound : 21 ≤ c := by omega
  clear z
  by_cases z : c ≤ 21
  · exact mid21at69to434plus0 (p.relax z) (by omega)
  have bound : 22 ≤ c := by omega
  clear z
  by_cases z : c ≤ 22
  · exact mid22at74to434plus0 (p.relax z) (by omega)
  have bound : 23 ≤ c := by omega
  clear z
  by_cases z : c ≤ 23
  · exact mid23at82to434plus0 (p.relax z) (by omega)
  have bound : 24 ≤ c := by omega
  clear z
  by_cases z : c ≤ 24
  · exact mid24at90to434plus0 (p.relax z) (by omega)
  have bound : 25 ≤ c := by omega
  clear z
  by_cases z : c ≤ 25
  · exact mid25at97to434plus0 (p.relax z) (by omega)
  have bound : 26 ≤ c := by omega
  clear z
  by_cases z : c ≤ 26
  · exact mid26at105to434plus0 (p.relax z) (by omega)
  have bound : 27 ≤ c := by omega
  clear z
  by_cases z : c ≤ 27
  · exact mid27at113to434plus0 (p.relax z) (by omega)
  have bound : 28 ≤ c := by omega
  clear z
  by_cases z : c ≤ 28
  · exact mid28at120to434plus0 (p.relax z) (by omega)
  have bound : 29 ≤ c := by omega
  clear z
  by_cases z : c ≤ 29
  · exact mid29at128to434plus0 (p.relax z) (by omega)
  have bound : 30 ≤ c := by omega
  clear z
  by_cases z : c ≤ 30
  · exact mid30at136to434plus0 (p.relax z) (by omega)
  have bound : 31 ≤ c := by omega
  clear z
  by_cases z : c ≤ 31
  · exact mid31at143to434plus0 (p.relax z) (by omega)
  have bound : 32 ≤ c := by omega
  clear z
  by_cases z : c ≤ 32
  · exact mid32at151to434plus0 (p.relax z) (by omega)
  have bound : 33 ≤ c := by omega
  clear z
  by_cases z : c ≤ 33
  · exact mid33at159to434plus0 (p.relax z) (by omega)
  have bound : 34 ≤ c := by omega
  clear z
  by_cases z : c ≤ 34
  · exact mid34at166to434plus0 (p.relax z) (by omega)
  have bound : 35 ≤ c := by omega
  clear z
  by_cases z : c ≤ 35
  · exact mid35at174to434plus0 (p.relax z) (by omega)
  have bound : 36 ≤ c := by omega
  clear z
  by_cases z : c ≤ 36
  · by_cases eq : k = 13
    · have h : c = 36 := by omega
      subst c k
      exact mid36at182to434plus26 full (by omega)
    exact mid36at222to434plus0 (p.relax z) (by omega)
  have bound : 37 ≤ c := by omega
  clear z
  by_cases z : c ≤ 37
  · exact mid37at232to434plus0 (p.relax z) (by omega)
  have bound : 38 ≤ c := by omega
  clear z
  by_cases z : c ≤ 38
  · exact mid38at242to434plus0 (p.relax z) (by omega)
  have bound : 39 ≤ c := by omega
  clear z
  by_cases hk : k = 14
  · subst k
    by_cases z : c = 39
    · subst c
      exact mid39at252to434plus28 full (by omega)
    have bound : 40 ≤ c := by omega
    clear z
    omega
  by_cases hk : k = 15
  · subst k
    by_cases z : c = 39
    · subst c
      exact mid39at252to434plus30 full (by omega)
    have bound : 40 ≤ c := by omega
    clear z
    by_cases z : c = 40
    · subst c
      exact mid40at262to434plus30 full (by omega)
    have bound : 41 ≤ c := by omega
    clear z
    by_cases z : c = 41
    · subst c
      exact mid41at272to434plus31 full (by omega)
    have bound : 42 ≤ c := by omega
    clear z
    by_cases z : c = 42
    · subst c
      exact mid42at282to434plus30 full (by omega)
    have bound : 43 ≤ c := by omega
    clear z
    omega
  by_cases hk : k = 16
  · subst k
    by_cases z : c = 39
    · subst c
      exact mid39at267to434plus32 full (by omega)
    have bound : 40 ≤ c := by omega
    clear z
    by_cases z : c = 40
    · subst c
      exact mid40at278to434plus32 full (by omega)
    have bound : 41 ≤ c := by omega
    clear z
    by_cases z : c = 41
    · subst c
      exact mid41at289to434plus32 full (by omega)
    have bound : 42 ≤ c := by omega
    clear z
    by_cases z : c = 42
    · subst c
      exact mid42at299to434plus32 full (by omega)
    have bound : 43 ≤ c := by omega
    clear z
    by_cases z : c = 43
    · subst c
      exact mid43at310to434plus32 full (by omega)
    have bound : 44 ≤ c := by omega
    clear z
    by_cases z : c = 44
    · subst c
      exact mid44at321to434plus32 full (by omega)
    have bound : 45 ≤ c := by omega
    clear z
    by_cases z : c = 45
    · subst c
      exact mid45at331to434plus32 full (by omega)
    have bound : 46 ≤ c := by omega
    clear z
    omega
  by_cases z : c ≤ 39
  · exact mid39at290to434plus0 (p.relax z) (by omega)
  have bound : 40 ≤ c := by omega
  clear z
  by_cases z : c ≤ 40
  · exact mid40at302to434plus0 (p.relax z) (by omega)
  have bound : 41 ≤ c := by omega
  clear z
  by_cases z : c ≤ 41
  · exact mid41at314to434plus0 (p.relax z) (by omega)
  have bound : 42 ≤ c := by omega
  clear z
  by_cases z : c ≤ 42
  · exact mid42at327to434plus0 (p.relax z) (by omega)
  have bound : 43 ≤ c := by omega
  clear z
  by_cases z : c ≤ 43
  · exact mid43at339to434plus0 (p.relax z) (by omega)
  have bound : 44 ≤ c := by omega
  clear z
  by_cases z : c ≤ 44
  · exact mid44at351to434plus0 (p.relax z) (by omega)
  have bound : 45 ≤ c := by omega
  clear z
  by_cases z : c ≤ 45
  · exact mid45at363to434plus0 (p.relax z) (by omega)
  have bound : 46 ≤ c := by omega
  clear z
  by_cases z : c ≤ 46
  · exact mid46at376to434plus0 (p.relax z) (by omega)
  have bound : 47 ≤ c := by omega
  clear z
  by_cases z : c ≤ 47
  · exact mid47at388to434plus0 (p.relax z) (by omega)
  have bound : 48 ≤ c := by omega
  clear z
  by_cases z : c ≤ 48
  · exact mid48at400to434plus0 (p.relax z) (by omega)
  have bound : 49 ≤ c := by omega
  clear z
  by_cases z : c ≤ 49
  · exact mid49at412to434plus0 (p.relax z) (by omega)
  have bound : 50 ≤ c := by omega
  clear z
  by_cases z : c ≤ 50
  · exact mid50at425to434plus0 (p.relax z) (by omega)
  have bound : 51 ≤ c := by omega
  clear z
  omega
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 3500 in
lemma midMedium {t c k : ℕ} (size : MidSize t c k) (cap : c ≤ 3*k-3)
    (lo : 12 ≤ k) (hi : k ≤ 18) (full : MidPlus t c k) : 1551 ≤ t := by
  exact mid51at435to1550plus0 (MidBlock.relax full (by omega)) (midShort size cap lo hi full)
end Alpine

-- MidData
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
lemma midParity {V : Type} [Fintype V] {G : SimpleGraph V}
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (A : Finset V) :
    boundary G A % 2 = A.card % 2 := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A.Nonempty
    · obtain ⟨x,hx⟩ := h
      have := ih _ (erase_ssubset hx)
      have := boundary_eq reg A
      have := boundary_eq reg (A.erase x)
      have := card_erase_add_one hx
      have := erase_darts G hx
      omega
    rw [not_nonempty_iff_eq_empty.mp h]
    simp [boundary]
variable {n k d f p r c e v : ℕ} {G : SimpleGraph (Fin n)}
    {A B D R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma midShrink (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ad : A ⊆ D) (dr : D ⊆ R) :
    let a := (A \ depths G R 1).card
    let g := ((A ∩ depths G R 1) \ depths G R 2).card
    a ≤ cross G A Dᶜ ∧ g ≤ boundary G A+a := by
  intro a g
  have cmp := erosion reg (ad.trans dr) 0 (le_refl (cross G A Rᶜ)) (le_refl _)
  have card : a + (A ∩ depths G R 1).card = A.card := card_sdiff_add_card_inter _ _
  have sub : A ∩ depths G R 1 ⊆ A := inter_subset_left
  have depth : g ≤ marks G (inner G R) (A ∩ depths G R 1) := by
    refine card_le_card fun x hx => ?_
    obtain ⟨m,z⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨m,fun eq => z (mem_filter.mpr ⟨(mem_inter.mp m).2,eq⟩)⟩
  have own : marks G (inner G R) (A ∩ depths G R 1) ≤ boundary G (A ∩ depths G R 1) :=
    (mark_sub reg (show A ∩ depths G R 1 ⊆ inner G R from inter_subset_right) _).trans
      (outside_count reg _)
  have := relativeStrip reg (ad.trans dr) 1
  have : cross G A Rᶜ ≤ cross G A Dᶜ := crossSub G Subset.rfl (compl_le_compl dr)
  change A.card ≤ (A ∩ depths G R 1).card + 1*_ + 0*_ at cmp
  omega
lemma midSame (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ B) (deep : B ⊆ A ∪ depths G R 2) :
    B \ depths G R 1 = A \ depths G R 1 ∧
    (B ∩ depths G R 1) \ depths G R 2 = (A ∩ depths G R 1) \ depths G R 2 := by
  constructor
  · apply Subset.antisymm _ (sdiff_subset_sdiff sub Subset.rfl)
    intro x h
    obtain ⟨m,z⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨(mem_union.mp (deep m)).resolve_right
      (fun a => z (depth_mono reg R (by decide : 1 ≤ 2) a)),z⟩
  apply Subset.antisymm _ (sdiff_subset_sdiff (inter_subset_inter sub Subset.rfl) Subset.rfl)
  intro x h
  obtain ⟨m,z⟩ := mem_sdiff.mp h
  obtain ⟨a,b⟩ := mem_inter.mp m
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_union.mp (deep a)).resolve_right z,b⟩,z⟩
theorem midAugment (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (deep : S ⊆ depths G D 3) (anc : Anchored G S k) (b : Shore G col D S T i k d) :
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let p := cross G R (D ∩ T)
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    (A ∪ S).card = A.card + 2*k ∧
    boundary G (A ∪ S) + 2*r ≤ boundary G A + 2*k ∧
    ∃ B, A ∪ S ⊆ B ∧ B ⊆ A ∪ depths G D 2 ∧ B.card + 2*r = A.card + 2*k + p ∧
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
  have jd : J ⊆ depths G D 2 := by
    intro x hx
    obtain ⟨_,_,u,m,edge⟩ := root_mem (rq (jr hx))
    exact depthStep reg (deep m) edge.symm
  have sd := deep.trans (depth_mono reg D (by decide : 2 ≤ 3))
  refine ⟨size,cut,(A ∪ S) ∪ J,subset_union_left,union_subset
    (union_subset_union Subset.rfl sd) (jd.trans subset_union_right),?_,?_⟩
  · rw [card_union_of_disjoint off]
    omega
  · have := boundary_eq reg J
    have := joinCut16 reg off
    omega
end Alpine
end

-- MidTop
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r e v : ℕ} {G : SimpleGraph (Fin n)}
    {A B D R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 1300000 in
lemma midHigh (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7)
    (ad : A ⊆ D) (dr : D ⊆ R) (ok : ok16 col R)
    (size : 1551 ≤ A.card) (sm : A.card < 1707)
    (cap : c ≤ 51) (cut : boundary G A ≤ c + cross G A Dᶜ)
    (low : credit16 G R A + 5*cross G A Dᶜ < 5*c) : False := by
  let C := c+cross G A Dᶜ
  let p := (A \ depths G R 1).card
  let g := ((A ∩ depths G R 1) \ depths G R 2).card
  have ar := ad.trans dr
  have rank := ok.2.2
  have delta : 2*p+g+5*cross G A Dᶜ < 5*c := by
    rwa [credit16_count G ar] at low
  obtain ⟨le,gm⟩ : p ≤ cross G A Dᶜ ∧ g ≤ boundary G A + p := midShrink reg ad dr
  by_cases large : 60 ≤ C
  · have := thirdLayer reg ar
    have := relativeStrip reg ar 3
    have room := layerRoom col reg no ar (by omega : 11 < rank16 col R)
      (v:=1171) (h:=1706) (cap:=440) (budget:=1807)
      [1222,1328,1589,4320] (by decide)
    rw [show level 11=3 by decide] at room
    unfold C at large
    have := room (by omega) (by omega) (by omega)
    omega
  have failure := genuine9 (A:=A) col reg no (by omega : 10 ≤ rank16 col R) ar cut
    (Eq.refl p) (le_refl g)
  unfold C at large
  apply failure
  by_cases q : c+cross G A Dᶜ+p ≤ 79
  · exact midRangeSound (l:=1527) (u:=1706) (Q:=79) (g:=79) (z:=0)
      (by decide) (by omega) (by omega) q (by omega)
  exact midRangeSound (l:=1527) (u:=1685) (Q:=83) (g:=83) (z:=0)
    (by decide) (by omega) (by omega) (by omega) (by omega)
set_option maxHeartbeats 1300000 in
lemma midBundle (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7)
    (ad : A ⊆ D) (dr : D ⊆ R) (ok : ok16 col R)
    (pos : 0 < A.card) (cut : boundary G A ≤ c + cross G A Dᶜ)
    (low : credit16 G R A + 5*cross G A Dᶜ < 5*c)
    (inc : A ⊆ B) (deep : B ⊆ A ∪ depths G D 2)
    (bcut : boundary G B ≤ boundary G A + (3*k-3-c))
    (bl : A.card+(if k=15 ∧ c=41 then 31 else 2*k) ≤ B.card)
    (bu : B.card ≤ A.card+(2*k+(3*k-3-c))) : MidPlus A.card c k := by
  let C := c+cross G A Dᶜ
  let p := (A \ depths G R 1).card
  let g := ((A ∩ depths G R 1) \ depths G R 2).card
  have ar := ad.trans dr
  have rank := ok.2.2
  have delta : 2*p+g+5*cross G A Dᶜ < 5*c := by
    rwa [credit16_count G ar] at low
  obtain ⟨le,gm⟩ : p ≤ cross G A Dᶜ ∧ g ≤ boundary G A + p := midShrink reg ad dr
  have lifted := deep.trans (union_subset_union Subset.rfl (depthLarger reg dr 2))
  have br : B ⊆ R := lifted.trans (union_subset ar (depth_bounds reg R 2).1)
  have := card_le_card inc
  obtain ⟨ea,ga⟩ := midSame reg inc lifted
  refine ⟨C,p,g,boundary G A,B.card-A.card,by unfold C;omega,by unfold C;omega,
    by unfold C;omega,by unfold C;omega,cut,midParity reg A,?_,?_,by omega,by omega,?_⟩
  · intro x y den small cp
    apply moore col reg pos den (by rw [mul_comm _ x]; exact Nat.mul_le_mul small cp)
    exact no A
  · intro X h
    exact genuine9 col reg no (by omega : 10 ≤ rank16 col R) ar (cut.trans h)
      (Eq.refl p) (le_refl g)
  intro X h
  rw [Nat.add_sub_of_le this]
  exact genuine9 col reg no (by omega : 10 ≤ rank16 col R) br
    (show boundary G B ≤ X by unfold C at h;omega) (congrArg Finset.card ea) (congrArg Finset.card ga).le
set_option maxHeartbeats 1300000 in
lemma midFinish (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7)
    (lo : 12 ≤ k) (hi : k ≤ 18)
    (anc : Anchored G S k) (shore : Shore G col D S T i k d)
    (deep : S ⊆ depths G D 3)
    (eqA : A = core18 G col i D S T)
    (eqp : p = cross G (localRoots G col i D S) (D ∩ T))
    (eqr : r = (doubleRoot G (localRoots G col i D S) (middle G col i D S T)).card)
    (data : Data G D A k d F p r c) (full : p = 3*(k-d)+F)
    (dr : D ⊆ R) (ok : ok16 col R)
    (sm : A.card < 1707)
    (low : credit16 G R A + 5*cross G A Dᶜ < 5*cross G A (D \ A))
    (size : MidSize A.card c k) : False := by
  have cut := data.cut
  unfold inward at cut
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at cut
  have cap := data.small
  have ad := data.subset
  have cost : boundary G A ≤ c+cross G A Dᶜ := by rw [splitOuter16 G ad];omega
  have gap : credit16 G R A+5*cross G A Dᶜ < 5*c := by omega
  obtain ⟨_,_,B,inc,lifted,order,bc⟩ := midAugment reg deep anc shore
  rw [← eqA,← eqp,← eqr] at order
  rw [← eqA,← eqp] at bc
  rw [← eqA] at inc lifted
  have plus : MidPlus A.card c k := by
    apply midBundle reg no ad dr ok data.pos cost gap (subset_union_left.trans inc) lifted
    all_goals
      have := data.eq
      have := data.roots
      have := data.cap
      have := data.far
      have := shore.surplus
      try split_ifs
      all_goals omega
  exact midHigh reg no ad dr ok (midMedium size cap lo hi plus) sm (by omega) cost gap
end Alpine
end

-- HighBranch
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p : List (Fin n)} {v : Fin n}
structure Branch16 (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D S T : Finset (Fin n)) (i : Fin 2) (k d : ℕ) [NeZero (2*k)]
    (f : Fin (2*k) ↪ Fin n) : Prop where
  reg : ∀ x, (G.neighborSet x).ncard = 3
  sel : HighChoice G col D S k
  anchor : Anchored G S k
  bank : Shore G col D S T i k d
  image : S = univ.image f
  cyc : ∀ a, G.Adj (f a) (f (a+1))
variable (b : Branch16 G col D S T i k d f)
include b
lemma Branch16.mem (a) : f a ∈ S := b.image ▸ mem_image_of_mem f (mem_univ _)
lemma Branch16.out (a) : f a ∉ T := fun m => disjoint_left.mp b.bank.off m (b.mem a)
lemma Branch16.sub : roots G col i S ⊆ T := b.bank.contains
lemma Branch16.source (m : v ∈ roots G col i S) : ∃ a, G.Adj (f a) v := by
  obtain ⟨_,_,u,us,e⟩ := root_mem m
  rw [b.image] at us
  obtain ⟨a,_,rfl⟩ := mem_image.mp us
  exact ⟨a,e.symm⟩
lemma Branch16.word {h : ℕ} (m : p ∈ walks G col S T i h) :
    0 < steps p ∧ steps p ≤ h ∧ ∃ a y, y ∈ roots G col i S ∧ G.Adj (f a) y ∧
      p ∈ routes G T (steps p) (f a) y := by
  obtain ⟨pos,le,y,hy,r⟩ := poolInfo b.sub m
  obtain ⟨a,e⟩ := b.source hy
  refine ⟨pos,le,a,y,hy,e,?_⟩
  generalize steps p = j at r pos ⊢
  cases j with
  | zero => omega
  | succ j => exact useSpoke (b.out a) r
variable [Nonempty (Fin n)]
end Alpine.High
end

-- HighGather
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p : List (Fin n)} {v : Fin n}
variable [Nonempty (Fin n)] {U : Finset (List (Fin n))}
    (b : Branch16 G col D S T i k d f)
include b
lemma Branch16.gather {h : ℕ} (sub : U ⊆ walks G col S T i h)
    (endp : ∀ p ∈ U, tip p = v) :
    ∃ a : Arrivals G T f col (↥U) h, ∀ w : ↥U,
      a.word w = w.val ∧ col (a.root w) = i ∧
      a.word w ∈ routes G T (steps w.val) (f (a.pos w)) (a.root w) := by
  have data (w : ↥U) := (b.word (sub w.property)).2.2
  choose pos root m e path using data
  have len (w : ↥U) := (b.word (sub w.property)).2.1
  have last (w : ↥U) : w.val.getLast? = some v :=
    (tipSpec (path w)).trans (congrArg some (endp _ w.property))
  let a : Arrivals G T f col (↥U) h :=
    ⟨pos,root,fun w => w.val,b.cyc,b.out,fun w => b.sub (m w),e,
     fun u w => (root_mem (m u)).2.1.trans (root_mem (m w)).2.1.symm,
     fun w => toBall (path w) (len w),fun u w => (last u).trans (last w).symm,
     fun _ _ _ eq => Subtype.ext eq⟩
  exact ⟨a,fun w => ⟨rfl,(root_mem (m w)).2.1,path w⟩⟩
end Alpine.High
end

-- HighWeight
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
theorem weightedTally (N F W P : ℕ → ℕ) {H : ℕ}
    (step : ∀ j, N (j+1) + F j = 2*N j)
    (zero : P H = 0) (rec : ∀ j < H, P j = W (j+1) + 2*P (j+1)) :
    N 0 * P 0 = (∑ j ∈ range H, N j * W (j+1)) +
      ∑ j ∈ range H, F j * P (j+1) := by
  have partialSum (h : ℕ) (le : h ≤ H) :
      N 0 * P 0 = (∑ j ∈ range h, N j * W (j+1)) +
        (∑ j ∈ range h, F j * P (j+1)) + N h * P h := by
    induction h with
    | zero => simp
    | succ h ih =>
      have localEq : N h * P h = N h * W (h+1) +
          (N (h+1) + F h) * P (h+1) := by
        rw [rec h le,step,mul_add,mul_comm 2 (N h),mul_assoc]
      rw [ih (by omega),localEq,sum_range_succ,sum_range_succ,add_mul]
      omega
  simpa only [zero,mul_zero,add_zero] using partialSum H le_rfl
theorem weightedBudget {V : Type} [Nonempty V] [Fintype V] {G : SimpleGraph V}
    {R T : Finset V} {H : ℕ} (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : R ⊆ T)
    (W P : ℕ → ℕ) (zero : P H = 0) (rec : ∀ j < H, P j = W (j+1) + 2*P (j+1)) :
    cross G R T * P 0 = (∑ p ∈ pool G R T H, W (steps p)) +
      ∑ p ∈ pool G R T H, escapes G T p * P (steps p) := by
  have e := weightedTally (fun j => (stage G R T j).card)
    (fun j => ∑ p ∈ stage G R T j, escapes G T p) W P (stageDouble reg sub) zero rec
  rw [← startCount,e,sumPool G sub,sumPool G sub]
  congr 1
  · apply sum_congr rfl
    intro j _
    symm
    exact sum_const_nat fun p hp => by rw [(stageInfo sub hp).1]
  · apply sum_congr rfl
    intro j _
    rw [sum_mul]
    exact sum_congr rfl fun p hp => by rw [(stageInfo sub hp).1]
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} [Nonempty (Fin n)]
def payload (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (S T : Finset (Fin n)) (i : Fin 2) (H : ℕ) (x : Fin n) (W : ℕ → ℕ) :=
  ∑ p ∈ (walks G col S T i H).filter (fun p => tip p = x), W (steps p)
variable (b : Branch16 G col D S T i k d f)
include b
theorem Branch16.weightedBound {H L : ℕ} (W P : ℕ → ℕ)
    (zero : P H = 0) (rec : ∀ j < H, P j = W (j+1) + 2*P (j+1))
    (inside : ∀ p ∈ walks G col S T i H, tip p ∈ middle G col i D S T)
    (loss : ∀ x ∈ middle G col i D S T, col x = i → payload G col S T i H x P ≤ L) :
    cross G (roots G col i S) T * P 0 ≤
      (∑ x ∈ middle G col i D S T, payload G col S T i H x W) +
        L * farLinks G col i S T := by
  let A := middle G col i D S T
  let F (x) := (nbr G Tᶜ x).card
  have sub : A ⊆ T \ roots G col i S := by
    intro x hx
    obtain ⟨m,e⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_inter.mp m).2,e⟩
  have amount : (∑ x ∈ A, F x) ≤ farLinks G col i S T := sum_le_sum_of_subset sub
  rw [weightedBudget b.reg b.sub W P zero rec]
  apply Nat.add_le_add
  · exact (sum_fiberwise_of_maps_to inside (fun p => W (steps p))).symm.le
  refine le_trans ?_ (Nat.mul_le_mul_left L amount)
  have split := sum_fiberwise_of_maps_to inside (fun p => escapes G T p * P (steps p))
  change (∑ p ∈ walks G col S T i H, escapes G T p * P (steps p)) ≤ L * ∑ x ∈ A, F x
  rw [← split,mul_sum]
  apply sum_le_sum
  intro x hx
  have eq : 3 - (nbr G T x).card = F x := by
    have := degreeSplit b.reg T x
    unfold F
    omega
  have factor : (∑ p ∈ (walks G col S T i H).filter (fun p => tip p = x),
      escapes G T p * P (steps p)) = F x * payload G col S T i H x P := by
    rw [payload,mul_sum]
    exact sum_congr rfl fun p hp => by rw [escapes,(mem_filter.mp hp).2,eq]
  rw [factor,mul_comm L]
  by_cases z : F x = 0
  · simp [z]
  have color : col x = i := by
    by_contra ne
    obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
    obtain ⟨out,e⟩ := mem_filter.mp hy
    exact mem_compl.mp out (b.bank.closed x (mem_sdiff.mp (sub hx)).1 ne y e)
  exact Nat.mul_le_mul_left _ (loss x hx color)
theorem Branch16.weighted {H B L : ℕ} (W P : ℕ → ℕ)
    (zero : P H = 0) (rec : ∀ j < H, P j = W (j+1) + 2*P (j+1))
    (inside : ∀ p ∈ walks G col S T i H, tip p ∈ middle G col i D S T)
    (cap : ∀ x ∈ middle G col i D S T, payload G col S T i H x W ≤ B)
    (loss : ∀ x ∈ middle G col i D S T, col x = i → payload G col S T i H x P ≤ L) :
    cross G (roots G col i S) T * P 0 ≤
      B * (middle G col i D S T).card + L * farLinks G col i S T := by
  refine (b.weightedBound W P zero rec inside loss).trans (Nat.add_le_add_right ?_ _)
  rw [mul_comm]
  exact sum_le_card_nsmul _ _ _ cap
end Alpine.High
end

-- HighVar
namespace Alpine.High
theorem variable16 {m : ℕ} [NeZero m] {U : Type} [Fintype U]
    (a : U → Fin m) (w : U → ℕ) (bound : ∀ i, w i ≤ m)
    (gap : ∀ i j, i ≠ j → w i ≤ (a j - a i).val) : (∑ i, w i) ≤ m := by
  let ix (i : U) (t : Fin (w i)) : Fin m := ⟨t.val,t.isLt.trans_le (bound i)⟩
  let addr (u : Σ i, Fin (w i)) := a u.1 + ix u.1 u.2
  have cmp (i j : U) (t : Fin (w i)) (s : Fin (w j))
      (eq : a i + ix i t = a j + ix j s) (le : s.val ≤ t.val) : i = j := by
    by_contra ne
    have e : a j - a i = ix i t - ix j s := by
      rw [sub_eq_sub_iff_add_eq_add,← eq,add_comm]
    have := gap i j ne
    rw [e,Fin.sub_val_of_le (show ix j s ≤ ix i t from le)] at this
    change w i ≤ t.val-s.val at this
    omega
  have inj : Function.Injective addr := by
    rintro ⟨i,t⟩ ⟨j,s⟩ eq
    change a i + ix i t = a j + ix j s at eq
    have e : i = j := (le_total s.val t.val).elim (cmp i j t s eq)
      (fun l => (cmp j i s t eq.symm l).symm)
    subst j
    have h : ix i t = ix i s := add_left_cancel eq
    have : t = s := Fin.ext (congrArg (@Fin.val m) h)
    subst s
    rfl
  simpa using Fintype.card_le_of_injective addr inj
open Grove
theorem pack16 {k : ℕ} [NeZero (2*k)] {U : Type} [Fintype U]
    (a : U → Fin (2*k)) (w : U → ℕ) (bound : ∀ i, 0 < w i ∧ w i ≤ k)
    (gap : ∀ i j, i ≠ j → w i+w j ≤ (a j - a i).val) : (∑ i, w i) ≤ k := by
  let r (i) : Fin (2*k) := ⟨w i,by have := bound i;omega⟩
  let b (i) := a i - r i
  have work (i j) (ne : i ≠ j) : 2*w i ≤ (b j-b i).val := by
    have ij := gap i j ne
    have ji := gap j i ne.symm
    have p : a i ≠ a j := by
      intro e
      rw [e,sub_self,Fin.val_zero] at ij
      have := bound i; omega
    have := bound j
    have := gaps _ _ p
    have E : b j-b i = (a j-a i-r j)+r i := by
      simp only [b,sub_eq_add_neg,neg_add,neg_neg,add_assoc,add_comm,add_left_comm]
    have L : r j ≤ a j-a i := show w j ≤ (a j-a i).val by omega
    have R : (a j-a i-r j).val + (r i).val < 2*k := by
      rw [Fin.sub_val_of_le L]
      change (a j-a i).val - w j + w i < _
      omega
    rw [E,Fin.val_add,Nat.mod_eq_of_lt R,Fin.sub_val_of_le L]
    change 2*w i ≤ (a j-a i).val - w j + w i
    omega
  have h := variable16 b (fun i => 2*w i) (fun i => show 2*w i ≤ _ from by have := bound i;omega) work
  rw [← Finset.mul_sum] at h
  omega
end Alpine.High

-- HighRadius
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
def capOK (k z c : ℕ) :=
  c < k ∧ (level c+z+1 ≤ level k ∨
    c ≤ 9 ∧ 3 ≤ level k ∧ z+1 ≤ level k ∨
    c ≤ 11 ∧ 5 ≤ level k ∧ z+2 ≤ level k ∨
    c ≤ 13 ∧ 8 ≤ level k ∧ z+4 ≤ level k ∨
    c ≤ 15 ∧ 9 ≤ level k ∧ z+5 ≤ level k)
instance (k z c : ℕ) : Decidable (capOK k z c) := by unfold capOK;infer_instance
variable {n k i j c z : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {x y : Fin n} {p q : List (Fin n)} {col : G.Coloring (Fin 2)}
theorem capGap (h : Meeting G T f a b x y p q i j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sel : HighChoice G col D S k)
    (mem : ∀ r, f r ∈ S) (par : i+j=2*z) (ok : capOK k z c) :
    2*c ≤ (b-a).val+i+j := by
  obtain ⟨less,t|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩|⟨u,v,w⟩⟩ := ok
  · have forest : clear G (depths G D (level c)) c := by
      apply forest_of_no_ring col
      intro m bound cyc
      have := rankRegular col reg sel.no bound cyc
      rw [sel.rank] at this
      omega
    have X := depthStep reg (depth_mono reg D t (sel.deep (mem a))) h.first
    have Y := depthStep reg (depth_mono reg D t (sel.deep (mem b))) h.second
    have ps := nearMeeting reg h.route₁ h.route₂ h.eq X Y (by omega)
    have qs := nearMeeting reg h.route₂ h.route₁ h.eq.symm Y X (by omega)
    have sub (u) : f u ∈ depths G D (level c) :=
      depth_mono reg D (by omega : level c ≤ level k) (sel.deep (mem u))
    have := arcBound h.cyc h.diff h.dis h.left h.right h.first h.second h.route₁ h.route₂ h.eq
      forest sub ps qs
    omega
  · apply centeredGap h reg sel mem 0 c less (by omega) (by omega)
    intro l lo hi t
    simp only [bandDepth,Bool.false_eq_true,if_false]
    split_ifs <;> omega
  · apply centeredGap h reg sel mem 1 c less (by omega) (by omega)
    intro l lo hi t
    simp only [bandDepth,Bool.false_eq_true,if_false]
    split_ifs <;> omega
  · apply centeredGap h reg sel mem 3 c less (by omega) (by omega)
    intro l lo hi t
    simp only [bandDepth,Bool.false_eq_true,if_false]
    split_ifs <;> omega
  apply centeredGap h reg sel mem 4 c less (by omega) (by omega)
  intro l lo hi t
  simp only [bandDepth,Bool.false_eq_true,if_false]
  split_ifs <;> omega
end Alpine.High
end

-- HighEngine
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
def live (k H : ℕ) (C : ℕ → ℕ) :=
  H+1 ≤ level k ∧ (H ≤ 7 ∨ (H < k ∧ level H+H+1 ≤ level k)) ∧
  ∀ z : Fin (H+1), capOK k z.val (C z.val) ∧ (2*z.val ≤ H → k+2*z.val < 2*C z.val)
instance (k H : ℕ) (C : ℕ → ℕ) : Decidable (live k H C) := by unfold live;infer_instance
def fitsRadius (k H : ℕ) (C R : ℕ → ℕ) :=
  ∀ u : Fin H, let i := u.val+1
    0 < R i ∧ R i ≤ k ∧ ∀ v : Fin H, let j := v.val+1
      (i+j)%2 = 0 → let B := 2*C ((i+j)/2)
        B ≤ k+i+j → R i+R j+i+j ≤ B
instance (k H : ℕ) (C R : ℕ → ℕ) : Decidable (fitsRadius k H C R) := by
  unfold fitsRadius;infer_instance
variable {n k H i j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {x y : Fin n} {p q : List (Fin n)} {col : G.Coloring (Fin 2)} {C R : ℕ → ℕ}
omit [NeZero (2*k)] in
theorem uniqueShort (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sel : HighChoice G col D S k) (run : live k H C)
    (sx : x ∈ S) (e : G.Adj x y)
    (hp : p ∈ ball G T H x y) (hq : q ∈ ball G T H x y)
    (eq : p.getLast? = q.getLast?) : p = q := by
  rcases run.2.1 with lo|⟨lt,room⟩
  · exact same (forest_of_no_ring col (sel.no univ)) (mem_univ _) e
      (globalBall hp lo) (globalBall hq lo) eq
  have forest : clear G (depths G D (level H)) H := by
    apply forest_of_no_ring col
    intro m bound cyc
    have := rankRegular col reg sel.no bound cyc
    rw [sel.rank] at this
    omega
  have ys := depthStep reg (depth_mono reg D room (sel.deep sx)) e
  have within {w} (hw : w ∈ ball G T H x y) :
      w ∈ ball G (depths G D (level H)) H x y := by
    obtain ⟨i,hi,t⟩ := extract hw
    have m := depth_mono reg D (Nat.add_le_add_left hi (level H)) ys
    exact toBall (walkWithin reg m t).2 hi
  exact same forest (depth_mono reg D (Nat.le_add_right _ _) ys) e (within hp) (within hq) eq
theorem okGap (h : Meeting G T f a b x y p q i j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sel : HighChoice G col D S k)
    (mem : ∀ r, f r ∈ S) (color : col x = col y)
    (run : live k H C) (le : i+j ≤ 2*H) :
    (i+j)%2=0 ∧ H < i+j ∧ 2*C ((i+j)/2) ≤ k+i+j ∧
    2*C ((i+j)/2) ≤ (b-a).val+i+j := by
  obtain ⟨u,e⟩ := h.parity col color
  obtain ⟨ok,small⟩ := run.2.2 ⟨(i+j)/2,by omega⟩
  dsimp only at ok small
  have L := capGap h reg sel mem (by omega) ok
  have R := capGap h.swap reg sel mem (by omega) ok
  have := gaps _ _ h.diff
  exact ⟨by omega,by omega,by omega,L⟩
end Alpine.High
end

-- HighPack
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k H d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p : List (Fin n)} {v : Fin n} {C R : ℕ → ℕ}
    [Nonempty (Fin n)] {U : Finset (List (Fin n))}
    (b : Branch16 G col D S T i k d f)
include b
lemma Branch16.positiveShort (run : live k H C) (m : p ∈ walks G col S T i H) :
    tip p ∈ middle G col i D S T := by
  obtain ⟨pos,le,a,y,hy,e,r⟩ := b.word m
  have t := tipSpec r
  have insideP := tipMem t
  have room := run.1
  have ys : y ∈ depths G D (0+steps p) := depthStep b.reg
    (depth_mono b.reg D (by omega : 0+steps p+1 ≤ level k) (b.sel.deep (b.mem a))) e
  have sub := (walkWithin b.reg ys r).1
  refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub insideP,(shape r (b.sub hy)).2 insideP⟩,?_⟩
  intro second
  obtain ⟨u,g⟩ := b.source second
  have z : [tip p] ∈ routes G T 0 (f u) (tip p) := mem_singleton_self _
  by_cases same : a = u
  · subst u
    have h := b.mem a
    have eq := b.anchor.indep e g (fun h' => disjoint_left.mp b.bank.off (b.sub hy) (h'.mp h))
      (fun h' => disjoint_left.mp b.bank.off (b.sub second) (h'.mp h))
    have z' : [tip p] ∈ routes G T 0 (f a) y := by rw [eq];exact z
    have win := uniqueShort b.reg b.sel run h e (toBall r le) (toBall z' (Nat.zero_le _)) t
    have l := congrArg List.length win
    simp [steps,l] at pos
  have h : Meeting G T f a u y (tip p) p [tip p] (steps p) 0 :=
    ⟨b.cyc,same,b.out,b.sub hy,b.sub second,e,g,r,z,t⟩
  have := (okGap h b.reg b.sel b.mem
    ((root_mem hy).2.1.trans (root_mem second).2.1.symm) run (by omega)).2.1
  omega
lemma Branch16.packRadius (run : live k H C) (fit : fitsRadius k H C R)
    (sub : U ⊆ walks G col S T i H) (endp : ∀ p ∈ U, tip p = v) :
    (∑ p ∈ U, R (steps p)) ≤ k := by
  obtain ⟨a,spec⟩ := b.gather sub endp
  have inj : Function.Injective a.pos := by
    intro u v eq
    have x := b.mem (a.pos u)
    have y := Finset.disjoint_left.mp b.bank.off (a.mem u)
    have z := Finset.disjoint_left.mp b.bank.off (a.mem v)
    have B := a.spoke v
    have q := a.route v
    rw [← eq] at B q
    have same := b.anchor.indep (a.spoke u) B (fun e => y (e.mp x)) (fun e => z (e.mp x))
    rw [← same] at q
    exact a.distinct u v eq (uniqueShort b.reg b.sel run x (a.spoke u) (a.route u) q (a.ends u v))
  let L (w : ↥U) := steps w.val
  have len (w : ↥U) : 0 < L w ∧ L w ≤ H :=
    ⟨(b.word (sub w.property)).1,(b.word (sub w.property)).2.1⟩
  have facts (w : ↥U) := fit ⟨L w-1,by have := len w;omega⟩
  have gap (u w : ↥U) (ne : u ≠ w) : R (L u)+R (L w) ≤ (a.pos w-a.pos u).val := by
    have h : Meeting G T f (a.pos u) (a.pos w) (a.root u) (a.root w)
        (a.word u) (a.word w) (L u) (L w) :=
      ⟨a.cyc,inj.ne ne,a.dis,a.mem u,a.mem w,a.spoke u,a.spoke w,
        (spec u).2.2,(spec w).2.2,a.ends u w⟩
    have lu := len u
    have lw := len w
    have ok := (facts u).2.2 ⟨L w-1,by omega⟩
    simp only [Nat.sub_add_cancel lu.1,Nat.sub_add_cancel lw.1] at ok
    obtain ⟨par,_,a1,a2⟩ := okGap h b.reg b.sel b.mem (a.color u w) run (by omega)
    have := ok par a1
    omega
  rw [← sum_coe_sort U (fun p => R (steps p))]
  refine pack16 a.pos (fun w => R (L w)) ?_ gap
  intro w
  have ok := facts w
  simp only [Nat.sub_add_cancel (len w).1] at ok
  exact ⟨ok.1,ok.2.1⟩
end Alpine.High
end

-- HighPay
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
def pays (k H : ℕ) (C R W : ℕ → ℕ) (B : ℕ) (evenOnly : Bool) :=
  fitsRadius k H C R ∧ ∀ u : Fin H, let j := u.val+1
    (evenOnly = true → j%2 = 0) → W j * k < (B+1) * R j
instance (k H : ℕ) (C R W : ℕ → ℕ) (B : ℕ) (evenOnly : Bool) :
    Decidable (pays k H C R W B evenOnly) := by unfold pays;infer_instance
def recurrence (H : ℕ) (W P : ℕ → ℕ) := P H = 0 ∧
  ∀ t : Fin H, P t.val = W (t.val+1) + 2*P (t.val+1)
instance (H : ℕ) (W P : ℕ → ℕ) : Decidable (recurrence H W P) := by
  unfold recurrence;infer_instance
variable {n k H d B L : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p : List (Fin n)} {v : Fin n} {C R E W P : ℕ → ℕ}
    [Nonempty (Fin n)] {U : Finset (List (Fin n))}
    (b : Branch16 G col D S T i k d f)
include b
lemma Branch16.even (m : p ∈ walks G col S T i H) (color : col (tip p) = i) :
    steps p % 2 = 0 := by
  obtain ⟨_,_,a,y,hy,_,r⟩ := b.word m
  have eq := colorRoute col r (tipSpec r)
  rw [color,(root_mem hy).2.1] at eq
  omega
lemma Branch16.pay {only : Bool} (run : live k H C) (ok : pays k H C R W B only)
    (color : only = true → col v = i) :
    payload G col S T i H v W ≤ B := by
  let U := (walks G col S T i H).filter (fun p => tip p = v)
  have size := b.packRadius run ok.1 (filter_subset _ _ : U ⊆ walks G col S T i H)
    (fun _ hp => (mem_filter.mp hp).2)
  change ∑ p ∈ U, W (steps p) ≤ B
  by_cases e : U.Nonempty
  · have cmp : (∑ p ∈ U, W (steps p)) * k < (B+1) * ∑ p ∈ U, R (steps p) := by
      rw [sum_mul,mul_sum]
      apply sum_lt_sum_of_nonempty e
      intro p hp
      obtain ⟨m,endp⟩ := mem_filter.mp hp
      have ⟨l,u,_⟩ := b.word m
      have h := ok.2 ⟨steps p-1,by omega⟩
      simp only [Nat.sub_add_cancel l] at h
      exact h (fun a => b.even m (by rw [endp,color a]))
    have := cmp.trans_le (Nat.mul_le_mul_left _ size)
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right this (Nat.zero_le _))
  simp [not_nonempty_iff_eq_empty.mp e]
lemma Branch16.economy (run : live k H C) (rec : recurrence H W P)
    (ok : pays k H C R W B false) (stop : pays k H C E P L true) :
    cross G (roots G col i S) T * P 0 ≤
      B * (middle G col i D S T).card + L * farLinks G col i S T :=
  b.weighted W P rec.1 (fun t ht => rec.2 ⟨t,ht⟩)
    (fun _ m => b.positiveShort run m) (fun _ _ => b.pay run ok (by simp))
    (fun _ _ c => b.pay run stop (fun _ => c))
lemma Branch16.economyOdd (run : live k H C) (rec : recurrence H W P)
    (ok : pays k H C R W B false) (stop : pays k H C E P L true)
    (odd : ∀ t : Fin H, (t.val+1)%2=0 → W (t.val+1)=0) :
    cross G (roots G col i S) T * P 0 ≤
      B * ((middle G col i D S T).filter (fun x => col x ≠ i)).card + L * farLinks G col i S T := by
  refine (b.weightedBound W P rec.1 (fun t ht => rec.2 ⟨t,ht⟩)
    (fun _ m => b.positiveShort run m)
    (fun _ _ c => b.pay run stop (fun _ => c))).trans (Nat.add_le_add_right ?_ _)
  let A := middle G col i D S T
  have cmp (x) (_ : x ∈ A) : payload G col S T i H x W ≤ if col x ≠ i then B else 0 := by
    split
    · exact b.pay run ok (by simp)
    rename_i c
    apply le_of_eq
    apply sum_eq_zero
    intro p hp
    obtain ⟨m,endp⟩ := mem_filter.mp hp
    have ⟨l,u,_⟩ := b.word m
    have h := odd ⟨steps p-1,by omega⟩
    simp only [Nat.sub_add_cancel l] at h
    exact h (b.even m (by rw [endp,not_not.mp c]))
  refine (sum_le_sum cmp).trans ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
end Alpine.High
end

-- HighSmall
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
private def vector_HighSmall (l : List ℕ) (j : ℕ) := (l[j]?).getD 0
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} [Nonempty (Fin n)]
    (b : Branch16 G col D S T i k d f)
include b
set_option maxHeartbeats 1600000 in
theorem Branch16.small16 (e : k = 16) :
    27 * cross G (roots G col i S) T ≤
      4 * ((middle G col i D S T).filter (fun x => col x ≠ i)).card + 7 * farLinks G col i S T := by
  subst k
  rw [mul_comm 27]
  exact b.economyOdd (H:=5) (C:=vector_HighSmall [15, 13, 11, 11, 11, 9])
    (W:=vector_HighSmall [0, 3, 0, 2, 0, 1]) (P:=vector_HighSmall [27, 12, 6, 2, 1, 0])
    (R:=vector_HighSmall [0, 12, 10, 8, 6, 4]) (E:=vector_HighSmall [0, 1, 13, 1, 3, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1600000 in
theorem Branch16.small17 (e : k = 17) :
    31 * cross G (roots G col i S) T ≤
      2 * (middle G col i D S T).card + 8 * farLinks G col i S T := by
  subst k
  rw [mul_comm 31]
  exact b.economy (H:=5) (C:=vector_HighSmall [16, 15, 13, 11, 11, 11])
    (W:=vector_HighSmall [0, 1, 1, 1, 1, 1]) (P:=vector_HighSmall [31, 15, 7, 3, 1, 0])
    (R:=vector_HighSmall [0, 6, 6, 6, 6, 6]) (E:=vector_HighSmall [0, 1, 14, 1, 2, 1])
    (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1600000 in
theorem Branch16.small18 (e : k = 18) :
    63 * cross G (roots G col i S) T ≤
      4 * (middle G col i D S T).card + 18 * farLinks G col i S T := by
  subst k
  rw [mul_comm 63]
  exact b.economy (H:=6) (C:=vector_HighSmall [17, 16, 15, 13, 13, 11, 11])
    (W:=vector_HighSmall [0, 1, 1, 1, 1, 1, 1]) (P:=vector_HighSmall [63, 31, 15, 7, 3, 1, 0])
    (R:=vector_HighSmall [0, 5, 5, 5, 5, 5, 5]) (E:=vector_HighSmall [0, 1, 15, 1, 3, 1, 1])
    (by decide) (by decide) (by decide) (by decide)
end Alpine.High
end

-- MidUpper
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy High
variable {n k c d F p r e v : ℕ} {G : SimpleGraph (Fin n)}
    {A B D R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 1300000 in
lemma midBase (col : G.Coloring (Fin 2)) (i : Fin 2)
    (D S T : Finset (Fin n)) :
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    A.card = L.card+r := by
  intro R L r A
  have dj : Disjoint L (doubleRoot G R L) := by
    have e : L = (D ∩ T) \ R := middleEq rfl
    have sub : doubleRoot G R L ⊆ R := filter_subset _ _
    exact Disjoint.mono (show L ⊆ (D ∩ T) \ R from e.le) sub disjoint_sdiff_self_left
  exact card_union_of_disjoint dj
set_option maxHeartbeats 1300000 in
lemma midOpposite (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (shore : Shore G col D S T i k d) :
    let R := localRoots G col i D S
    let L := middle G col i D S T
    let p := cross G R (D ∩ T)
    let r := (doubleRoot G R L).card
    let A := core18 G col i D S T
    cross G A Dᶜ < cross G A (D \ A) →
    6*(L.filter (fun x => col x ≠ i)).card + 4*r < 3*A.card + 2*p := by
  intro R L p r A lt
  let K := doubleRoot G R L
  let Z := A.filter (fun x => col x ≠ i)
  have kr : K ⊆ R := filter_subset _ _
  have s : R ⊆ roots G col i S := inter_subset_left
  have tl : L ⊆ D ∩ T := sdiff_subset
  have ad : A ⊆ D := union_subset (tl.trans inter_subset_left) (kr.trans inter_subset_right)
  have zl : Z ⊆ L := by
    intro x h
    obtain ⟨m,ne⟩ := mem_filter.mp h
    exact (mem_union.mp m).resolve_right (fun b => ne (root_mem (s (kr b))).2.1)
  have rz : cross G Z Aᶜ ≤ cross G A Dᶜ + cross G L (R \ K) := by
    refine le_trans (b:=cross G Z (Dᶜ ∪ (R \ K))) ?_ ?_
    · apply sum_le_sum
      intro x hx
      apply card_le_card
      intro y hy
      obtain ⟨out,edge⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨?_,edge⟩
      by_cases yd : y ∈ D
      · have yt := shore.closed x (mem_inter.mp (tl (zl hx))).2 (mem_filter.mp hx).2 y edge
        have ya := mem_compl.mp out
        refine mem_union_right _ (mem_sdiff.mpr ⟨?_, fun yk => ya (mem_union_right _ yk)⟩)
        by_contra yn
        have l : y ∈ L := by
          unfold L
          rw [middleEq (show R = localRoots G col i D S from rfl)]
          exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨yd,yt⟩,yn⟩
        exact ya (mem_union_left _ l)
      exact mem_union_left _ (mem_compl.mpr yd)
    have dj : Disjoint Dᶜ (R \ K) :=
      disjoint_compl_left.mono_right (sdiff_subset.trans inter_subset_right)
    rw [splitCross _ _ dj]
    exact Nat.add_le_add (crossSub G (filter_subset _ _) Subset.rfl) (crossSub G zl Subset.rfl)
  have twice : cross G K L = 2*r := by
    unfold cross
    have two (x) (hx : x ∈ K) : (nbr G L x).card = 2 := (mem_filter.mp hx).2
    rw [sum_const_nat two,mul_comm]
  have cnt : cross G L (R \ K)+2*r = p := by
    rw [← twice,swapCross G K L,add_comm,← splitCross G L disjoint_sdiff_self_right,
      union_sdiff_of_subset kr,swapCross]
    exact rootsCross s (middleEq rfl)
  have cmp : (L.filter (fun x => col x ≠ i)).card ≤ Z.card :=
    card_le_card (filter_subset_filter _ subset_union_left)
  have := splitOuter16 G ad
  obtain ⟨a,_,b⟩ := Canopy.colorSides (B:=A) col i reg rfl rfl
  unfold Z at rz cmp
  omega
set_option maxHeartbeats 1300000 in
lemma midCycle [NeZero (2*k)] {f : Fin (2*k) ↪ Fin n}
    (edge : ∀ a b, (a.val+1=b.val ∨ a.val+1=2*k ∧ b.val=0) → G.Adj (f a) (f b)) :
    ∀ a, G.Adj (f a) (f (a+1)) := by
  intro a
  apply edge
  rw [Fin.val_add,Fin.val_one']
  have := NeZero.ne (2*k)
  have : 1 % (2*k)=1 := Nat.mod_eq_of_lt (by omega)
  rw [this]
  by_cases e : a.val+1=2*k
  · rw [e,Nat.mod_self];omega
  rw [Nat.mod_eq_of_lt (by omega : a.val+1<2*k)]
  omega
set_option maxHeartbeats 1300000 in
theorem midEnd [NeZero n] (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7)
    {U : Finset (Fin n)} (lo : 16 ≤ k) (hi : k ≤ 18)
    (w : remaining16 col U S T i k d) : False := by
  let D := sat G U
  let L := middle G col i D S T
  let F := farLinks G col i S T
  let A := core18 G col i D S T
  let J := localRoots G col i D S
  let p := cross G J (D ∩ T)
  let r := (doubleRoot G J L).card
  let c := p+F-r
  obtain ⟨_,rk,anc,⟨f,img,adj,kind⟩,_,shore,data,full,_,side⟩ := w
  have : NeZero (2*k) := ⟨by omega⟩
  have regular : S ⊆ depths G D (level k) := by
    rcases kind with (x|x|x)|x
    · exact x
    · have := x.1; omega
    · have := x.2.1;omega
    have := x.1;omega
  have b : Branch16 G col D S T i k d f :=
    ⟨reg,⟨rk,regular,no⟩,anc,shore,img,midCycle adj⟩
  have dp := levelMono lo
  rw [show level 16=6 by decide] at dp
  have deep := regular.trans (depth_mono reg D (by omega : 3 ≤ level k))
  obtain ⟨_,_,sm,R,dr,ok,low⟩ := (side.resolve_left (by rintro ⟨_,h,_⟩; omega)).resolve_right
    (by rintro ⟨h,_⟩; omega)
  change Data G D A k d F p r c at data
  have first : p = 3*(k-d)+F := full (by omega)
  apply midFinish reg no (by omega : 12 ≤ k) hi anc shore deep rfl rfl rfl data first dr ok sm low
  change MidSize A.card c k
  have pe : cross G (roots G col i S) T = p := (shore.firstSteps reg rfl).trans first.symm
  have pos := shore.surplus
  have l := data.cap
  have u := data.eq
  have m := data.roots
  have a : A.card = L.card+r := midBase col i D S T
  have d1 := data.small
  have d2 := data.one
  unfold MidSize
  by_cases e : k = 16
  · have x := b.small16 e
    rw [pe] at x
    have s : cross G A Dᶜ < cross G A (D \ A) := by
      change credit16 G R A + 5*cross G A Dᶜ < 5*cross G A (D \ A) at low
      omega
    have y : 6*(L.filter (fun x => col x ≠ i)).card + 4*r < 3*A.card + 2*p :=
      midOpposite col reg shore s
    change 27*p ≤ 4*(L.filter (fun x => col x ≠ i)).card + 7*F at x
    omega
  by_cases z : k = 17
  · have x := b.small17 z
    rw [pe] at x
    change 31*p ≤ 2*L.card+8*F at x
    omega
  have x := b.small18 (by omega)
  rw [pe] at x
  change 63*p ≤ 4*L.card+18*F at x
  omega
end Alpine
end

-- MidVolume
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j d p F r c : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {A D R S T H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} [Nonempty (Fin n)]
variable (b : MidTree G col D S R T i k f)
include b
set_option maxHeartbeats 650000 in
lemma MidTree.beforeThird (h : Shore G col D S H i k d) (e : T = D ∩ H)
    (degree : ∀ x ∈ D, 2 ≤ (nbr G D x).card) (eq : R = localRoots G col i D S)
    (pe : p = cross G R T) (fe : F = farLinks G col i S H) :
    let B := ((T \ R) \ sites G R T 0) \ sites G R T 1
    B.card + 3*p = (T \ R).card ∧ sites G R T 2 ⊆ B ∧
      4*p ≤ (stage G R T 2).card + F + 4 ∧
      (14 ≤ k → 4*p ≤ (stage G R T 2).card + F) := by
  intro B
  have td : T ⊆ D := e ▸ inter_subset_left
  have rng := midLevel b.lo b.hi
  have lvl : 4 ≤ level k ∧ (14 ≤ k → 5 ≤ level k) := by split at rng <;> omega
  have x := b.minority h e (j:=0) (.inl rfl)
  have := (b.outerFee td degree (by decide : 0 < 4) (by omega)).2 (by omega)
  have y := b.majority e eq
  rw [← fe] at y
  have := b.outerFee td degree (by decide : 1 < 4) (by omega)
  have two := b.exactStep (j:=0) (.inl (by decide))
  have four := b.exactStep (j:=1) (.inl (by decide))
  norm_num only [show 0+1 = 1 by decide,show 1+1 = 2 by decide] at two four
  have sx := b.siteCount (j:=0) (.inl (by decide))
  have sy := b.siteCount (j:=1) (.inl (by decide))
  have st : (stage G R T 0).card = p := (startCount G R T).trans pe.symm
  have rem := card_sdiff_add_card_eq_card (b.sitesIn (by decide : 0 < 4))
  have rem' : B.card + (sites G R T 1).card = ((T \ R) \ sites G R T 0).card := by
    refine card_sdiff_add_card_eq_card ?_
    exact fun _ m => mem_sdiff.mpr ⟨b.sitesIn (by decide) m,
      disjoint_right.mp (b.apart (by decide : 0 ≠ 1) (.inl (by decide))) m⟩
  refine ⟨by omega,?_,by omega,by omega⟩
  intro v m
  exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨b.sitesIn (by decide) m,
    disjoint_right.mp (b.apart (by decide : 0 ≠ 2) (.inl (by decide))) m⟩,
    disjoint_right.mp (b.apart (by decide : 1 ≠ 2) (.inl (by decide))) m⟩
set_option maxHeartbeats 650000 in
lemma MidTree.lower13 (sm : k ≤ 13) (h : Shore G col D S H i k d) (e : T = D ∩ H)
    (degree : ∀ x ∈ D, 2 ≤ (nbr G D x).card) (eq : R = localRoots G col i D S)
    (pe : p = cross G R T) (fe : F = farLinks G col i S H)
    (outer : cross G (T \ R) Dᶜ < c) : 26*p < 3*(T \ R).card + 5*F + c + 20 := by
  let Z := sites G R T 2
  let B := ((T \ R) \ sites G R T 0) \ sites G R T 1
  let W := B.filter (fun x => col x = i)
  let J := doubles G R T
  obtain ⟨rem,sub,size,_⟩ := b.beforeThird h e degree eq pe fe
  have z : Z ⊆ B := sub
  have jz : J ⊆ Z := filter_subset _ _
  have zw : Disjoint Z W := disjoint_left.mpr fun _ m u => b.other (.inr rfl) m (mem_filter.mp u).2
  have count : Z.card + W.card ≤ B.card := by
    rw [← card_union_of_disjoint zw]
    exact card_le_card (union_subset z (filter_subset _ _))
  have paths : (stage G R T 2).card = Z.card+J.card := b.totalPaths9 sm
  have pairs : 2*J.card ≤ p := pe ▸ b.doubles9 sm
  have cost : cross G Z Tᶜ < c :=
    lt_of_le_of_lt ((b.minority h e (.inr rfl)).trans (crossSub G
      (b.sitesIn (by decide : 2 < 4)) Subset.rfl)) outer
  have flow : cross G Z W + cross G Z Tᶜ + J.card = Z.card*2 := by
    have y (v) (m : v ∈ Z) : (nbr G W v).card + (nbr G Tᶜ v).card + flag J v = 2 := by
      obtain ⟨e,h⟩ := b.neighbors9 sm (B:=B) (W:=W) rfl rfl m
      rw [e];exact h
    have u := sum_congr (s₁:=Z) rfl y
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sumFlag jz] at u
    exact u
  have upper : cross G Z W ≤ W.card*3 := by
    rw [swapCross]
    simpa [cross] using sum_le_sum (s:=W) (fun v _ => smallNbr b.reg Z v)
  change B.card + 3*p = (T \ R).card at rem
  omega
set_option maxHeartbeats 650000 in
lemma MidTree.lower15 (large : 14 ≤ k) (h : Shore G col D S H i k d) (e : T = D ∩ H)
    (degree : ∀ x ∈ D, 2 ≤ (nbr G D x).card) (eq : R = localRoots G col i D S)
    (pe : p = cross G R T) (fe : F = farLinks G col i S H)
    (small : p ≤ 30) : 11*p ≤ (T \ R).card + 2*F + 9 := by
  let Z := sites G R T 2
  let W := sites G R T 3
  let B := ((T \ R) \ sites G R T 0) \ sites G R T 1
  obtain ⟨rem,sub,_,size⟩ := b.beforeThird h e degree eq pe fe
  have z : Z ⊆ B := sub
  have w : W ⊆ B := by
    intro v m
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨b.sitesIn (by decide) m,
      disjoint_right.mp (b.apart (by decide : 0 ≠ 3) (.inl (by decide))) m⟩,
      disjoint_right.mp (b.apart (by decide : 1 ≠ 3) (by omega)) m⟩
  have count : Z.card + W.card ≤ B.card := by
    rw [← card_union_of_disjoint (show Disjoint Z W from b.apart (by decide) (by omega))]
    exact card_le_card (union_subset z w)
  have td : T ⊆ D := e ▸ inter_subset_left
  have level5 := midLevel b.lo b.hi
  rw [if_neg (by omega)] at level5
  have cost := b.minority h e (j:=2) (.inr rfl)
  have := (b.outerFee td degree (by decide : 2 < 4) (by omega)).1
  have cnt : Z.card = (stage G R T 2).card := b.siteCount (.inr ⟨large,le_rfl⟩)
  have four := b.exactStep (j:=2) (.inr ⟨large,le_rfl⟩)
  rw [show 2+1 = 3 by decide] at four
  have flow : 3*(stage G R T 3).card ≤ 6*W.card+p := pe ▸ b.countFourth large
  change B.card + 3*p = (T \ R).card at rem
  omega
end Alpine
end

-- MidFinish
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r t m : ℕ} {G : SimpleGraph (Fin n)}
    {A D R S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
set_option maxHeartbeats 850000 in
private lemma size13_MidFinish (hi : k ≤ 13) (eq : c+r = p+F) (cap : p ≤ k+r)
    (low : F+3 ≤ p) (base : t = m+r)
    (volume : 26*p < 3*m + 5*F + c + 20) : MidSize t c k := by
  unfold MidSize
  omega
set_option maxHeartbeats 850000 in
private lemma size15_MidFinish (hi : k ≤ 15) (eq : c+r = p+F) (cap : p ≤ k+r)
    (low : F+3 ≤ p) (base : t = m+r)
    (volume : 11*p ≤ m + 2*F + 9) : MidSize t c k := by
  unfold MidSize
  omega
set_option maxHeartbeats 850000 in
theorem mid16 [NeZero n] (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (no : long G 7)
    {U : Finset (Fin n)} (lo : 12 ≤ k) (hi : k ≤ 18)
    (w : remaining16 col U S T i k d) : False := by
  by_cases top : 16 ≤ k
  · exact midEnd col reg no top hi w
  have high : k ≤ 15 := by omega
  let D := sat G U
  let H := D ∩ T
  let L := middle G col i D S T
  let F := farLinks G col i S T
  let A := core18 G col i D S T
  let J := localRoots G col i D S
  let p := cross G J H
  let r := (doubleRoot G J L).card
  let c := p+F-r
  obtain ⟨seed,rk,anc,⟨f,img,adj,kind⟩,_,shore,data,full,_,side⟩ := w
  have : NeZero (2*k) := ⟨by omega⟩
  have jd : J ⊆ H := fun _ h => mem_inter.mpr
    ⟨(mem_inter.mp h).2,shore.contains (mem_inter.mp h).1⟩
  have b : MidTree G col D S J H i k f :=
    ⟨reg,no,anc,img,midCycle adj,shore.off.mono_left inter_subset_right,
      jd,inter_subset_left,lo,high,rk,kind⟩
  have degree : ∀ x ∈ D, 2 ≤ (nbr G D x).card := seed.closedDegree reg no
  have lvl := midLevel lo high
  have deep : S ⊆ depths G D 3 := (midAll reg lo high img kind).1.trans
    (depth_mono reg _ (by split at lvl <;> omega))
  obtain ⟨_,_,sm,R,dr,ok,low⟩ := (side.resolve_left (by rintro ⟨_,h,_⟩; omega)).resolve_right
    (by rintro ⟨h,_⟩; omega)
  change Data G D A k d F p r c at data
  have first : p = 3*(k-d)+F := full lo
  apply midFinish reg no lo hi anc shore deep rfl rfl rfl data first dr ok sm low
  change MidSize A.card c k
  have base : A.card = (H \ J).card+r := by
    have eq : L = H \ J := middleEq rfl
    exact (midBase col i D S T).trans (congrArg (· + r) (congrArg card eq))
  have pos := shore.surplus
  have surplus : F+3 ≤ p := by omega
  by_cases small : k ≤ 13
  · have cut := data.cut
    unfold inward at cut
    have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
      Subsingleton.elim _ _
    rw [de] at cut
    change credit16 G R A + 5*cross G A Dᶜ < 5*cross G A (D \ A) at low
    have sub : H \ J ⊆ A := (middleEq (T:=T) (show J = localRoots G col i D S from rfl)).symm.le.trans
      subset_union_left
    have bound : cross G (H \ J) Dᶜ < c :=
      lt_of_le_of_lt (crossSub G sub Subset.rfl) (by omega)
    exact size13_MidFinish small data.eq data.cap surplus base (b.lower13 small shore rfl degree rfl rfl rfl bound)
  have far := data.far
  exact size15_MidFinish high data.eq data.cap surplus base
    (b.lower15 (by omega) shore rfl degree rfl rfl rfl (by omega))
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
    (bound : (let k := Classical.choose (coreRank col (fun D j => (fun S : Finset (Fin n) => S.filter fun x => (S.filter (G.Adj x)).card = 3)^[j] D)); (k ≤ 8 ∨ 12 ≤ k ∧ k ≤ 18))) :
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
  rcases bound with low|⟨mid,hi⟩
  · have lower : 8 ≤ k := w.2.1 ▸ rankLow col (sat G U)
    obtain rfl : k = 8 := by omega
    exact exclude8 reg no w
  exact mid16 col reg no mid hi w
end Splice
end

open Splice Grove
theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1.H1 := by
  intro n inst G col reg no dense B l sz price bound
  have cut : boundary G B ≤ 42 := by
    unfold boundary nbr
    have eq : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
      Subsingleton.elim _ _
    rw [eq]
    exact price
  obtain ⟨S,sub,pos,den,m,hm,off⟩ := localMatch42 col reg no l sz cut bound
  exact ⟨S,sub,pos,den,m,hm.adj,hm.rev,off⟩
