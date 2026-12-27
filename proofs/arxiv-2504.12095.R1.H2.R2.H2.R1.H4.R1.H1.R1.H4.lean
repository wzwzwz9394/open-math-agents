import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1

-- Credit: @ArneDeutsch
/-!
# Local matching at rank at least nineteen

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
lemma roots_in (reg : ∀ x, (G.neighborSet x).ncard = 3) (near : S ⊆ inner G D) :
    roots G col i S ⊆ D := by
  intro v hv
  obtain ⟨_,_,u,us,e⟩ := root_mem hv
  exact halo_sub reg near (halo_adj us e.symm)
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
omit [Fintype U] in
lemma Arrivals.one (u v : U) (inj : Function.Injective a.pos) (ne : u ≠ v) (lo : 3 ≤ 2*k) :
    2 ≤ (a.pos v - a.pos u).val := by
  have diff := inj.ne ne
  have nz : (a.pos v - a.pos u).val ≠ 0 := fun h =>
    diff (sub_eq_zero.mp (Fin.ext h)).symm
  by_contra! h
  have e : a.pos v = a.pos u + 1 := sub_eq_iff_eq_add'.mp (Fin.ext
    (by rw [one_val lo];omega))
  have g := col.valid (a.cyc (a.pos u))
  rw [← e] at g
  have := col.valid (a.spoke u)
  have := col.valid (a.spoke v)
  have := a.color u v
  omega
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
end Grove

-- Link
namespace Grove
open Finset Classical
variable {U : Type} [Fintype U] {h z k : ℕ}
def lost (h j : ℕ) := 2^(h-j)-1
lemma lost_anti (h : ℕ) : Antitone (lost h) := by
  intro i j le
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le_sub_left le h)) _
theorem linkLoss (len : U → ℕ) (level : ∀ u, len u = 2 ∨ 4 ≤ len u)
    (space : ∀ u v, u ≠ v → 2*z ≤ len u + len v)
    (size : Fintype.card U ≤ 2^(z-3)+1) (lo : 4 ≤ z)
    (hi : z ≤ h) (wide : h+2 ≤ 2*z) :
    ∑ u, lost h (len u) ≤ 2^(h-2)-1 := by
  by_cases em : (univ : Finset U).Nonempty
  · obtain ⟨u,_,least⟩ := exists_min_image univ len em
    rw [← sum_erase_add _ _ (mem_univ u)]
    rcases level u with early|late
    · have gone (v) (hv : v ∈ univ.erase u) : lost h (len v) = 0 := by
        have := space v u (mem_erase.mp hv).1
        simp [lost,show h-len v = 0 by omega]
      rw [sum_eq_zero gone,zero_add,early]
      exact le_rfl
    have le : ∑ v ∈ univ.erase u, lost h (len v) ≤ ∑ _v ∈ univ.erase u, 2^(h-z) := by
      apply sum_le_sum
      intro v hv
      have := space v u (mem_erase.mp hv).1
      have := least v (mem_univ _)
      exact (lost_anti h (by omega : z ≤ len v)).trans (Nat.sub_le _ _)
    rw [sum_const,smul_eq_mul] at le
    have card : (univ.erase u).card ≤ 2^(z-3) := by
      have eq := card_erase_add_one (mem_univ u)
      rw [card_univ] at eq
      omega
    have l := le.trans (Nat.mul_le_mul_right _ card)
    rw [← pow_add,show z-3+(h-z)=h-3 by omega] at l
    have one := (lost_anti h (show 3 ≤ len u by omega))
    unfold lost at *
    rw [show h-2=h-3+1 by omega,pow_succ]
    have : 0 < (2:ℕ)^(h-3) := by positivity
    omega
  · rw [not_nonempty_iff_eq_empty.mp em,sum_empty]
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

-- Budget
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
theorem tally (N F : ℕ → ℕ) (step : ∀ i, N (i+1) + F i = 2*N i) (h : ℕ) :
    (∑ i ∈ range h, N i) + (∑ i ∈ range h, F i * lost h (i+1)) = N 0 * (2^h-1) := by
  induction h generalizing N F with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ',sum_range_succ']
    have previous := ih (fun i => N (i+1)) (fun i => F (i+1)) (fun i => step (i+1))
    simp only [Nat.zero_add] at previous
    have v := congrArg (fun t => t * (2^h-1)) (step 0)
    change (N 1 + F 0) * (2^h-1) = (2*N 0) * (2^h-1) at v
    rw [add_mul,mul_assoc] at v
    have eq : 2^(h+1)-1 = 2*(2^h-1)+1 := by
      have : 0 < (2:ℕ)^h := by positivity
      rw [pow_succ]; omega
    have shift (i) : lost (h+1) (i+1+1) = lost h (i+1) := by
      unfold lost;rw [Nat.succ_sub_succ_eq_sub]
    simp only [shift,show lost (h+1) (0+1) = 2^h-1 by simp [lost],eq,mul_add,mul_one,
      mul_left_comm (N 0) 2]
    omega
variable {V : Type} [Nonempty V] [Fintype V] {G : SimpleGraph V} {T R : Finset V}
theorem budget (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : R ⊆ T) (h : ℕ) :
    (pool G R T h).card +
      ∑ p ∈ pool G R T h, escapes G T p * lost h (steps p) =
      cross G R T * (2^h-1) := by
  have cnt := sumPool G sub h (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at cnt
  rw [cnt,sumPool G sub,← startCount]
  have e := tally (fun j => (stage G R T j).card)
    (fun j => ∑ p ∈ stage G R T j, escapes G T p) (stageDouble reg sub) h
  rw [← e]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun p hp => by rw [(stageInfo sub hp).1]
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

-- Remove
noncomputable section
namespace Grove
open SimpleGraph Finset Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {X Y T L R K A : Finset (Fin n)} {v : Fin n}
lemma splitLeft (G : SimpleGraph (Fin n)) (Y : Finset (Fin n)) (dj : Disjoint X T) :
    cross G (X ∪ T) Y = cross G X Y + cross G T Y := sum_union dj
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

-- Shift
namespace Canopy
open Grove SimpleGraph Finset
variable {m s t u : ℕ}
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
lemma shift (size : 800 ≤ m) (_half : m ≤ 2*s)
    (a : 3600 ≤ m → Nat.log 2 (m^12) ≤ Nat.log 2 (s^12) + u)
    (b : 19480 ≤ m → Nat.log 2 (m^16) ≤ Nat.log 2 (s^16) + u)
    (c : 230000 ≤ m → Nat.log 2 (m^28) ≤ Nat.log 2 (s^28) + u) :
    price18 m ≤ price18 s + u := by
  have x : Nat.log 2 (m^12) ≤ 141 ∨ Nat.log 2 (m^12) ≤ Nat.log 2 (s^12)+u := by
    rcases le_total m 3600 with h|h
    · exact .inl ((Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left h 12)).trans
        (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by decide : 3600^12 ≠ 0) (by decide))))
    exact .inr (a h)
  have link (p q v : ℕ) (h : m^q ≤ 2^v) :
      Nat.log 2 (m^(p+q)) ≤ Nat.log 2 (m^p)+v := by
    rw [pow_add]
    apply Nat.le_of_lt_succ
    have mp : 0 < m := by omega
    apply Nat.log_lt_of_lt_pow (by positivity)
    rw [Nat.succ_eq_add_one,show Nat.log 2 (m^p)+v+1 = Nat.log 2 (m^p)+1+v by omega,pow_add]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
      (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) _) (by positivity))
  have y : Nat.log 2 (m^16) ≤ Nat.log 2 (m^12)+57 ∨
      Nat.log 2 (m^16) ≤ Nat.log 2 (s^16)+u := by
    rcases le_total m 19480 with h|h
    · exact .inl (link 12 4 57 ((Nat.pow_le_pow_left h 4).trans (by decide)))
    exact .inr (b h)
  have z : Nat.log 2 (m^28) ≤ Nat.log 2 (m^16)+214 ∨
      Nat.log 2 (m^28) ≤ Nat.log 2 (s^28)+u := by
    rcases le_total m 230000 with h|h
    · exact .inl (link 16 12 214 ((Nat.pow_le_pow_left h 12).trans (by decide)))
    exact .inr (c h)
  have bot : 72 ≤ price18 s := le_max_left _ _
  have f : Nat.log 2 (s^12)-69 ≤ price18 s := le_trans (le_max_left _ _) (le_max_right _ _)
  have g : Nat.log 2 (s^16)-126 ≤ price18 s :=
    le_trans (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _))
  have h : Nat.log 2 (s^28)-340 ≤ price18 s :=
    le_trans (le_max_right _ _) ((le_max_right _ _).trans (le_max_right _ _))
  clear a b c
  have p : Nat.log 2 (m^12)-69 ≤ price18 s + u := by omega
  clear x
  have q : Nat.log 2 (m^16)-126 ≤ price18 s + u := by omega
  clear y
  exact max_le (by omega) (max_le p (max_le q (by omega)))
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1500000 in
lemma shift28 (size : 800 ≤ m) (half : m ≤ 2*s) :
    price18 m ≤ price18 s + 28 := by
  apply shift size half
  · intro hm; exact ratio (by omega) (by decide : 0 < 1) (by omega : 1*m ≤ 2*s) (by decide)
  · intro hm; exact ratio (by omega) (by decide : 0 < 1) (by omega : 1*m ≤ 2*s) (by decide)
  · intro hm; exact ratio (by omega) (by decide : 0 < 1) (by omega : 1*m ≤ 2*s) (by decide)
end Canopy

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
lemma prepend {j : ℕ} (a : G.Adj u v) (t : v ∈ T) (ne : v ≠ x)
    (member : p ∈ routes G T j u v) : u::p ∈ routes G T (j+1) x u :=
  mem_biUnion.mpr ⟨v,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨t,a⟩⟩,mem_image.mpr ⟨p,member,rfl⟩⟩
lemma inStage {R : Finset V} {j : ℕ} : p ∈ stage G R T j ↔ ∃ y ∈ R, p ∈ routes G T (j+1) y y := mem_biUnion
end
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

-- Range18
namespace Canopy
open Grove
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3500 in
lemma scale8 (k : ℕ) : k ≤ 2^(k/8+3) := by
  have t := Nat.lt_two_pow_self (n:=k/8)
  rw [pow_add]
  omega
end Canopy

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
variable (nine : k = 9)
end Alpine
noncomputable section
namespace Alpine
open SimpleGraph Finset Classical Grove Canopy
variable {n k j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {R S T B X Y Z V W H : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p q : List (Fin n)} {u v w x : Fin n}
    [Nonempty (Fin n)]
variable (nine : k = 9)
end Alpine
end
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
end Alpine
end

-- HighRange
namespace Alpine.High
open Grove Canopy
def reach (k : ℕ) := if k < 100 then ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 9, 10, 11, 11, 11, 11, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13, 15, 15, 13, 13, 13, 13, 13, 15, 15, 22, 23, 24, 23, 23, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 27, 27, 25, 27, 25, 27, 27, 27, 27, 27, 27, 27, 27, 27, 27, 29, 29, 29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31] : List ℕ)[k]?.getD 0 else 18+(k+3)/4
def mult16 (k : ℕ) := if k < 100 then ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 3, 4, 5, 5, 5, 5, 10, 11, 8, 8, 7, 7, 6, 6, 5, 5, 7, 7, 4, 4, 4, 4, 4, 5, 5, 12, 17, 26, 13, 13, 18, 19, 14, 14, 20, 20, 20, 12, 12, 13, 16, 16, 17, 11, 11, 11, 14, 14, 4, 5, 3, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4] : List ℕ)[k]?.getD 0 else k
def spacing (k : ℕ) := (reach k+2)/2
def angle16 (k : ℕ) := if mult16 k = k then reach k-1 else k/(mult16 k+1)+reach k
def fits (k : ℕ) :=
  9 ≤ reach k ∧ reach k ≤ level k ∧ 1 ≤ mult16 k ∧ mult16 k ≤ k ∧
  k/2+spacing k < k ∧ level (k/2+spacing k)+spacing k ≤ level k ∧
  angle16 k < k ∧ level (angle16 k)+reach k ≤ level k ∧
  mult16 k ≤ 2^(spacing k-3)+1
instance (k : ℕ) : Decidable (fits k) := by unfold fits; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3500 in
lemma levelLin16 (j : ℕ) : 5*level j ≤ 4*j := by
  by_cases sm : j < 100
  · have all : ∀ i : Fin 100, 5*level i.val ≤ 4*i.val := by decide
    exact all ⟨j,sm⟩
  rw [level,if_neg sm]
  omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 3500 in
theorem geometry16 {k : ℕ} (lo : 25 ≤ k) : fits k := by
  by_cases sm : k < 161
  · have all : ∀ i : Fin 136, fits (i.val+25) := by decide
    have := all ⟨k-25,by omega⟩
    simpa only [Nat.sub_add_cancel lo] using this
  have r : reach k = 18+(k+3)/4 := if_neg (by omega)
  have c : mult16 k = k := if_neg (by omega)
  have b : level k = 4*k/5-5 := if_neg (by omega)
  have m : angle16 k = reach k-1 := if_pos c
  have z : spacing k = (reach k+2)/2 := rfl
  have := levelLin16 (angle16 k)
  have := levelLin16 (k/2+spacing k)
  have le := (Canopy.scale8 k).trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show k/8+3 ≤ spacing k-3 by omega))
  unfold fits
  omega
end Alpine.High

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
lemma HighChoice.forest {col : G.Coloring (Fin 2)} (h : HighChoice G col D S k) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (_lo : 25 ≤ k) (less : j < k) :
    S ⊆ depths G D (level k) ∧ clear G (depths G D (level j)) j := by

  refine ⟨h.deep,forest_of_no_ring col ?_⟩
  intro m bound cyc
  have := rankRegular col reg h.no bound cyc
  rw [h.rank] at this
  omega
theorem HighChoice.unique {col : G.Coloring (Fin 2)} (h : HighChoice G col D S k) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (lo : 25 ≤ k)
    (sx : x ∈ S) (e : G.Adj x y)
    (hp : p ∈ ball G T (reach k-1) x y) (hq : q ∈ ball G T (reach k-1) x y)
    (eq : p.getLast? = q.getLast?) : p = q := by
  obtain ⟨rad,_,_,_,_,_,lt,room,_⟩ := geometry16 lo
  have cap : reach k-1 ≤ angle16 k := by unfold angle16;split;exact le_rfl;exact (Nat.sub_le _ _).trans (Nat.le_add_left _ _)
  obtain ⟨deep,forest⟩ := h.forest reg lo lt
  let a := level (angle16 k)
  have ys : y ∈ depths G D (a+(reach k-1)) := by
    apply depthStep reg _ e
    exact depth_mono reg D (by unfold a;omega : a+(reach k-1)+1 ≤ level k) (deep sx)
  have within {w} (hw : w ∈ ball G T (reach k-1) x y) :
      w ∈ ball G (depths G D a) (angle16 k) x y := by
    obtain ⟨i,hi,t⟩ := extract hw
    have m := depth_mono reg D (Nat.add_le_add_left hi a) ys
    exact toBall (walkWithin reg m t).2 (by omega)
  exact same forest (depth_mono reg D (Nat.le_add_right _ _) ys) e (within hp) (within hq) eq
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

-- HighSpace
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k i j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {y z : Fin n} {p q : List (Fin n)}
theorem deepMeet16 (h : Meeting G T f a b y z p q i j) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (col : G.Coloring (Fin 2)) (sel : HighChoice G col D S k) (mem : ∀ r, f r ∈ S)
    (lo : 25 ≤ k) (hi : i < reach k) (hj : j < reach k) :
    2*angle16 k+2 ≤ (b-a).val+i+j+2 := by
  obtain ⟨_,_,_,_,_,_,lt,room⟩ := geometry16 lo
  obtain ⟨deep,forest⟩ := sel.forest reg lo lt
  let d := level (angle16 k)
  have ys : y ∈ depths G D (d+i) := depthStep reg
    (depth_mono reg D (by unfold d;omega : d+i+1 ≤ level k) (deep (mem a))) h.first
  have zs : z ∈ depths G D (d+j) := depthStep reg
    (depth_mono reg D (by unfold d;omega : d+j+1 ≤ level k) (deep (mem b))) h.second
  exact arcBound h.cyc h.diff h.dis h.left h.right h.first h.second h.route₁ h.route₂ h.eq
    forest (fun u => depth_mono reg D (by omega : level (angle16 k) ≤ level k)
      (deep (mem u))) (walkWithin reg ys h.route₁).1 (walkWithin reg zs h.route₂).1
theorem spaceMeet16 (h : Meeting G T f a b y z p q i j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (col : G.Coloring (Fin 2))
    (sel : HighChoice G col D S k) (mem : ∀ r, f r ∈ S) (lo : 25 ≤ k)
    (color : col y = col z) : 2*spacing k ≤ i+j := by
  by_contra! bad
  obtain ⟨rad,_,_,_,lt,room,_,_,_⟩ := geometry16 lo
  obtain ⟨deep,forest⟩ := sel.forest reg lo lt
  obtain ⟨t,e⟩ := h.parity col color
  let d := level (k/2+spacing k)
  have ys : y ∈ depths G D (d+(spacing k-1)) := depthStep reg
    (depth_mono reg D (by unfold d;omega : d+(spacing k-1)+1 ≤ level k) (deep (mem a))) h.first
  have zs : z ∈ depths G D (d+(spacing k-1)) := depthStep reg
    (depth_mono reg D (by unfold d;omega : d+(spacing k-1)+1 ≤ level k) (deep (mem b))) h.second
  have ps := nearMeeting reg h.route₁ h.route₂ h.eq ys zs (by omega)
  have qs := nearMeeting reg h.route₂ h.route₁ h.eq.symm zs ys (by omega)
  have sub (u) : f u ∈ depths G D d :=
    depth_mono reg D (by unfold d;omega : d ≤ level k) (deep (mem u))
  have := arcBound h.cyc h.diff h.dis h.left h.right h.first h.second h.route₁ h.route₂ h.eq
    forest sub ps qs
  have := arcBound h.cyc h.diff.symm h.dis h.right h.left h.second h.first h.route₂ h.route₁
    h.eq.symm forest sub qs ps
  have := gaps a b h.diff
  omega
end Alpine.High
end

-- HighMulti
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {U : Type} [Fintype U]
variable {n k : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {f : Fin (2*k) ↪ Fin n}
variable {col : G.Coloring (Fin 2)}
omit [Fintype U] in
theorem inject16 (a : Arrivals G T f col U (reach k-1))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sel : HighChoice G col D S k)
    (anchor : Anchored G S k) (mem : ∀ r, f r ∈ S) (off : Disjoint T S)
    (lo : 25 ≤ k) : Function.Injective a.pos := by
    intro u v eq
    have x := mem (a.pos u)
    have y := Finset.disjoint_left.mp off (a.mem u)
    have z := Finset.disjoint_left.mp off (a.mem v)
    have b := a.spoke v
    have q := a.route v
    rw [← eq] at b q
    have same := anchor.indep (a.spoke u) b (fun e => y (e.mp x)) (fun e => z (e.mp x))
    rw [← same] at q
    exact a.distinct u v eq (sel.unique reg lo x (a.spoke u) (a.route u) q (a.ends u v))
theorem multi16 (a : Arrivals G T f col U (reach k-1))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sel : HighChoice G col D S k)
    (anchor : Anchored G S k) (mem : ∀ r, f r ∈ S) (off : Disjoint T S)
    (lo : 25 ≤ k) : Fintype.card U ≤ mult16 k := by
  have inj := inject16 a reg sel anchor mem off lo
  by_cases full : mult16 k = k
  · have := arcPacking a.pos (by omega : 2 ≤ 2*k) (fun u v h => a.one u v inj h (by omega))
    omega
  obtain ⟨rad,_,_,_,_,_,lt,_,_⟩ := geometry16 lo
  have mb : angle16 k = k/(mult16 k+1)+reach k :=
    if_neg full
  let d := k/(mult16 k+1)+1
  have gap (u v : U) (ne : u ≠ v) : 2*d ≤ (a.pos v-a.pos u).val := by
    obtain ⟨i,hi,j,hj,h⟩ := a.pair u v (inj.ne ne)
    have := deepMeet16 h reg col sel mem lo (by omega) (by omega)
    rw [mb] at this
    unfold d
    omega
  have pack := arcPacking a.pos (by unfold d;rw [mb] at lt;omega : 2*d ≤ 2*k) gap
  by_contra! fail
  have prod := Nat.mul_le_mul_right d (show mult16 k+1 ≤ Fintype.card U by omega)
  have small : k < d * (mult16 k+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < mult16 k+1)).mp (Nat.lt_succ_self _)
  rw [mul_comm d] at small
  rw [← mul_assoc,mul_comm (Fintype.card U),mul_assoc] at pack
  omega
end Alpine.High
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
lemma Branch16.positive (lo : 25 ≤ k) (m : p ∈ walks G col S T i (reach k-1)) :
    tip p ∈ middle G col i D S T := by
  obtain ⟨pos,le,a,y,hy,e,r⟩ := b.word m
  obtain ⟨rad,fit,_,_,_,_,lt,_,_⟩ := geometry16 lo
  have t := tipSpec r
  have insideP := tipMem t
  have deep := (b.sel.forest b.reg lo lt).1
  have ys : y ∈ depths G D (0+steps p) := depthStep b.reg
    (depth_mono b.reg D (by omega : 0+steps p+1 ≤ level k) (deep (b.mem a))) e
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
    have win := b.sel.unique b.reg lo h e (toBall r le) (toBall z' (Nat.zero_le _)) t
    have l := congrArg List.length win
    simp [steps,l] at pos
  have h : Meeting G T f a u y (tip p) p [tip p] (steps p) 0 :=
    ⟨b.cyc,same,b.out,b.sub hy,b.sub second,e,g,r,z,t⟩
  have := spaceMeet16 h b.reg col b.sel b.mem lo
    ((root_mem hy).2.1.trans (root_mem second).2.1.symm)
  unfold spacing at this
  omega
end Alpine.High
end

-- HighFare
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {k : ℕ} {U : Type} [Fintype U]
variable {n : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {col : G.Coloring (Fin 2)}
set_option maxHeartbeats 1000000 in
theorem fare16 (a : Arrivals G T f col U (reach k-1))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sel : HighChoice G col D S k)
    (anchor : Anchored G S k) (mem : ∀ r, f r ∈ S) (off : Disjoint T S)
    (lo : 25 ≤ k) (len : U → ℕ)
    (route : ∀ u, a.word u ∈ routes G T (len u) (f (a.pos u)) (a.root u))
    (level : ∀ u, 0 < len u ∧ Even (len u) ∧ len u < reach k-1) :
    (∑ u, lost (reach k-1) (len u)) + 3*2^(reach k-3) ≤ 2^(reach k-1)-1 := by
  have sep (u v) (ne : u ≠ v) : 2*spacing k ≤ len u + len v := by
    have h : Meeting G T f (a.pos u) (a.pos v) (a.root u) (a.root v)
        (a.word u) (a.word v) (len u) (len v) :=
      ⟨a.cyc,(inject16 a reg sel anchor mem off lo).ne ne,a.dis,a.mem u,a.mem v,
        a.spoke u,a.spoke v,route u,route v,a.ends u v⟩
    exact spaceMeet16 h reg col sel mem lo (a.color u v)
  have lev (u) : (len u = 2 ∨ 4 ≤ len u) ∧ len u < reach k-1 := by
    obtain ⟨_,⟨t,e⟩,_⟩ := level u
    omega

  obtain ⟨rad,_,_,_,_,_,_,_,cap⟩ := geometry16 lo
  have z : spacing k = (reach k+2)/2 := rfl
  have m := multi16 a reg sel anchor mem off lo
  have l := linkLoss (h:=reach k-1) len (fun u => (lev u).1) sep (m.trans cap)
    (by omega) (by omega) (by omega)
  rw [show reach k-1-2 = reach k-3 by omega] at l
  have eq : 2^(reach k-1) = 2^(reach k-3)*4 := by
    rw [show reach k-1 = reach k-3+2 by omega,pow_add]; rfl
  have : 0 < (2:ℕ)^(reach k-3) := by positivity
  omega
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
lemma Branch16.endpointCap (lo : 25 ≤ k)
    (sub : U ⊆ walks G col S T i (reach k-1)) (endp : ∀ p ∈ U, tip p = v) :
    U.card ≤ mult16 k := by
  obtain ⟨a,_⟩ := b.gather sub endp
  simpa using multi16 a b.reg b.sel b.anchor b.mem b.bank.off lo
lemma Branch16.allCap (lo : 25 ≤ k) :
    (walks G col S T i (reach k-1)).card ≤ mult16 k * (middle G col i D S T).card := by
  let W := walks G col S T i (reach k-1)
  let A := middle G col i D S T
  have inA : ∀ p ∈ W, tip p ∈ A :=
    fun p hp => b.positive lo hp
  have e := sum_fiberwise_of_maps_to inA (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at e
  change W.card ≤ mult16 k * A.card
  rw [← e,mul_comm]
  apply sum_le_card_nsmul
  intro v _
  exact b.endpointCap lo (filter_subset _ _) (fun _ hp => (mem_filter.mp hp).2)
lemma Branch16.lossCap (lo : 25 ≤ k) (color : col v = i)
    (sub : U ⊆ walks G col S T i (reach k-1)) (endp : ∀ p ∈ U, tip p = v) :
    (∑ p ∈ U, lost (reach k-1) (steps p)) + 3*2^(reach k-3) ≤ 2^(reach k-1)-1 := by
  let h := reach k-1
  let L := U.filter (fun p => steps p < h)
  have eq : ∑ p ∈ U, lost h (steps p) = ∑ p ∈ L, lost h (steps p) := by
    symm
    apply sum_subset (filter_subset _ _)
    intro w hw out
    have big : h ≤ steps w := le_of_not_gt (fun e => out (mem_filter.mpr ⟨hw,e⟩))
    simp [lost,Nat.sub_eq_zero_of_le big]
  have ls : L ⊆ U := filter_subset _ _
  obtain ⟨a,spec⟩ := b.gather (ls.trans sub) (fun _ hw => endp _ (ls hw))
  have lev (w : ↥L) : 0 < steps w.val ∧ Even (steps w.val) ∧ steps w.val < reach k-1 := by
    obtain ⟨word,root,r⟩ := spec w
    refine ⟨(b.word (sub (ls w.property))).1,?_,(mem_filter.mp w.property).2⟩
    have last : (a.word w).getLast? = some v := by
      rw [tipSpec r,word,endp _ (ls w.property)]
    have par := colorRoute col r last
    rw [color,root] at par
    exact ⟨steps w.val/2,by omega⟩
  have bound := fare16 a b.reg b.sel b.anchor b.mem b.bank.off lo
    (fun w => steps w.val) (fun w => (spec w).2.2) lev
  rw [eq,← sum_coe_sort L (fun p => lost h (steps p))]
  exact bound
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

-- HighMeet
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove
variable {V : Type} {G : SimpleGraph V} {S U : Finset V} {x y u v a b : V}
  {p q : List V} {i j k : ℕ}
def safeLocal (G : SimpleGraph V) (S U : Finset V) (k : ℕ) :=
  ∀ B ⊆ U, B.card ≤ 2*k+1 → (B.card ≤ k+1 ∨ marks G S B ≤ 2) → (inside G B).IsAcyclic
lemma meetLocal (h : safeLocal G S U k) (xy : G.Adj x y) (ys : y ∈ U) (vs : v ∈ U)
    (side : x = u ∧ y = v ∨ x = v ∧ y = u)
    (hp : p ∈ routes G U i x y) (hq : q ∈ routes G U j u v)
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
lemma tagLocal (h : safeLocal G S U k) (xy : G.Adj x y) (ys : y ∈ U) (vs : v ∈ U)
    (side : x = u ∧ y = v ∨ x = v ∧ y = u)
    (hp : p ∈ (ball G U k x y).filter (kept G S)) (hq : q ∈ (ball G U k u v).filter (kept G S))
    {t : V × V} (pt : accepts G S p t) (qt : accepts G S q t) : p = q := by
  obtain ⟨ph,pk⟩ := mem_filter.mp hp
  obtain ⟨qh,qk⟩ := mem_filter.mp hq
  obtain ⟨i,hi,pp⟩ := extract ph
  obtain ⟨j,hj,qq⟩ := extract qh
  have full := meetLocal h xy ys vs side pp qq hi hj (pt.2.1.trans qt.2.1.symm)
  by_cases m : marked G S t.1
  · cases i with
    | zero => exact full (.inl rfl)
    | succ i =>
      cases j with
      | zero => exact full (.inr (.inl rfl))
      | succ j =>
        have pa := pt.2.2 m (by rw [(shape pp ys).1];omega)
        have qa := qt.2.2 m (by rw [(shape qq vs).1];omega)
        have a := meetLocal h xy ys vs side (shorten pp).1 (shorten qq).1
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
end Alpine.High
end

-- HighSlots
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove
local instance (priority := high) {m : ℕ} : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
variable {n k j : ℕ} {G : SimpleGraph (Fin n)} {D U Y : Finset (Fin n)}
    {x y : Fin n} {p : List (Fin n)}
private lemma routeLift_HighSlots (sub : U ⊆ Y) (hp : p ∈ routes G U j x y) :
    p ∈ routes G Y j x y := by
  induction j generalizing x y p with
  | zero => exact hp
  | succ j ih =>
    obtain ⟨z,h,t⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp t
    obtain ⟨ne,g⟩ := mem_erase.mp h
    exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨ne,filter_subset_filter _ sub g⟩,
      mem_image.mpr ⟨q,ih hq,rfl⟩⟩
private lemma guardLift_HighSlots (sub : U ⊆ Y) (hp : p ∈ guarded G U Y k x y) :
    p ∈ fan G Y k x y := by
  obtain ⟨b,t⟩ := mem_filter.mp hp
  obtain ⟨j,l,a⟩ := extract b
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),routeLift_HighSlots sub a⟩,t⟩
private def localSlots_HighSlots (G : SimpleGraph (Fin n)) (U Y : Finset (Fin n)) :=
  U.biUnion fun a => (labels G Y a).image (Prod.mk a)
private lemma localCount_HighSlots (reg : ∀ x, (G.neighborSet x).ncard = 3) :
    (localSlots_HighSlots G U Y).card ≤ U.card + marks G Y U := by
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
private lemma localAccept_HighSlots (sub : U ⊆ Y) (hx : x ∈ U) (hy : y ∈ nbr G U x)
    (hp : p ∈ guarded G U Y k x y) :
    ∃ t, accepts G Y p t ∧ t ∈ localSlots_HighSlots G U Y := by
  obtain ⟨t,a⟩ := tag_exists (sub hx) (filter_subset_filter _ sub hy) (guardLift_HighSlots sub hp)
  obtain ⟨j,_,r⟩ := extract (mem_filter.mp hp).1
  have inside := (shape r (mem_filter.mp hy).1).2
  have m : t.1 ∈ U := by
    obtain ⟨w,e⟩ := List.getLast?_eq_some_iff.mp a.2.1
    exact inside (by simp [e])
  obtain ⟨u,_,h⟩ := mem_biUnion.mp a.1
  obtain ⟨v,hv,e⟩ := mem_image.mp h
  subst t
  exact ⟨_,a,mem_biUnion.mpr ⟨u,m,mem_image.mpr ⟨v,hv,rfl⟩⟩⟩
theorem limitedCapacity (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : U ⊆ Y) (h : safeLocal G Y U k) (x : Fin n) (hx : x ∈ U)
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
      ∃ t, accepts G Y p t ∧ t ∈ localSlots_HighSlots G U Y :=
    (mem_union.mp hp).elim (localAccept_HighSlots sub hx hy) (localAccept_HighSlots sub ys xy)
  let f (p : List (Fin n)) := if hp : p ∈ V then (ex p hp).choose else (x,y)
  have ok (p : List (Fin n)) (hp : p ∈ V) :
      accepts G Y p (f p) ∧ f p ∈ localSlots_HighSlots G U Y := by
    simp only [f,dif_pos hp]
    exact (ex p hp).choose_spec
  refine (card_le_card_of_injOn f (fun p hp => (ok p hp).2) ?_).trans (localCount_HighSlots reg)
  intro p hp q hq e
  have a := (ok p hp).1
  have b := (ok q hq).1
  rw [e] at a
  rcases mem_union.mp hp with g|g <;> rcases mem_union.mp hq with l|l
  · exact tagLocal h adj ys ys (.inl ⟨rfl,rfl⟩) g l a b
  · exact tagLocal h adj ys hx (.inr ⟨rfl,rfl⟩) g l a b
  · exact tagLocal h adj.symm hx ys (.inr ⟨rfl,rfl⟩) g l a b
  · exact tagLocal h adj.symm hx hx (.inl ⟨rfl,rfl⟩) g l a b
end Alpine.High
end

-- HighCost
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c m b : ℕ} {G : SimpleGraph (Fin n)} {D U A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)}
lemma uncapped (lo : 7600 ≤ m) : price18 m ≤ base16 m := by
  have pos : 0 < m := by omega
  have plus {i j : ℕ} (e : i+j=28) :
      Nat.log 2 (m^i)+Nat.log 2 (m^j) ≤ Nat.log 2 (m^28) := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity)).mpr
    rw [pow_add,← e,pow_add]
    exact Nat.mul_le_mul (Nat.pow_log_le_self _ (by positivity))
      (Nat.pow_log_le_self _ (by positivity))
  have g : 189 ≤ Nat.log 2 (m^16) := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity)).mpr
    exact le_trans (by decide : 2^189 ≤ 7600^16) (Nat.pow_le_pow_left lo 16)
  have f : 151 ≤ Nat.log 2 (m^12) := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by positivity)).mpr
    exact le_trans (by decide : 2^151 ≤ 7600^12) (Nat.pow_le_pow_left lo 12)
  have := plus (i:=12) (j:=16) rfl
  unfold base16 price18 fee18
  omega
lemma feeBig (rank : 19 ≤ k) (lo : 7600 ≤ m) : price18 m ≤ fee k m b := by
  have := uncapped lo
  unfold fee
  split_ifs <;> omega
lemma upperLarge (sz : 480000 ≤ m) : max 106 (price18 m) = price18 m :=
  max_eq_right (le_trans (by decide : 106 ≤ price18 480000) (price18Mono16 sz))
lemma smallPrice (sz : 480000 ≤ m) : 84*price18 m ≤ m := by
  let q := Nat.log 2 m
  have lo : 18 ≤ q := by
    have := Nat.log_mono_right (b:=2) (show 2^18 ≤ m by omega)
    rwa [Nat.log_pow (by decide)] at this
  have lin (p) (hp : 18 ≤ p) : 84*(28*(p+1)) ≤ 2^p := by
    induction p,hp using Nat.le_induction with
    | base => decide
    | succ i ge ih => rw [pow_succ];omega
  have up : price18 m ≤ upper18 q := fee18_top (Nat.lt_pow_succ_log_self (by decide) _)
  have := (lin q lo).trans (Nat.pow_log_le_self _ (by omega : m ≠ 0))
  unfold upper18 fee18 at up
  omega
lemma nearShift {s : ℕ} (sz : 800 ≤ m) (close : 41*m ≤ 42*s) :
    price18 m ≤ price18 s + 1 := by
  apply shift sz (by omega)
  · intro _; exact ratio (by omega) (by decide : 0 < 41) close (by decide)
  · intro _; exact ratio (by omega) (by decide : 0 < 41) close (by decide)
  · intro _; exact ratio (by omega) (by decide : 0 < 41) close (by decide)
structure HighCost (G : SimpleGraph (Fin n)) (D A : Finset (Fin n)) (c : ℕ) : Prop where
  size : 480000 ≤ D.card
  sub : A ⊆ D
  half : 2*A.card ≤ D.card
  cut : inward G D A ≤ c
  charge : boundary G A + price18 (D.card-A.card) + 1 ≤ max (price18 D.card) (price18 (D.card-A.card)+1) + 2*c
  exits : cross G A Dᶜ + price18 (D.card-A.card) + 1 ≤ max (price18 D.card) (price18 (D.card-A.card)+1) + c
  min : 7600 ≤ A.card → price18 A.card < boundary G A
  low : 760 ≤ A.card → 59 < boundary G A
  tiny : 165 ≤ A.card → 45 < boundary G A
lemma highCost (s : Seed col U) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (eq : D = sat G U) (rank : 19 ≤ rank16 col D) (size : 480000 ≤ D.card)
    (sub : A ⊆ D) (pos : 0 < A.card) (half : 2*A.card ≤ D.card)
    (cut : inward G D A ≤ c) : HighCost G D A c := by
  have ud : U ⊆ D := eq.symm ▸ subSat
  have um := card_le_card ud
  have cap : price16 col U ≤ price18 D.card :=
    (topFee.trans (max_le_max le_rfl (price18Mono16 um))).trans_eq (upperLarge size)
  have bud := s.budget reg
  rw [← eq] at bud
  have small := smallPrice size
  have comp {V : Finset (Fin n)} (vs : V ⊆ D) (big : 165 ≤ V.card) (sm : V.card < U.card) :
      fee (rank16 col D) V.card (q16 col V / 5) < boundary G V := by
    rw [eq] at vs ⊢
    exact s.compare reg vs big sm
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  have ext := exitEq G sub
  unfold inward at cut ext
  rw [de] at cut ext
  have exits : cross G A Dᶜ + price18 (D.card-A.card) + 1 ≤ max (price18 D.card) (price18 (D.card-A.card)+1) + c := by
    have len := card_sdiff_add_card_eq_card sub
    by_cases sm : (D \ A).card < U.card
    · have cmp := (feeBig rank (by omega : 7600 ≤ (D \ A).card)).trans_lt
        (comp sdiff_subset (by omega) sm)
      rw [card_sdiff_of_subset sub] at cmp
      have := splitCut reg sub
      omega
    have l := card_sdiff_add_card_inter U A
    have l' := card_le_card (show U ∩ A ⊆ A from inter_subset_right)
    have old := s.cut
    have dec := deltaCut reg eq sub
    have mon := price18Mono16 (Nat.sub_le D.card A.card)
    by_cases shrink : (U \ A).card < U.card
    · have cmp := (feeBig rank (by omega : 7600 ≤ (U \ A).card)).trans_lt
        (comp (sdiff_subset.trans ud) (by omega) shrink)
      have := nearShift (m:=D.card) (s:=(U \ A).card) (by omega) (by omega)
      omega
    have e := eq_of_subset_of_card_le (show U \ A ⊆ U from sdiff_subset) (le_of_not_gt shrink)
    have off : A \ U = A := by
      ext x
      have f (m : x ∈ U) : x ∉ A :=
        (mem_sdiff.mp (show x ∈ U \ A by rwa [e])).2
      simp;tauto
    rw [e,off] at dec
    omega
  have smallA : A.card < U.card := by omega
  refine ⟨size,sub,half,by unfold inward;rw [de];exact cut,by omega,exits,?_,?_,?_⟩
  · intro big
    exact (feeBig rank big).trans_lt (comp sub (by omega) smallA)
  · intro big
    refine lt_of_le_of_lt ?_ (comp sub (by omega) smallA)
    clear * - rank big
    unfold fee
    split_ifs <;> omega
  · intro big
    refine lt_of_le_of_lt ?_ (comp sub big smallA)
    have := lowRange A.card
    clear * - rank this
    unfold fee
    split_ifs <;> omega
end Alpine.High
end

-- HighGrow
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p : List (Fin n)} {v : Fin n}
variable [Nonempty (Fin n)] {U : Finset (List (Fin n))}
    (b : Branch16 G col D S T i k d f)
include b
theorem Branch16.totalLoss (lo : 25 ≤ k) :
    (∑ p ∈ walks G col S T i (reach k-1), escapes G T p * lost (reach k-1) (steps p)) +
      farLinks G col i S T * (3*2^(reach k-3)) ≤ farLinks G col i S T * (2^(reach k-1)-1) := by
  let W := walks G col S T i (reach k-1)
  let B := T \ roots G col i S
  let F (v) := (nbr G Tᶜ v).card
  let L (p : List (Fin n)) := lost (reach k-1) (steps p)
  have incl (p) (hp : p ∈ W) : tip p ∈ B := by
    obtain ⟨m,e⟩ := mem_sdiff.mp (b.positive lo hp)
    exact mem_sdiff.mpr ⟨(mem_inter.mp m).2,e⟩
  have split := sum_fiberwise_of_maps_to incl (fun p => escapes G T p * L p)
  change (∑ p ∈ W, escapes G T p * L p) + (∑ v ∈ B, F v) * (3*2^(reach k-3)) ≤
      (∑ v ∈ B, F v) * (2^(reach k-1)-1)
  rw [← split,sum_mul,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro v hv
  let U := W.filter (fun p => tip p = v)
  have eq (p) (hp : p ∈ U) : tip p = v := (mem_filter.mp hp).2
  have factorOut : ∑ p ∈ U, escapes G T p * L p = F v * ∑ p ∈ U, L p := by
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have := degreeSplit b.reg T v
    rw [escapes,eq p hp,show 3-(nbr G T v).card = F v by unfold F;omega]
  rw [factorOut,← mul_add]
  by_cases zero : F v = 0
  · simp [zero]
  have color : col v = i := by
    by_contra ne
    obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    obtain ⟨out,e⟩ := mem_filter.mp hw
    exact mem_compl.mp out (b.bank.closed v (mem_sdiff.mp hv).1 ne w e)
  exact Nat.mul_le_mul_left _ (b.lossCap lo color (filter_subset _ _) eq)
theorem Branch16.lower (lo : 25 ≤ k) :
    3*(k-d)*(2^(reach k-1)-1) + (3*2^(reach k-3)) * farLinks G col i S T ≤
      (walks G col S T i (reach k-1)).card := by
  have total := budget b.reg b.sub (reach k-1)
  rw [b.bank.firstSteps b.reg rfl,add_mul] at total
  have loss := b.totalLoss lo
  rw [mul_comm ((3*2^(reach k-3)))]
  unfold walks farLinks at *
  omega
end Alpine.High
end

-- HighEndpoints
namespace Alpine.High
open Grove Canopy
def base16W (k : ℕ) := 3*(2^(reach k-1)-1)
def gain16W (k : ℕ) := 3*2^(reach k-3)
def est16W (k c : ℕ) := base16W k + gain16W k * (c-k)
def suff16W (k c a : ℕ) := 2^(2*c+367)*(mult16 k)^28 ≤ a^28
instance (k c a : ℕ) : Decidable (suff16W k c a) := by unfold suff16W;infer_instance
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
lemma big16W {k c e a : ℕ} (size : 2*c+367 ≤ 28*e) (vol : mult16 k * 2^e ≤ a) :
    suff16W k c a := by
  unfold suff16W
  apply le_trans _ (Nat.pow_le_pow_left vol 28)
  rw [mul_pow,← pow_mul,mul_comm (mult16 k ^ 28),mul_comm e]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) size)
def ends16W (k : ℕ) := suff16W k (k+22) (base16W k) ∧
  suff16W k (3*k-3) (est16W k (3*k-3))
instance (k : ℕ) : Decidable (ends16W k) := by unfold ends16W;infer_instance
set_option maxHeartbeats 2600000 in
set_option maxRecDepth 3500 in
lemma twoEnds16W {k : ℕ} (lo : 52 ≤ k) : ends16W k := by
  by_cases sm : k < 100
  · have all : ∀ i : Fin 48, ends16W (i.val+52) := by decide
    have := all ⟨k-52,by omega⟩
    simpa only [Nat.sub_add_cancel lo] using this
  have r : reach k = 18+(k+3)/4 := if_neg sm
  have m : mult16 k = k := if_neg sm
  constructor
  · apply big16W (e:=k/8+12) (by omega)
    rw [m,base16W]
    have a := Nat.mul_le_mul_right (2^(k/8+12)) (Canopy.scale8 k)
    rw [← pow_add] at a
    have e := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show k/8+3+(k/8+12)+1 ≤ reach k-1 by omega)
    rw [pow_succ] at e
    have : 0 < (2:ℕ)^(k/8+3+(k/8+12)) := by positivity
    omega
  apply big16W (e:=reach k-3) (by omega)
  rw [m,est16W,gain16W,mul_comm k]
  exact le_trans (Nat.mul_le_mul_left _ (show k ≤ 3*k-3-k by omega))
    (le_trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))) (Nat.le_add_left _ _))
end Alpine.High

-- HighDescend
namespace Alpine.High
open Grove Canopy
variable {k c t : ℕ}
set_option maxRecDepth 3500 in
lemma prev16W (hi : k+22 ≤ c) (h : suff16W k (c+1) (est16W k (c+1))) :
    suff16W k c (est16W k c) := by
  have b : 22*est16W k (c+1) ≤ 23*est16W k c := by
    unfold est16W
    rw [show c+1-k=c-k+1 by omega,mul_add (gain16W k),mul_one]
    have := Nat.mul_le_mul_left (gain16W k) (show 22 ≤ c-k by omega)
    rw [mul_comm _ 22] at this
    omega
  unfold suff16W at h ⊢
  rw [show 2*(c+1)+367=2*c+367+2 by omega,pow_add,mul_right_comm] at h
  have p := Nat.pow_le_pow_left b 28
  rw [mul_pow,mul_pow] at p
  have s := Nat.mul_le_mul_right (est16W k c ^ 28) (show 23^28 ≤ (22:ℕ)^28*2^2 by decide)
  have f := ((Nat.mul_le_mul_left (22^28) h).trans p).trans s
  rw [← mul_assoc,mul_right_comm (22^28)] at f
  exact Nat.le_of_mul_le_mul_left f (by positivity)
set_option maxRecDepth 3500 in
lemma fullCost16W (lo : 52 ≤ k) (lim : c ≤ 3*k-3) :
    suff16W k c (est16W k c) := by
  obtain ⟨low,top⟩ := twoEnds16W lo
  by_cases sm : c ≤ k+22
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 2*c+367 ≤ 2*(k+22)+367))).trans
      (low.trans (Nat.pow_le_pow_left (Nat.le_add_right _ _) 28))
  suffices h : ∀ i, k+22 ≤ i → i ≤ 3*k-3 → suff16W k i (est16W k i) from h c (by omega) lim
  intro i hi le
  induction le using Nat.decreasingInduction with
  | self => exact top
  | of_succ j _ ih => exact prev16W hi (ih (by omega))
set_option maxRecDepth 3500 in
lemma fullPrice16W (lo : 52 ≤ k) (lim : c ≤ 3*k-3) (big : est16W k c ≤ mult16 k*t) :
    7600 ≤ t ∧ 2*c+27 ≤ price18 t := by
  have cap := (geometry16 (by omega : 25 ≤ k)).2.2.1
  have f := (fullCost16W lo lim).trans (Nat.pow_le_pow_left big 28)
  rw [mul_pow,mul_comm (mult16 k^28)] at f
  have bound := Nat.le_of_mul_le_mul_right f (by positivity)
  have := Nat.log_mono_right (b:=2) bound
  rw [Nat.log_pow (by decide)] at this
  unfold price18 fee18
  refine ⟨?_,by omega⟩
  by_contra! h
  have e := (Nat.pow_le_pow_right (by decide : 0 < 2) (show 367 ≤ 2*c+367 by omega)).trans
    (bound.trans (Nat.pow_le_pow_left (show t ≤ 7599 by omega) 28))
  exact (by decide : ¬ (2:ℕ)^367 ≤ 7599^28) e
end Alpine.High

-- HighLimits
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F q : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def min16W (k c : ℕ) := base16W k + gain16W k * max (c-k) ((c-2)/2)
lemma minimize16W (lo : 25 ≤ k) (p : 0 < q) (a : c ≤ k+F) (b : c ≤ 3*q+2*F) :
    min16W k c ≤ 3*q*(2^(reach k-1)-1)+gain16W k*F := by
  have rad := (geometry16 lo).1
  have inc : 2*gain16W k ≤ base16W k := by
    have e : 2^(reach k-1) = 2^(reach k-3)*4 := by
      rw [show reach k-1=reach k-3+2 by omega,pow_add]; rfl
    have : 0 < (2:ℕ)^(reach k-3) := by positivity
    unfold gain16W base16W
    omega
  have le : max (c-k) ((c-2)/2) ≤ 2*(q-1)+F := by omega
  have h := Nat.mul_le_mul_left (gain16W k) le
  rw [mul_add,← mul_assoc,mul_comm (gain16W k) 2] at h
  have t := Nat.mul_le_mul_right (q-1) inc
  have e : 3*q*(2^(reach k-1)-1) = base16W k + base16W k*(q-1) := by
    conv_lhs => rw [show q = 1+(q-1) by omega]
    unfold base16W
    ring
  unfold min16W
  omega
end Alpine.High
end

-- HighTop
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r : ℕ} {G : SimpleGraph (Fin n)} {D U S T A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
structure Upper (G : SimpleGraph (Fin n)) (col : G.Coloring (Fin 2))
    (D S T : Finset (Fin n)) (i : Fin 2) (k d p r c : ℕ) : Prop where
  choice : HighChoice G col D S k
  seed : ∃ U, Seed col U ∧ D = sat G U
  anchor : Anchored G S k
  shore : Shore G col D S T i k d
  data : Data G D (core18 G col i D S T) k d (farLinks G col i S T) p r c
  cost : HighCost G D (core18 G col i D S T) c
  step : p = 3*(k-d) + farLinks G col i S T
  limit : k ≤ rankLimit D.card
theorem upperWitness (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (h : remaining16 col U S T i k d) (lo : 19 ≤ k) :
    ∃ p r c, Upper G col (sat G U) S T i k d p r c := by
  obtain ⟨s,eq,anc,⟨f,_,_,kind⟩,_,shore,data,full,_,ranges⟩ := h
  have dep : S ⊆ depths G (sat G U) (level k) := by
    rcases kind with (a|⟨a,_⟩|⟨_,a,_⟩)|⟨a,_⟩
    · exact a
    all_goals omega
  rcases ranges with ⟨_,a,_⟩|⟨_,a,_⟩|⟨_,size,lim⟩
  · omega
  · omega
  exact ⟨_,_,_,⟨eq,dep,no⟩,⟨U,s,rfl⟩,anc,shore,data,
    highCost s reg rfl (by omega) size data.subset data.pos data.half data.cut,
    full (by omega),lim⟩
theorem Upper.volume [Nonempty (Fin n)] (b : Upper G col D S T i k d p r c)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 25 ≤ k) :
    min16W k c ≤ mult16 k * (core18 G col i D S T).card := by
  obtain ⟨inst,f,eq,cyc⟩ := b.anchor.ring
  let a : Branch16 G col D S T i k d f := ⟨reg,b.choice,b.anchor,b.shore,eq,cyc⟩
  have pos := b.shore.surplus
  have low := minimize16W (q:=k-d) lo (by omega) b.data.one b.data.two
  exact ((low.trans (a.lower lo)).trans (a.allCap lo)).trans
    (Nat.mul_le_mul_left _ (card_le_card subset_union_left))
theorem below52 [Nonempty (Fin n)] (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (h : remaining16 col U S T i k d) : k ≤ 51 := by
  by_contra! lo
  obtain ⟨p,r,c,b⟩ := upperWitness reg no h (by omega)
  let A := core18 G col i (sat G U) S T
  have lower : est16W k c ≤ min16W k c :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_max_left _ _)) _
  obtain ⟨sz,pay⟩ := fullPrice16W lo b.data.small (lower.trans (b.volume reg (by omega)))
  have := b.cost.min sz
  have := b.cost.charge
  have := shift28 (s:=(sat G U).card-A.card) (by have := b.cost.size;omega :
    800 ≤ (sat G U).card) (by have := b.cost.half;unfold A;omega)
  unfold A at this
  omega
end Alpine.High
end

-- HighChange
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r : ℕ} {G : SimpleGraph (Fin n)} {D U S T A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma HighCost.near (h : HighCost G D A c) (size : 42*A.card ≤ D.card) :
    boundary G A ≤ 2*c ∧ cross G A Dᶜ ≤ c := by
  have := nearShift (m:=D.card) (s:=D.card-A.card) (by have := h.size;omega) (by omega)
  have := h.exits
  have := h.charge
  omega
private lemma fold_HighChange {z : Prop} [Decidable z] {a b k : ℕ}
    (lo : a ≤ k) (hi : b ≤ k) : (if z then a else b) ≤ k := by
  split <;> assumption
private lemma size25_HighChange {m : ℕ} (a : k ≤ rankLimit m) (lo : 25 ≤ k) :
    50000000 ≤ m ∧ (31 ≤ k → 1073741824 ≤ m) := by
  constructor
  · by_contra! h
    have le : rankLimit m ≤ 24 := by
      rw [rankLimit,if_pos h]
      repeat' refine fold_HighChange (by decide) ?_
      decide
    omega
  intro hi
  by_contra! h
  have le : rankLimit m ≤ 29 := by
    rw [rankLimit,if_pos h]
    repeat' refine fold_HighChange (by decide) ?_
    decide
  omega
set_option maxRecDepth 3500 in
lemma Upper.change (b : Upper G col D S T i k d p r c) (lo : 25 ≤ k) (hi : k ≤ 51) :
    42*((core18 G col i D S T).card + 150) ≤ D.card := by
  let A := core18 G col i D S T
  have h : HighCost G D A c := b.cost
  change 42*(A.card+150) ≤ D.card
  by_contra! big
  obtain ⟨size,more⟩ := size25_HighChange b.limit lo
  have cap := b.data.small
  have half := h.half
  have eq := shift28 (m:=D.card) (s:=D.card-A.card) (by omega) (by omega)
  have cmp := h.min (by omega)
  have huge : 2^(2*c+367) ≤ A.card^28 := by
    by_cases sm : k ≤ 30
    · exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*c+367 ≤ 541 by omega)).trans
        (le_trans (by rw [show 541 = 180+180+181 by decide,pow_add,pow_add]; decide : 2^541 ≤ 1100000^28)
           (Nat.pow_le_pow_left (by omega : 1100000 ≤ A.card) 28))
    have := more (by omega)
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show 2*c+367 ≤ 667 by omega)).trans
      (le_trans (by rw [show 667 = 222+222+223 by decide,pow_add,pow_add]; decide : 2^667 ≤ 25000000^28)
        (Nat.pow_le_pow_left (by omega : 25000000 ≤ A.card) 28))
  have := Nat.log_mono_right (b:=2) huge
  rw [Nat.log_pow (by decide)] at this
  have lower : Nat.log 2 (A.card^28)-340 ≤ price18 A.card :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have := h.charge
  omega
lemma inwardBound (h : HighCost G D A c) : cross G A (D \ A) ≤ c := by
  have e := h.cut
  unfold inward at e
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
    Subsingleton.elim _ _
  rw [de] at e
  exact e
lemma includeExits (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (s : Seed col U) (eq : D = sat G U) (rank : 19 ≤ rank16 col D)
    (h : HighCost G D A c) (pos : 0 < A.card)
    (room : 42*(A.card+c) ≤ D.card) :
    cross G A Dᶜ + cross G A (D \ (A ∪ depths G D 1)) ≤ c := by
  let Z := D \ (A ∪ depths G D 1)
  let Y := Z.filter fun x => 0 < (nbr G A x).card
  let B := A ∪ Y
  let E := D \ B
  have xd : Z ⊆ D := sdiff_subset
  have yz : Y ⊆ Z := filter_subset _ _
  have sub : B ⊆ D := union_subset h.sub (yz.trans xd)
  have diff : Disjoint A Z := disjoint_sdiff_self_right.mono_left subset_union_left
  have dj := diff.mono_right yz
  have crossEq : cross G A Z = cross G A Y := by
    rw [swapCross,swapCross G A Y]
    symm
    apply sum_subset yz
    intro x hx out
    exact Nat.eq_zero_of_not_pos fun p => out (mem_filter.mpr ⟨hx,p⟩)
  have charge : Y.card ≤ cross G A Y := by
    rw [swapCross]
    have e : (∑ _x ∈ Y, (1:ℕ)) = Y.card := by simp
    rw [← e]
    exact sum_le_sum fun x hx => (mem_filter.mp hx).2
  have split : Y ∪ E = D \ A := by
    ext x
    have d := fun m : x ∈ Y => xd (yz m)
    have a := fun m : x ∈ A => disjoint_left.mp dj m
    simp [E,B];tauto
  have ye : Disjoint Y E := disjoint_sdiff_self_right.mono_left subset_union_right
  have cuts := inwardBound h
  rw [← split,splitCross G _ ye] at cuts
  have size : 42*B.card ≤ D.card := by
    unfold B; rw [card_union_of_disjoint dj]; omega
  have a : 0 < B.card := pos.trans_le (card_le_card subset_union_left)
  have h' := highCost s reg eq rank h.size sub a (by omega) (le_refl _)
  have cmp := (h'.near size).2
  have de : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
  unfold inward at cmp
  rw [de] at cmp
  have cost : cross G Y E ≤ cross G Y Dᶜ := by
    apply sum_le_sum
    intro x hx
    have m := yz hx
    have no : (nbr G D x).card ≠ 3 := fun e => (mem_sdiff.mp m).2
      (mem_union_right _ (mem_filter.mpr ⟨xd m,e⟩))
    have ea : Disjoint A E := disjoint_sdiff_self_right.mono_left subset_union_left
    have low : (nbr G A x).card + (nbr G E x).card ≤ (nbr G D x).card := by
      rw [← nb_union G x ea]
      exact card_le_card (filter_subset_filter _ (union_subset h.sub sdiff_subset))
    have := degreeSplit reg D x
    have : 0 < (nbr G A x).card := (mem_filter.mp hx).2
    omega
  change cross G B Dᶜ ≤ cross G B E at cmp
  unfold B at cmp
  rw [splitLeft G _ dj,splitLeft G _ dj] at cmp
  change cross G A Dᶜ + cross G A Z ≤ c
  omega
end Alpine.High
end

-- HighStrip
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r : ℕ} {G : SimpleGraph (Fin n)} {D U S T A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def loss (c f j : ℕ) := (2^j-1)*c+(2^(j-2)-1)*f
lemma firstLayer (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ D)
    (ex : cross G A Dᶜ ≤ c) :
    A.card ≤ (A ∩ depths G D 1).card + c := by
  have h := singleLoss reg sub 0
  rw [depths,inter_eq_left.mpr sub,union_eq_right.mpr sub] at h
  norm_num at h
  omega
lemma stripTwice (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : A ⊆ D)
    (ex : cross G A Dᶜ + cross G A (D \ (A ∪ depths G D 1)) ≤ c)
    (j : ℕ) (links : ∀ i < j, cross G A (D \ (A ∪ depths G D i)) ≤ F) :
    A.card ≤ (A ∩ depths G D j).card + loss c F j := by
  have one := firstLayer reg sub (show cross G A Dᶜ ≤ c by omega)
  have step (i : ℕ) :
      2*(A ∩ depths G D i).card ≤ (A ∩ depths G D (i+1)).card + A.card +
        (cross G A Dᶜ + cross G A (D \ (A ∪ depths G D i))) := by
    have e : (A ∪ depths G D i)ᶜ = Dᶜ ∪ (D \ (A ∪ depths G D i)) := by
      have sub' : A ∪ depths G D i ⊆ D := union_subset sub (depth_bounds reg D _).1
      ext; simp; grind
    have h := singleLoss reg sub i
    rw [e,splitCross G A (disjoint_compl_left.mono_right sdiff_subset)] at h
    exact h
  have two := step 1
  suffices h : ∀ i, ∀ _ : i+2 ≤ j, A.card ≤ (A ∩ depths G D (i+2)).card +
      (2^(i+2)-1)*c + (2^i-1)*F by
    cases j with
    | zero => simp [depths,inter_eq_left.mpr sub,loss]
    | succ j =>
      cases j with
      | zero => simpa [loss] using one
      | succ j => simpa [loss,add_assoc] using h j le_rfl
  intro i
  induction i with
  | zero =>
    intro _
    norm_num at two ⊢
    omega
  | succ i ih =>
    intro hi
    have old := ih (by omega)
    have next := step (i+2)
    have := links (i+2) (by omega)
    have eq (j t : ℕ) : (2^(j+1)-1)*t = 2*((2^j-1)*t)+t := by
      have z : 2^(j+1)-1 = 2*(2^j-1)+1 := by
        have : 0 < (2:ℕ)^j := by positivity
        rw [pow_succ]; omega
      rw [z,add_mul,mul_assoc,one_mul]
    rw [show i.succ+2=i+2+1 by omega,eq (i+2) c,eq i F]
    omega
lemma shallowLinks16 (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (_s : Shore G col D S T i k d) (deep : S ⊆ depths G D (level k))
    (eq : A = core18 G col i D S T) {j : ℕ} (hj : j+2 ≤ level k) :
    cross G A (D \ (A ∪ depths G D j)) ≤ farLinks G col i S T := by
  let R := roots G col i S
  let Z := D \ (A ∪ depths G D j)
  let L := middle G col i D S T
  have dep : R ⊆ depths G D (j+1) :=
    roots_in reg (deep.trans (depth_mono reg D hj))
  have sub : A ⊆ L ∪ R := by
    rw [eq]
    exact union_subset_union Subset.rfl ((filter_subset _ _).trans inter_subset_left)
  have out : Z ⊆ Tᶜ := by
    intro x h
    obtain ⟨xd,off⟩ := mem_sdiff.mp h
    refine mem_compl.mpr fun xt => off ?_
    by_cases xr : x ∈ R
    · exact mem_union_right _ (depth_mono reg D (by omega : j ≤ j+1) (dep xr))
    have xl : x ∈ L := mem_sdiff.mpr ⟨mem_inter.mpr ⟨xd,xt⟩,xr⟩
    exact mem_union_left _ (eq.symm ▸ (mem_union_left (doubleRoot G (localRoots G col i D S) L) xl))
  have zero : cross G R Z = 0 := by
    apply sum_eq_zero
    intro x xr
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y h
    obtain ⟨m,e⟩ := mem_filter.mp h
    exact (mem_sdiff.mp m).2 (mem_union_right _ (depthStep reg (dep xr) e))
  have dj : Disjoint L R := disjoint_sdiff_self_left
  refine le_trans (crossSub G sub (Subset.rfl : Z ⊆ Z)) ?_
  rw [splitLeft G Z dj,zero,add_zero]
  exact crossSub G (sdiff_subset_sdiff inter_subset_right Subset.rfl) out
end Alpine.High
end

-- HighLayers
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n j c : ℕ} {G : SimpleGraph (Fin n)} {D A U V X : Finset (Fin n)} {x : Fin n}
def tier (G : SimpleGraph (Fin n)) (D A : Finset (Fin n)) (j : ℕ) :=
  (A ∩ depths G D j) \ depths G D (j+1)
lemma tier_in (h : x ∈ tier G D A j) :
    x ∈ A ∧ x ∈ depths G D j ∧ x ∉ depths G D (j+1) := by
  obtain ⟨m,e⟩ := mem_sdiff.mp h
  exact ⟨(mem_inter.mp m).1,(mem_inter.mp m).2,e⟩
lemma tier_low (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (h : x ∈ tier G D A j) : (nbr G (depths G D j) x).card ≤ 2 := by
  have ⟨_,m,e⟩ := tier_in h
  have := smallNbr reg (depths G D j) x
  by_contra! p
  exact e (mem_filter.mpr ⟨m,by omega⟩)
def deficit (G : SimpleGraph (Fin n)) (D A : Finset (Fin n)) (j : ℕ) :=
  2*(tier G D A j).card - cross G (tier G D A j) (tier G D A (j+1))
def extra (G : SimpleGraph (Fin n)) (D A : Finset (Fin n)) (j : ℕ) :=
  cross G (tier G D A j) (depths G D j)ᶜ - (tier G D A j).card
lemma degreeSum (reg : ∀ x, (G.neighborSet x).ncard = 3) (D X : Finset (Fin n)) :
    cross G X D + cross G X Dᶜ = 3*X.card := by
  rw [← splitCross _ _ disjoint_compl_right,union_compl]
  simp [cross,degree reg,mul_comm]
lemma tier_count (reg : ∀ x, (G.neighborSet x).ncard = 3) (D A : Finset (Fin n)) (j : ℕ) :
    let X := tier G D A j
    let Y := tier G D A (j+1)
    cross G X (depths G D j)ᶜ = X.card+extra G D A j ∧
    cross G X Y + deficit G D A j = 2*X.card ∧
    extra G D A j ≤ deficit G D A j := by
  intro X Y
  have small : cross G X (depths G D j) ≤ 2*X.card := by
    rw [mul_comm]
    exact sum_le_card_nsmul _ _ _ (fun _ m => tier_low reg m)
  have := degreeSum reg (depths G D j) X
  have := crossSub G (Subset.refl X) (show Y ⊆ depths G D j from
    fun _ m => depth_mono reg D (by omega : j ≤ j+1) (tier_in m).2.1)
  unfold extra deficit
  change cross G X (depths G D j)ᶜ = X.card+(cross G X (depths G D j)ᶜ-X.card) ∧
    cross G X Y+(2*X.card-cross G X Y)=2*X.card ∧
      cross G X (depths G D j)ᶜ-X.card ≤ 2*X.card-cross G X Y
  omega
lemma tier_drop (reg : ∀ x, (G.neighborSet x).ncard = 3) (D A : Finset (Fin n)) (j : ℕ) :
    (A ∩ depths G D j) \ tier G D A j = A ∩ depths G D (j+1) := by
  ext v
  have h := fun m : v ∈ depths G D (j+1) => depth_mono reg D (Nat.le_succ j) m
  simp only [tier,mem_sdiff,mem_inter]
  tauto
lemma tier_volume (reg : ∀ x, (G.neighborSet x).ncard = 3) (D A : Finset (Fin n)) (j : ℕ) :
    (A ∩ depths G D j).card = (A ∩ depths G D (j+1)).card + (tier G D A j).card := by
  rw [← tier_drop reg,card_sdiff_add_card_eq_card (show tier G D A j ⊆ _ from sdiff_subset)]
lemma layer_save (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : X ⊆ A) (inD : A ⊆ D) :
    boundary G (A \ X) + cross G X Dᶜ ≤ boundary G A + cross G X (A \ X) := by
  have eq := splitCut reg sub
  have dj : Disjoint (A \ X) Dᶜ := disjoint_compl_right.mono_left (sdiff_subset.trans inD)
  have le : cross G X (A \ X)+cross G X Dᶜ ≤ boundary G X := by
    rw [← splitCross _ _ dj,outsideEdges]
    exact crossSub G Subset.rfl (union_subset (fun _ m => mem_compl.mpr (mem_sdiff.mp m).2)
      (compl_subset_compl.mpr (sub.trans inD)))
  omega
lemma tier_cut (reg : ∀ x, (G.neighborSet x).ncard = 3) (D A : Finset (Fin n)) (j : ℕ) :
    boundary G (A ∩ depths G D (j+1)) + deficit G D A j + extra G D A j ≤
      boundary G (A ∩ depths G D j)+(tier G D A j).card := by
  have h := layer_save reg (show tier G D A j ⊆ A ∩ depths G D j from sdiff_subset)
    inter_subset_right
  rw [tier_drop reg] at h
  have eq : cross G (tier G D A j) (A ∩ depths G D (j+1)) =
      cross G (tier G D A j) (tier G D A (j+1)) := by
    refine sum_congr rfl fun x hx => congrArg card ?_
    ext v
    exact ⟨fun m => mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp m).1,
      fun e => (tier_in hx).2.2 (depthStep reg e (mem_filter.mp m).2.symm)⟩,(mem_filter.mp m).2⟩,
      fun m => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp m).1).1,(mem_filter.mp m).2⟩⟩
  obtain ⟨_,_,_⟩ := tier_count reg D A j
  omega
end Alpine.High
end

-- HighFamily
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n j c : ℕ} {G : SimpleGraph (Fin n)} {D A U V X : Finset (Fin n)} {x : Fin n}
def full (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :=
  X.filter fun x => (nbr G Y x).card = 2
def singly (G : SimpleGraph (Fin n)) (X D : Finset (Fin n)) :=
  X.filter fun x => (nbr G Dᶜ x).card = 1
def children (G : SimpleGraph (Fin n)) (X Y : Finset (Fin n)) :=
  Y.filter fun y => 0 < (nbr G X y).card
lemma childCap (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (xs : X ⊆ tier G D A j) (ys : U ⊆ tier G D A (j+1)) (h : x ∈ X) :
    (nbr G U x).card ≤ 2 := by
  have sub : U ⊆ depths G D j :=
    fun _ m => depth_mono reg D (Nat.le_succ j) (tier_in (ys m)).2.1
  exact (card_le_card (filter_subset_filter _ sub)).trans (tier_low reg (xs h))
lemma missing (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (xs : X ⊆ tier G D A j) (ys : U ⊆ tier G D A (j+1)) :
    cross G X U ≤ X.card + (full G X U).card := by
  have upper : cross G X U ≤ X.card+(full G X U).card := by
    have e : X.card = ∑ _x ∈ X, (1:ℕ) := by simp
    rw [full,card_filter,e,← sum_add_distrib]
    apply sum_le_sum
    intro x h
    have := childCap reg xs ys h
    split <;> omega
  omega
lemma manyParents (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : X ⊆ tier G D A j) :
    X.card ≤ cross G X (depths G D j)ᶜ ∧
    cross G X (depths G D j)ᶜ ≤ X.card + extra G D A j := by
  have low (P : Finset (Fin n)) (m : P ⊆ tier G D A j) :
      P.card ≤ cross G P (depths G D j)ᶜ := by
    have le : cross G P (depths G D j) ≤ P.card*2 :=
      sum_le_card_nsmul _ _ _ (fun _ t => tier_low reg (m t))
    have := degreeSum reg (depths G D j) P
    omega
  refine ⟨low _ sub,?_⟩
  have := low (tier G D A j \ X) sdiff_subset
  have e := (tier_count reg D A j).1
  rw [← sdiff_union_of_subset sub,splitLeft _ _ disjoint_sdiff_self_left] at e
  rw [sdiff_union_of_subset sub] at e
  have := card_sdiff_add_card_eq_card sub
  omega
lemma incidence (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (p : X ⊆ (depths G D j)ᶜ) (m : U ⊆ tier G D A j) :
    cross G X U ≤ U.card + extra G D A j := by
  rw [swapCross]
  exact (crossSub G Subset.rfl p).trans (manyParents reg m).2
lemma siblings (reg : ∀ x, (G.neighborSet x).ncard = 3) (D A : Finset (Fin n)) (j : ℕ) :
    let Z := tier G D A j
    let B := Z \ singly G Z (depths G D j)
    B.card ≤ extra G D A j := by
  intro Z B
  have sub : B ⊆ Z := sdiff_subset
  have e : B.card*2 ≤ cross G B (depths G D j)ᶜ := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x m
    obtain ⟨z,out⟩ := mem_sdiff.mp m
    have ne : (nbr G (depths G D j)ᶜ x).card ≠ 1 :=
      fun h => out (mem_filter.mpr ⟨z,h⟩)
    have := tier_low reg z
    have := degreeSplit reg (depths G D j) x
    omega
  have := (manyParents reg sub).2
  omega
end Alpine.High
end

-- HighDesc
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n j c : ℕ} {G : SimpleGraph (Fin n)} {D A U V X Y Z : Finset (Fin n)} {x : Fin n}
lemma splitRight (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (h : U ⊆ Y) :
    cross G X Y = cross G X (Y \ U)+cross G X U := by
  rw [← splitCross _ _ disjoint_sdiff_self_left,sdiff_union_of_subset h]
lemma enough (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (xs : X = tier G D A j) (ys : Y = tier G D A (j+1))
    (sub : U ⊆ Y) :
    X.card ≤ (full G X U).card + deficit G D A j + (Y \ U).card + extra G D A (j+1) := by
  have cmp := missing reg xs.le (sub.trans ys.le)
  have no : X ⊆ (depths G D (j+1))ᶜ := fun _ h => mem_compl.mpr (tier_in (xs.le h)).2.2
  have low := incidence reg no (sdiff_subset.trans ys.le : Y \ U ⊆ _)
  have ini := (tier_count reg D A j).2.1
  rw [← xs,← ys,splitRight G X sub] at ini
  omega
lemma many (_reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : U ⊆ tier G D A j) (all : ∀ u ∈ U, (nbr G Y u).card = 2)
    (unique : ∀ y ∈ Y, (nbr G (depths G D (j+1))ᶜ y).card = 1) :
    2*U.card ≤ (children G U Y).card := by
  have out : U ⊆ (depths G D (j+1))ᶜ :=
    fun _ m => mem_compl.mpr (tier_in (sub m)).2.2
  have e : cross G U Y = 2*U.card := by rw [cross,sum_const_nat all,mul_comm]
  rw [← e,swapCross,children,card_filter]
  apply sum_le_sum
  intro y m
  have := (card_le_card (filter_subset_filter (G.Adj y) out)).trans_eq (unique y m)
  change (nbr G U y).card ≤ 1 at this
  split <;> omega
lemma full_single (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ys : Y ⊆ tier G D A j) (zs : Z ⊆ tier G D A (j+1))
    (m : x ∈ full G Y Z) : (nbr G (depths G D j)ᶜ x).card = 1 := by
  have sub : Z ⊆ depths G D j :=
    fun _ m => depth_mono reg D (Nat.le_succ j) (tier_in (zs m)).2.1
  obtain ⟨y,e⟩ := mem_filter.mp m
  have l : (nbr G Z x).card ≤ (nbr G (depths G D j) x).card :=
    card_le_card (filter_subset_filter _ sub)
  have := tier_low reg (ys y)
  have := degreeSplit reg (depths G D j) x
  omega
lemma fewer (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (ys : Y ⊆ tier G D A j) (zs : Z = tier G D A (j+1))
    (all : ∀ y ∈ Y, (nbr G Z y).card = 2) :
    Y.card ≤ (full G Y (singly G Z (depths G D (j+1)))).card + 2*extra G D A (j+1) := by
  let V := singly G Z (depths G D (j+1))
  have sub : V ⊆ Z := filter_subset _ _
  have cmp := missing reg ys (sub.trans zs.le)
  have no : Y ⊆ (depths G D (j+1))ᶜ := fun _ h => mem_compl.mpr (tier_in (ys h)).2.2
  have low := incidence reg no (sdiff_subset.trans zs.le : Z \ V ⊆ _)
  have size := siblings reg D A (j+1)
  rw [← zs] at size
  have ini : cross G Y Z = Y.card*2 := sum_const_nat all
  rw [splitRight G Y sub] at ini
  unfold V at *
  omega
end Alpine.High
end

-- HighCover
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n j c : ℕ} {G : SimpleGraph (Fin n)} {D A U V X Y Z : Finset (Fin n)} {x : Fin n}
def white (G : SimpleGraph (Fin n)) (D A : Finset (Fin n)) :=
  let X := tier G D A 0
  let Y := tier G D A 1
  let Z := tier G D A 2
  let Y' := full G Y Z
  let X' := full G X Y'
  let J := singly G Z (depths G D 2)
  children G (full G (children G X' Y') J) J
lemma white_size (reg : ∀ x, (G.neighborSet x).ncard = 3) (D A : Finset (Fin n)) :
    4*(tier G D A 0).card ≤ (white G D A).card +
      4*(deficit G D A 0 + deficit G D A 1 + extra G D A 1 + extra G D A 2) := by
  let X := tier G D A 0
  let Y := tier G D A 1
  let Z := tier G D A 2
  let Y' := full G Y Z
  let X' := full G X Y'
  let J := singly G Z (depths G D 2)
  let W := children G X' Y'
  let K := full G W J
  have xs : X' ⊆ X := filter_subset _ _
  have ys : Y' ⊆ Y := filter_subset _ _
  have ws : W ⊆ Y' := filter_subset _ _
  have ks : K ⊆ W := filter_subset _ _
  have u := missing reg (Subset.refl Y) (Subset.refl Z)
  have u2 : cross G Y Z + deficit G D A 1 = 2*Y.card := (tier_count reg D A 1).2.1
  have a : (Y \ Y').card ≤ deficit G D A 1 := by
    have := card_sdiff_add_card_eq_card ys
    unfold Y' Y Z at *
    omega
  have b := enough reg (rfl : X = tier G D A 0) rfl ys
  have f : 2*X'.card ≤ W.card :=
    many reg xs (fun _ m => (mem_filter.mp m).2)
      (fun _ m => full_single reg (Subset.refl Y) (Subset.refl Z) m)
  have l : W.card ≤ K.card + 2*extra G D A 2 :=
    fewer reg (ws.trans ys) rfl (fun _ m => (mem_filter.mp (ws m)).2)
  have h : 2*K.card ≤ (white G D A).card :=
    many reg (ks.trans (ws.trans ys)) (Y:=J) (fun _ m => (mem_filter.mp m).2)
      (fun _ m => (mem_filter.mp m).2)
  change 4*X.card ≤ _
  change X.card ≤ X'.card + deficit G D A 0 + (Y \ Y').card + extra G D A 1 at b
  omega
def burden (G : SimpleGraph (Fin n)) (D A : Finset (Fin n)) :=
  deficit G D A 0 + deficit G D A 1 + extra G D A 1 + extra G D A 2
def chamber (G : SimpleGraph (Fin n)) (D A : Finset (Fin n)) :=
  (A ∩ depths G D 2) \ (tier G D A 2 \ white G D A)
lemma kept_white (D A : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    white G D A ⊆ singly G (tier G D A 2) (depths G D 2) := filter_subset _ _
lemma white_subset (D A : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    white G D A ⊆ tier G D A 2 := (kept_white D A G).trans (filter_subset _ _)
lemma chamber_subset (D A : Finset (Fin n)) (G : SimpleGraph (Fin n)) :
    chamber G D A ⊆ A ∩ depths G D 2 := sdiff_subset
end Alpine.High
end

-- HighLocal
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n j c F : ℕ} {G : SimpleGraph (Fin n)} {D A U V X : Finset (Fin n)} {x : Fin n}
lemma tier_next (reg : ∀ x, (G.neighborSet x).ncard = 3) (D A : Finset (Fin n)) (j : ℕ) :
    (tier G D A (j+1)).card + extra G D A (j+1) + deficit G D A j ≤
      2*(tier G D A j).card + cross G A (D \ (A ∪ depths G D (j+1))) := by
  let X := tier G D A j
  let Y := tier G D A (j+1)
  let Z := D \ (A ∪ depths G D (j+1))
  have dj : Disjoint X Z := disjoint_left.mpr fun _ m out =>
    (mem_sdiff.mp out).2 (mem_union_left _ (tier_in m).1)
  have ys : Y ⊆ A := fun _ h => (tier_in h).1
  have cmp : cross G Y (depths G D (j+1))ᶜ ≤ cross G Y (X ∪ Z) := by
    apply sum_le_sum
    intro y m
    apply card_le_card
    intro x h
    obtain ⟨out,e⟩ := mem_filter.mp h
    have low := depthStep reg (tier_in m).2.1 e
    have off := mem_compl.mp out
    refine mem_filter.mpr ⟨?_,e⟩
    by_cases inA : x ∈ A
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨inA,low⟩,off⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨(depth_bounds reg D _).1 low,by simp [off,inA]⟩)
  rw [splitCross _ _ dj,swapCross G Y X] at cmp
  rw [← (tier_count reg D A (j+1)).1]
  have h := cmp.trans (Nat.add_le_add_left (crossSub G ys (Subset.refl Z)) _)
  have cap : cross G X Y + deficit G D A j = 2*X.card := (tier_count reg D A j).2.1
  change cross G Y (depths G D (j+1))ᶜ+deficit G D A j ≤ 2*X.card+cross G A Z
  omega
lemma tier_total (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (_sub : A ⊆ D)
    (ex : cross G A Dᶜ + cross G A (D \ (A ∪ depths G D 1)) ≤ c)
    (far : cross G A (D \ (A ∪ depths G D 2)) ≤ F) :
    (tier G D A 0).card + (tier G D A 1).card + (tier G D A 2).card +
      burden G D A ≤ 4*(tier G D A 0).card + 3*c + F ∧ (tier G D A 0).card ≤ c := by
  have h : (tier G D A 0).card ≤ cross G A Dᶜ := by
    have e := (tier_count reg D A 0).1
    have := crossSub G (show tier G D A 0 ⊆ A from fun _ m => (tier_in m).1) (Subset.refl Dᶜ)
    rw [depths] at e
    omega
  have l := tier_next reg D A 0
  have r := tier_next reg D A 1
  norm_num only at l r
  unfold burden
  omega
lemma removal (reg : ∀ x, (G.neighborSet x).ncard = 3) (D A : Finset (Fin n))
    (sub : X ⊆ singly G (tier G D A 2) (depths G D 2)) :
    let Z := tier G D A 2
    let B := (A ∩ depths G D 2) \ (Z \ X)
    boundary G B + extra G D A 2 ≤ boundary G (A ∩ depths G D 2)+(Z \ X).card := by
  intro Z B
  let P := Z \ X
  have z : X ⊆ Z := sub.trans (filter_subset _ _)
  have zs : Z ⊆ A ∩ depths G D 2 := sdiff_subset
  have ps : P ⊆ A ∩ depths G D 2 := sdiff_subset.trans zs
  have drop : cross G P (depths G D 2)ᶜ = P.card + extra G D A 2 := by
    have h : cross G X (depths G D 2)ᶜ = X.card := by
      have u : ∀ x ∈ X, (nbr G (depths G D 2)ᶜ x).card = 1 :=
        fun _ m => (mem_filter.mp (sub m)).2
      rw [cross,sum_const_nat u,mul_one]
    have zc : cross G Z (depths G D 2)ᶜ = Z.card+extra G D A 2 := (tier_count reg D A 2).1
    have j : cross G P (depths G D 2)ᶜ + cross G X (depths G D 2)ᶜ =
        cross G Z (depths G D 2)ᶜ := by
      rw [← splitLeft _ _ (disjoint_sdiff_self_left : Disjoint P X),sdiff_union_of_subset z]
    have u : P.card + X.card = Z.card := card_sdiff_add_card_eq_card z
    omega
  have h : boundary G B + cross G P (depths G D 2)ᶜ ≤
      boundary G (A ∩ depths G D 2) + cross G P B := layer_save reg ps inter_subset_right
  have := degreeSum reg (depths G D 2) P
  have := crossSub G (Subset.refl P) (show B ⊆ depths G D 2 from sdiff_subset.trans inter_subset_right)
  change _ ≤ _ + P.card
  omega
end Alpine.High
end

-- HighAccounts
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n j c F : ℕ} {G : SimpleGraph (Fin n)} {D A U V X : Finset (Fin n)} {x : Fin n}
lemma chamber_volume (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ D) (Z : Finset (Fin n)) (zs : Z ⊆ tier G D A 2) :
    let B := (A ∩ depths G D 2) \ (tier G D A 2 \ Z)
    A.card + Z.card =
      B.card+(tier G D A 0).card+(tier G D A 1).card+(tier G D A 2).card := by
  intro B
  have t := tier_volume reg D A 0
  have u := tier_volume reg D A 1
  norm_num only at t u
  rw [depths,inter_eq_left.mpr sub] at t
  have r : B.card + (tier G D A 2 \ Z).card = (A ∩ depths G D 2).card :=
    card_sdiff_add_card_eq_card (sdiff_subset.trans sdiff_subset)
  have := card_sdiff_add_card_eq_card zs
  omega
lemma chamber_cut (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ D) (Z : Finset (Fin n)) (zs : Z ⊆ singly G (tier G D A 2) (depths G D 2)) :
    let B := (A ∩ depths G D 2) \ (tier G D A 2 \ Z)
    boundary G B+B.card+burden G D A ≤ boundary G A + A.card := by
  intro B
  have t := tier_cut reg D A 0
  have u := tier_cut reg D A 1
  norm_num only at t u
  rw [depths,inter_eq_left.mpr sub] at t
  have r := removal reg D A zs
  change boundary G B + extra G D A 2 ≤ _ + (tier G D A 2 \ Z).card at r
  have z : Z ⊆ tier G D A 2 := zs.trans (filter_subset _ _)
  have := card_sdiff_add_card_eq_card z
  have h := chamber_volume reg sub Z z
  change A.card+Z.card = B.card + _ + _ + _ at h
  unfold burden
  omega
lemma chamber_stats (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : A ⊆ D) (cut : boundary G A ≤ 2*c)
    (ex : cross G A Dᶜ + cross G A (D \ (A ∪ depths G D 1)) ≤ c)
    (far : cross G A (D \ (A ∪ depths G D 2)) ≤ F) :
    let B := chamber G D A
    let V := A ∩ depths G D 3
    let d := burden G D A
    A.card + d ≤ V.card + 7*c+F ∧
    boundary G V + V.card+d ≤ 2*c+A.card ∧
    V ⊆ B ∧ B ⊆ A ∩ depths G D 2 ∧
    A.card ≤ B.card + 3*c+F+3*d ∧
    boundary G B + B.card+d ≤ 2*c+A.card := by
  intro B V d
  have e : (A ∩ depths G D 2) \ (tier G D A 2 \ ∅) = V := by
    rw [sdiff_empty]
    exact tier_drop reg D A 2
  have z := chamber_volume reg sub ∅ (empty_subset _)
  have y := chamber_cut reg sub ∅ (empty_subset _)
  dsimp only at z y
  rw [e,card_empty] at z
  rw [e] at y
  have t := chamber_volume reg sub _ (white_subset D A G)
  have u := chamber_cut reg sub _ (kept_white D A G)
  change A.card+(white G D A).card = B.card + _ + _ + _ at t
  change boundary G B + B.card + d ≤ _ at u
  obtain ⟨le,small⟩ := tier_total reg sub ex far
  have w : 4*(tier G D A 0).card ≤ (white G D A).card + 4*d := white_size reg D A
  unfold d at *
  refine ⟨by omega,by omega,?_,chamber_subset D A G,by omega,by omega⟩
  rw [← e]
  exact sdiff_subset_sdiff Subset.rfl (by rw [sdiff_empty];exact sdiff_subset)
end Alpine.High
end

-- HighGuard
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n j : ℕ} {G : SimpleGraph (Fin n)} {D A U V X : Finset (Fin n)}
    {x y z p q r s : Fin n}
lemma parent_unique (h : x ∈ singly G X D) (e : G.Adj x y) (f : G.Adj x z)
    (hy : y ∉ D) (hz : z ∉ D) : y = z :=
  card_le_one.mp (mem_filter.mp h).2.le y (mem_filter.mpr ⟨mem_compl.mpr hy,e⟩) z
    (mem_filter.mpr ⟨mem_compl.mpr hz,f⟩)
lemma child_full (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sub : U ⊆ tier G D A j) (inc : V ⊆ depths G D j)
    (h : x ∈ full G U V) (e : G.Adj x y) (hy : y ∈ depths G D j) : y ∈ V := by
  obtain ⟨m,eq⟩ := mem_filter.mp h
  have cmp := tier_low reg (sub m)
  have f : nbr G V x = nbr G (depths G D j) x :=
    eq_of_subset_of_card_le (filter_subset_filter _ inc) (by omega)
  exact (mem_filter.mp (show y ∈ nbr G V x by rw [f];exact mem_filter.mpr ⟨hy,e⟩)).1
lemma children_mem (h : y ∈ children G U V) : y ∈ V ∧ ∃ x ∈ U, G.Adj x y := by
  obtain ⟨v,m⟩ := mem_filter.mp h
  obtain ⟨x,t⟩ := card_pos.mp m
  exact ⟨v,x,(mem_filter.mp t).1,(mem_filter.mp t).2.symm⟩
lemma checked (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (h : z ∈ chamber G D A) (zp : G.Adj z p) (pq : G.Adj p q)
    (qr : G.Adj q r) (rs : G.Adj r s) (ne : r ≠ p) (ns : q ≠ s)
    (sm : p ∉ depths G D 2) (inside : r ∈ D) :
    (q ∈ depths G D 1 → q ∈ depths G D 2 ∧ r ∈ depths G D 2) ∧
    (q ∉ depths G D 1 → r ∈ depths G D 1 ∧ s ∈ depths G D 2) := by
  let X := tier G D A 0
  let Y := tier G D A 1
  let Z := tier G D A 2
  let Y' := full G Y Z
  let X' := full G X Y'
  let J := singly G Z (depths G D 2)
  let W := children G X' Y'
  have zs : Z ⊆ depths G D 2 := fun _ h => (tier_in h).2.1
  have ys : Y ⊆ depths G D 1 := fun _ h => (tier_in h).2.1
  have js : J ⊆ Z := filter_subset _ _
  have yb : Y' ⊆ Y := filter_subset _ _
  have wb : W ⊆ Y' := filter_subset _ _
  have zw : z ∈ children G (full G W J) J := by
    obtain ⟨m,out⟩ := mem_sdiff.mp h
    by_contra off
    exact out (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨m,fun d => sm (depthStep reg d zp)⟩,off⟩)
  obtain ⟨jz,a,good,az⟩ := children_mem zw
  have ay := yb (wb (mem_filter.mp good).1)
  have ap : a = p := parent_unique jz az.symm zp (tier_in ay).2.2 sm
  subst a
  obtain ⟨pY,b,bX,bp⟩ := children_mem (mem_filter.mp good).1
  have x := (mem_filter.mp bX).1
  have single : p ∈ singly G Y (depths G D 1) :=
    mem_filter.mpr ⟨ay,full_single reg (Subset.refl Y) (Subset.refl Z) pY⟩
  have z1 : Z ⊆ depths G D 1 := zs.trans (depth_mono reg D (by decide : 1 ≤ 2))
  constructor
  · intro qq
    have qj := child_full reg (wb.trans yb) (js.trans z1) good pq qq
    refine ⟨zs (js qj),?_⟩
    by_contra out
    exact ne (parent_unique qj qr pq.symm out sm)
  intro qq
  have bq := parent_unique single bp.symm pq (tier_in x).2.2 qq
  subst b
  have raf := child_full reg (Subset.refl X) ((yb.trans ys).trans (depth_bounds reg D 1).1)
    bX qr inside
  have low := ys (yb raf)
  refine ⟨low,zs (child_full reg (Subset.refl Y) z1 raf rs ?_)⟩
  by_contra out
  have one : r ∈ singly G Y (depths G D 1) :=
    mem_filter.mpr ⟨yb raf,full_single reg (Subset.refl Y) (Subset.refl Z) raf⟩
  have eq := parent_unique one qr.symm rs qq out
  exact ns eq
end Alpine.High
end

-- HighPassage
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D A T : Finset (Fin n)}
    {x y a b : Fin n} {Q : ℕ → Fin n}
def meets8 (G : SimpleGraph (Fin n)) (D : Finset (Fin n)) (Q : ℕ → Fin n) :=
  (∃ o ≤ 4, ∀ u ≤ 4, Q u ∈ depths G D (min ((o-u)+(u-o)) 2)) ∨
  ((∀ u ≤ 4, Q u ∈ depths G D 1) ∧ ∃ v w, ∀ u ≤ 4, Q u ∉ depths G D 2 → Q u = v ∨ Q u = w)
lemma passage (reg : ∀ x, (G.neighborSet x).ncard = 3) (sat : closed16 G D)
    (s : Segment G T x y 4 Q) (m : a ∈ chamber G D A) (l : b ∈ chamber G D A)
    (e : G.Adj a x) (g : G.Adj b y) : meets8 G D Q := by
  have E : G.Adj a (Q 0) := by rwa [s.start]
  have F : G.Adj b (Q 4) := by rwa [s.stop]
  have e0 := s.step 0 (by decide)
  have e1 := s.step 1 (by decide)
  have e2 := s.step 2 (by decide)
  have e3 := s.step 3 (by decide)
  have q0 : Q 0 ∈ depths G D 1 :=
    depthStep reg (mem_inter.mp (chamber_subset D A G m)).2 E
  have q4 : Q 4 ∈ depths G D 1 :=
    depthStep reg (mem_inter.mp (chamber_subset D A G l)).2 F
  have d1 : Q 1 ∈ D := depthStep reg q0 e0
  have d3 : Q 3 ∈ D := depthStep reg q4 e3.symm
  have d2 : Q 2 ∈ D := by
    refine sat _ (le_trans ?_ (card_le_card (show {Q 1,Q 3} ⊆ nbr G D (Q 2) from
      insert_subset (mem_filter.mpr ⟨d1,e1.symm⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨d3,e2⟩)))))
    have ne : Q 1 ≠ Q 3 := fun h => absurd (s.single _ _ (by decide) (by decide) h) (by decide)
    rw [card_pair ne]
  have left := fun p => checked reg m E e0 e1 e2
    (fun h => absurd (s.single _ _ (by decide) (by decide) h) (by decide))
    (fun h => absurd (s.single _ _ (by decide) (by decide) h) (by decide)) p d2
  have right := fun p => checked reg l F e3.symm e2.symm e1.symm
    (fun h => absurd (s.single _ _ (by decide) (by decide) h) (by decide))
    (fun h => absurd (s.single _ _ (by decide) (by decide) h) (by decide)) p d2
  by_cases q1 : Q 1 ∈ depths G D 1
  · by_cases q3 : Q 3 ∈ depths G D 1
    · by_cases q2 : Q 2 ∈ depths G D 2
      · right
        have d := depth_mono reg D (by decide : 1 ≤ 2) q2
        refine ⟨fun u h => ?_,if Q 0 ∈ depths G D 2 then Q 1 else Q 0,
            if Q 4 ∈ depths G D 2 then Q 3 else Q 4,fun u h t => ?_⟩
        · interval_cases u <;> assumption
        interval_cases u
        · exact .inl (if_neg t).symm
        · have u : Q 0 ∈ depths G D 2 := Classical.byContradiction fun a => t ((left a).1 q1).1
          exact .inl (if_pos u).symm
        · exact (t q2).elim
        · have u : Q 4 ∈ depths G D 2 := Classical.byContradiction fun a => t ((right a).1 q3).1
          exact .inr (if_pos u).symm
        exact .inr (if_neg t).symm
      have u : Q 0 ∈ depths G D 2 := Classical.byContradiction fun h => q2 ((left h).1 q1).2
      have v : Q 4 ∈ depths G D 2 := Classical.byContradiction fun h => q2 ((right h).1 q3).2
      refine .inl ⟨2,by decide,fun t h => ?_⟩
      interval_cases t <;> norm_num <;> assumption
    have u : Q 4 ∉ depths G D 2 := fun h => q3 (depthStep reg h e3.symm)
    obtain ⟨v,w⟩ := (right u).2 q3
    have a : Q 0 ∈ depths G D 2 := Classical.byContradiction fun h =>
      q3 (depthStep reg ((left h).1 q1).2 e2)
    refine .inl ⟨3,by decide,fun t h => ?_⟩
    interval_cases t <;> norm_num <;> assumption
  have u : Q 0 ∉ depths G D 2 := fun h => q1 (depthStep reg h e0)
  obtain ⟨v,w⟩ := (left u).2 q1
  have a : Q 4 ∈ depths G D 2 := Classical.byContradiction fun h =>
    q1 (depthStep reg ((right h).1 (depth_mono reg D (by decide : 1 ≤ 2) w)).2 e1.symm)
  refine .inl ⟨1,by decide,fun t h => ?_⟩
  interval_cases t <;> norm_num <;> assumption
end Alpine.High
end

-- HighArc
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k i j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)} {D A T : Finset (Fin n)}
    {x y : Fin n} {Q : ℕ → Fin n} {p q : List (Fin n)}
    {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
theorem smallArc (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sat : closed16 G D) (no : long G 7)
    (h : Meeting G T f a b x y p q i j) (s : Segment G T y x 4 Q)
    (mem : ∀ t, f t ∈ chamber G D A) (gap : (b-a).val ≤ 11) :
    rank16 col D ≤ 8 := by
  have ring : ringIn G univ ((b-a).val+4+2) := by
    obtain ⟨g,cyc,_⟩ := splice h s rfl
    exact ⟨by omega,g,fun _ => mem_univ _,cyc⟩
  obtain ⟨l,e⟩ := evenRing col ring
  have low : 8 ≤ l := by
    by_contra! p
    exact no _ _ (by omega) ring
  obtain ⟨g,cyc,part⟩ := splice h s (by omega : 2*8 = (b-a).val+4+2)
  have old (t) : f t ∈ depths G D 2 := (mem_inter.mp (chamber_subset D A G (mem t))).2
  apply rankMin
  refine ⟨by decide,g,cyc,?_⟩
  rcases passage reg sat s (mem b) (mem a) h.second h.first with ⟨o,le,ok⟩|⟨all,v,w,few⟩
  · right
    refine ⟨by decide,⟨11+o,by omega⟩,false,fun t => ?_⟩
    let j := (t.val-(11+o))+(11+o-t.val)
    change g t ∈ depths G D (min (min j (16-j)) 2)
    rcases part t with ⟨u,eq⟩|⟨u,u4,index,eq⟩
    · rw [eq]
      exact depth_mono reg D (min_le_right _ _) (old u)
    rw [eq]
    refine depth_mono reg D ?_ (ok u u4)
    unfold j
    omega
  refine .inl (.inr (.inl ⟨by decide,?_,?_⟩))
  · intro z hz
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    rcases part t with ⟨u,eq⟩|⟨u,u4,_,eq⟩
    · exact eq.symm ▸ depth_mono reg D (by decide : 1 ≤ 2) (old u)
    exact eq.symm ▸ all u u4
  intro c
  refine le_trans (card_le_card (t:={v,w}) ?_) card_le_two
  intro z hz
  obtain ⟨m,_,out⟩ := mem_filter.mp hz
  obtain ⟨t,_,rfl⟩ := mem_image.mp m
  rcases part t with ⟨u,eq⟩|⟨u,u4,_,eq⟩
  · exact (out (eq.symm ▸ old u)).elim
  rw [eq] at out ⊢
  simpa using few u u4 out
end Alpine.High
end

-- HighNo
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k : ℕ} {G : SimpleGraph (Fin n)} {D A T : Finset (Fin n)}
    {x y z u : Fin n} {f : Fin (2*k) ↪ Fin n}
section
local instance (priority := high) {m : ℕ} : DecidableEq (Fin m) := fun a b => Classical.propDecidable (a = b)
lemma spokePair (e : G.Adj y z) (g : G.Adj z u) (zt : z ∈ T) (ut : u ∈ T)
    (out : x ∉ T) (ne : u ≠ y) : [y,z,u] ∈ routes G T 2 x y := by
  exact mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨fun h => out (h ▸ zt),mem_filter.mpr ⟨zt,e⟩⟩,
    mem_image.mpr ⟨[z,u],mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨ne,mem_filter.mpr ⟨ut,g⟩⟩,
      mem_image.mpr ⟨[u],mem_singleton_self _,rfl⟩⟩,rfl⟩⟩
end
lemma reversed {Q : ℕ → Fin n} (s : Segment G T x y 4 Q) :
    Segment G T y x 4 (fun u => Q (4-u)) := by
  refine ⟨s.stop,s.start,fun t _ => s.mem _ (by omega),?_,?_⟩
  · intro t h
    rw [show 4-t=4-(t+1)+1 by omega]
    exact (s.step _ (by omega)).symm
  intro i j hi hj e
  have := s.single (4-i) (4-j) (by omega) (by omega) e
  omega
theorem chamber_noFour (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sat : closed16 G D) (no : long G 7)
    (rank : 8 < rank16 col D) (lo : 10 ≤ k) (hi : k ≤ 11)
    (cyc : ∀ i j, (i.val+1=j.val ∨ i.val+1=2*k ∧ j.val=0) → G.Adj (f i) (f j))
    (mem : ∀ t, f t ∈ chamber G D A) : noFour16 G col (univ.image f) := by
  have nz : NeZero (2*k) := ⟨by omega⟩
  let S := univ.image f
  have m (i) : f i ∈ S := mem_image_of_mem f (mem_univ _)
  have off (i) : f i ∉ Sᶜ := fun h => mem_compl.mp h (m _)
  have c (i) := cyc i (i+1) (Grove.next (by omega) i)
  have nearby (t : ℕ) (r : ringIn G (halo G S) t) : (2*k)/2+3 ≤ t := by
    by_contra! h
    exact no _ _ (by omega) r
  have cleanS := (clean (by omega : 5 ≤ 2*k) reg c nearby (rfl : S = univ.image f))
  intro i P L R outs adj
  obtain ⟨_,_,a,as',e⟩ := root_mem L
  obtain ⟨_,_,b,bs,g⟩ := root_mem R
  obtain ⟨a,_,rfl⟩ := mem_image.mp as'
  obtain ⟨b,_,rfl⟩ := mem_image.mp bs
  have diff : a ≠ b := by
    rintro rfl
    have := cleanS.2 e.symm g.symm (fun h => outs 0 (h.mp (m _))) (fun h => outs 4 (h.mp (m _)))
    exact absurd (P.injective this) (by decide)
  have ext (i) : P i ∈ Sᶜ := mem_compl.mpr (outs i)
  have h : Meeting G Sᶜ f a b (P 0) (P 4) [P 0,P 1,P 2] [P 4,P 3,P 2] 2 2 :=
    ⟨c,diff,off,ext 0,ext 4,e.symm,g.symm,
      spokePair (adj 0 1 rfl) (adj 1 2 rfl) (ext 1) (ext 2) (off a) (P.injective.ne (by decide)),
      spokePair (adj 3 4 rfl).symm (adj 2 3 rfl).symm (ext 3) (ext 2) (off b)
        (P.injective.ne (by decide)),rfl⟩
  let Q (u : ℕ) := P ⟨u%5,Nat.mod_lt _ (by decide)⟩
  have s : Segment G Sᶜ (P 0) (P 4) 4 Q := by
    refine ⟨rfl,rfl,fun _ _ => ext _,fun i j => adj _ _ ?_,?_⟩
    · change i%5+1=(i+1)%5;omega
    intro i j l z v
    have eq := congrArg Fin.val (P.injective v)
    change i%5=j%5 at eq
    omega
  apply not_le_of_gt rank
  have := gaps _ _ diff
  by_cases sm : (a-b).val ≤ 11
  · exact smallArc col reg sat no h.swap s mem sm
  exact smallArc col reg sat no h (reversed s) mem (by omega)
end Alpine.High
end

-- HighSafe
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} {G : SimpleGraph (Fin n)} {D A U : Finset (Fin n)}
lemma safeCover (col : G.Coloring (Fin 2))
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sat : closed16 G D) (no : long G 7)
    (rank : 11 < rank16 col D) (sub : U ⊆ chamber G D A) :
    safeLocal G (depths G D 2) U 11 := by
  intro B bs sz weak
  by_contra bad
  obtain ⟨m,le,⟨k,e⟩,r⟩ := cycle col bad
  have large : 8 ≤ k := by
    by_contra! h
    exact no _ _ (by omega) r
  have sm : k ≤ 11 := by omega
  rw [show m=2*k by omega] at r
  obtain ⟨_,f,mem,adj⟩ := r
  apply not_le_of_gt rank
  refine le_trans (rankMin ⟨large,f,adj,.inl ?_⟩) sm
  have inside : univ.image f ⊆ B := image_subset_iff.mpr (fun x _ => mem x)
  have deep : univ.image f ⊆ depths G D 2 := inside.trans
    ((bs.trans sub).trans ((chamber_subset D A G).trans inter_subset_right))
  by_cases low : k ≤ 9
  · exact .inl (deep.trans (depth_mono reg D ((levelMono low).trans (by decide : level 9 ≤ 2))))
  refine .inr (.inr ⟨by omega,sm,deep,?_,
    .inl (chamber_noFour col reg sat no (by omega) (by omega) sm adj
      (fun i => sub (bs (mem i))))⟩)
  refine le_trans (card_le_card ?_) (weak.resolve_left (by omega))
  intro x hx
  obtain ⟨m' ,out⟩ := mem_sdiff.mp hx
  exact mem_filter.mpr ⟨inside m',fun e => out (mem_filter.mpr ⟨deep m',e⟩)⟩
end Alpine.High
end

-- HighEleven
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove
variable {V : Type} [Fintype V] {G : SimpleGraph V} {U Y : Finset V}
set_option maxHeartbeats 1400000 in
lemma capEleven (reg : ∀ x, (G.neighborSet x).ncard = 3) (sub : U ⊆ Y)
    (h : core G U) {D Q g cap : ℕ}
    (frac : ∀ r ≤ 2, 2*Q+r*g ≤ D →
      (2*boundary G U+r*marks G Y U)*D ≤ (2*Q+r*g)*darts G U)
    (slots : ∀ x ∈ U, ∀ y ∈ nbr G U x,
      ((Grove.ball G U 11 x y).filter (kept G Y)).card +
      ((Grove.ball G U 11 y x).filter (kept G Y)).card ≤ cap) :
    (∑ i ∈ range 12, midLine D Q g i) * darts G U ≤ 4*cap*D*darts G U := by
  let F (x y : V) := ∑ i ∈ range 12, keptLevel G U Y i x y
  have top : edges G U (fun x y => F x y + F y x) ≤ edges G U (fun _ _ => cap) := by
    refine Grove.mono G U fun x hx y hy => ?_
    have a := slots x hx y hy
    rwa [guard_size (back hx hy).1,guard_size hx] at a
  rw [add,← flip G U F,constant] at top
  have E : edges G U F = ∑ i ∈ range 12, edges G U (keptLevel G U Y i) := by
    unfold F edges
    rw [sum_comm (s:=range 12)]
    exact sum_congr rfl fun _ _ => sum_comm
  have bot := sum_le_sum (s:=range 12) (fun i _ => countMid reg sub h frac i)
  rw [← sum_mul,← sum_mul,← mul_sum,← E] at bot
  linarith only [bot,Nat.mul_le_mul_right D top]
end Alpine.High
end

-- HighGenuine
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n C F k d p r c : ℕ} {G : SimpleGraph (Fin n)} {D A U S T V : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def eleven (N C g : ℕ) :=
  ∀ v w z, w < v → v ≤ N → C ≤ w → g ≤ z →
    (∑ i ∈ range 12, midLine (3*v-w) w z i) ≤ 4*(N+g)*(3*v-w)
lemma genuine (col : G.Coloring (Fin 2)) (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sat : closed16 G D) (no : long G 7) (low : 11 < rank16 col D)
    (eq : S = chamber G D A) (eq' : V = A ∩ depths G D 3) (inc : V ⊆ S) :
    eleven S.card (boundary G S) (S.card-V.card) := by
  intro v w z den lo hi big
  obtain ⟨U,us,h,pos,decr⟩ := midTrim reg (show boundary G S < S.card by omega)
  have incl : U ⊆ depths G D 2 :=
    us.trans ((eq.le.trans (chamber_subset D A G)).trans inter_subset_right)
  have graph : marks G (depths G D 2) U ≤ S.card-V.card := by
    rw [← card_sdiff_of_subset inc]
    apply card_le_card
    intro x hx
    obtain ⟨u,ne⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨us u,fun t => ne ?_⟩
    rw [eq'] at t
    exact (mem_filter.mp (mem_inter.mp t).2).2
  have less := card_le_card us
  let L := 3*v-w
  have cap (r : ℕ) (_hr : r ≤ 2) (cond : 2*w+r*z ≤ L) :
      (2*boundary G U+r*marks G (depths G D 2) U)*L ≤ (2*w+r*z)*darts G U := by
    have := boundary_eq reg U
    exact midFrac (a:=S.card-U.card) (b:=boundary G U) (by omega) (by unfold L; omega)
      cond (graph.trans big) rfl
  have upper := capEleven reg incl h cap (cap:=S.card+(S.card-V.card)) (fun x hx y hy =>
    (limitedCapacity reg incl (safeCover col reg sat no low (us.trans eq.le)) x hx y hy).trans
      (by omega))
  exact Nat.le_of_mul_le_mul_right upper pos
def markedBound (t c F : ℕ) :=
  ∃ (d V C N W : ℕ), V ≤ N ∧ N ≤ t ∧ t+d ≤ V+7*c+F ∧ C+V+d ≤ 2*c+t ∧
    t ≤ N+3*c+F+3*d ∧ W+N+d ≤ 2*c+t ∧ eleven N W (N-V) ∧
    ∀ v w, w < v → v ≤ V → C ≤ w → total (3*(v-w)) (3*v-w) 11 ≤ V*(3*v-w)
lemma Upper.marked (b : Upper G col D S T i k d p r c)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 19 ≤ k)
    (room : 42*((core18 G col i D S T).card + c) ≤ D.card)
    (lim : farLinks G col i S T ≤ F) :
    markedBound (core18 G col i D S T).card c F := by
  let A := core18 G col i D S T
  have a : HighCost G D A c := b.cost
  have bd := (a.near (by unfold A;omega)).1
  obtain ⟨U,s,eq⟩ := b.seed
  have exits := includeExits reg s eq (lo.trans_eq b.choice.rank.symm) a b.data.pos room
  have dep : 4 ≤ level k := le_trans (by decide : 4 ≤ level 19) (levelMono lo)
  have far := (shallowLinks16 reg b.shore b.choice.deep rfl (j:=2) dep).trans lim
  obtain ⟨t,v,inc,sub,cost,w⟩ := chamber_stats reg a.sub bd exits far
  let V := A ∩ depths G D 3
  have cmp : chamber G D A ⊆ A := sub.trans inter_subset_left
  have no (m) (le : m ≤ 2*11) (cyc : ringIn G V m) : False := by
    have := rankRegular col reg b.choice.no le
      (ring_mono (show V ⊆ depths G D (level 11) from inter_subset_right) cyc)
    rw [b.choice.rank] at this
    omega
  have low := b.choice.rank
  refine ⟨_,_,_,_,_,card_le_card inc,card_le_card cmp,t,v,cost,w,
    genuine col reg (eq.symm ▸ satClosed) b.choice.no (by omega) rfl rfl inc,?_⟩
  intro x y den vu cw
  exact moore col reg (by omega) den ((Nat.mul_le_mul cw vu).trans_eq (mul_comm _ _)) no
end Alpine.High
end

-- HighBarrier
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r t : ℕ} {G : SimpleGraph (Fin n)} {D U S T A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
def barrier (k c f t : ℕ) :=
  (7600 ≤ t → price18 t < 2*c) ∧ (760 ≤ t → 59 < 2*c) ∧ (165 ≤ t → 45 < 2*c) ∧
  ∀ j, j < k → level j < level k → ∃ U C : ℕ,
    t ≤ U + loss c f (level j) ∧ U ≤ t ∧ C+U ≤ 2*c+t ∧
    ∀ v w : ℕ, w < v → v ≤ U → C ≤ w →
      total (3*(v-w)) (3*v-w) j ≤ U*(3*v-w)
lemma Upper.barrierOf (b : Upper G col D S T i k d p r c)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 19 ≤ k)
    (room : 42*((core18 G col i D S T).card + c) ≤ D.card)
    (lim : farLinks G col i S T ≤ F) :
    barrier k c F (core18 G col i D S T).card := by
  let A := core18 G col i D S T
  have a : HighCost G D A c := b.cost
  have bd := (a.near (by unfold A;omega)).1
  obtain ⟨U,s,eq⟩ := b.seed
  have exits := includeExits reg s eq (lo.trans_eq b.choice.rank.symm) a b.data.pos room
  refine ⟨fun l => (a.min l).trans_le bd,fun l => (a.low l).trans_le bd,
    fun l => (a.tiny l).trans_le bd,fun j small dep => ?_⟩
  let V := A ∩ depths G D (level j)
  have size : A.card ≤ V.card + loss c F (level j) := by
    refine stripTwice reg a.sub exits _ ?_
    intro h hh
    exact (shallowLinks16 reg b.shore b.choice.deep rfl (by omega : h+2 ≤ level k)).trans lim
  have strip := (relativeStrip reg a.sub (level j)).trans (Nat.add_le_add_right bd _)
  have no (m) (le : m ≤ 2*j) (cyc : ringIn G V m) : False := by
    have := rankRegular col reg b.choice.no le (ring_mono inter_subset_right cyc)
    rw [b.choice.rank] at this
    omega
  refine ⟨V.card,boundary G V,size,card_le_card inter_subset_left,strip,?_⟩
  intro v w den vu cw
  exact moore col reg (by omega) den ((Nat.mul_le_mul cw vu).trans_eq (mul_comm _ _)) no
lemma barrier.mono {l a b : ℕ} (p : barrier k c F t) (u : l ≤ k)
    (x : c ≤ a) (y : F ≤ b) : barrier l a b t := by
  obtain ⟨min,low,tiny,walk⟩ := p
  refine ⟨fun h => (min h).trans_le (by omega),fun h => (low h).trans_le (by omega),
    fun h => (tiny h).trans_le (by omega),fun j hj hdep => ?_⟩
  obtain ⟨v,w,lo,hi,cut,g⟩ := walk j (hj.trans_le u) (hdep.trans_le (levelMono u))
  exact ⟨v,w,lo.trans (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ x)
    (Nat.mul_le_mul_left _ y)) _),hi,by omega,g⟩
end Alpine.High
end

-- HighRows
namespace Alpine.High
open Grove Canopy
variable {k c f t l h j : ℕ}
def pass16 (j k c f l h : ℕ) (r : List ℕ) :=
  let d := loss c f (level j)
  decide (j < k) && decide (level j < level k) && jumps j (2*c+d) (2*c+h) h (l-d) r
lemma barrier.raise (p : barrier k c f t) (lo : l ≤ t)
    (j h : ℕ) (r : List ℕ) (ok : pass16 j k c f l h r = true) : h+1 ≤ t := by
  simp only [pass16,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨U,C,a,b,cut,m⟩ := p.2.2.2 j ok.1.1 ok.1.2
  by_contra! bad
  have := jumps.sound ok.2 (by omega : l-loss c f (level j) ≤ U)
    (by omega : C ≤ _) (by omega) m
  omega
def paid16 (c l : ℕ) :=
  (decide (165 ≤ l) && decide (2*c ≤ 45)) || (decide (760 ≤ l) && decide (2*c ≤ 59)) ||
  (decide (7600 ≤ l) && (decide (2*c ≤ 72) ||
  decide (2^(2*c+69) ≤ l^12) || decide (2^(2*c+126) ≤ l^16) ||
  decide (2^(2*c+340) ≤ l^28)))
lemma barrier.close (p : barrier k c f t) (lo : l ≤ t) (ok : paid16 c l = true) : False := by
  simp only [paid16,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with (⟨a,b⟩|⟨a,b⟩)|⟨sz,pay⟩
  · have := p.2.2.1 (by omega);omega
  · have := p.2.1 (by omega);omega
  have h := p.1 (by omega)
  unfold price18 fee18 at h
  have step {a b} (e : 2^(2*c+a) ≤ l^b) : 2*c+a ≤ Nat.log 2 (t^b) := by
    have z := Nat.log_mono_right (b:=2) (e.trans (Nat.pow_le_pow_left lo b))
    rwa [Nat.log_pow (by decide)] at z
  rcases pay with ((e|e)|e)|e
  · omega
  all_goals have := step e; omega
def fitsBlock16 (a b c t : ℕ) :=
  ∀ i : Fin (b+1-a), let k := i.val+a
    c ≤ 3*k-3 → (t-1)*mult16 k < min16W k c
instance (a b c t : ℕ) : Decidable (fitsBlock16 a b c t) := by unfold fitsBlock16;infer_instance
structure Cell16 (k c t : ℕ) : Prop where
  cut : c ≤ 3*k-3
  vol : min16W k c ≤ mult16 k*t
  ok : barrier k c (min c (2*k-3)) t
lemma Cell16.get (p : Cell16 k c t)
    (a b l u v : ℕ) (kl : a ≤ k) (ku : k ≤ b) (cl : l ≤ c) (cu : c ≤ u)
    (cert : fitsBlock16 a b l v) : v ≤ t ∧ barrier a u (min u (2*b-3)) t := by
  refine ⟨?_,p.ok.mono kl cu (by omega)⟩
  have x := cert ⟨k-a,by omega⟩
  simp only [Nat.sub_add_cancel kl] at x
  have le : min16W k l ≤ min16W k c := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have lt := lt_of_lt_of_le (x (cl.trans p.cut)) (le.trans p.vol)
  by_contra! h
  exact not_le_of_gt lt (by rw [mul_comm];exact Nat.mul_le_mul_right _ (show t ≤ v-1 by omega))
end Alpine.High

-- HighMask
namespace Alpine.High
open Grove Canopy Finset
variable {t k c f N W V C l h j a b d : ℕ}
def lines (D w z : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => lines D w z i + midLine D w z i
lemma lines_sum (D w z i : ℕ) : lines D w z i = ∑ r ∈ range i, midLine D w z r := by
  induction i with
  | zero => simp [lines]
  | succ i ih => rw [lines,ih,sum_range_succ]
def testMarks (l h c f a b : ℕ) :=
  let e := (a-(3*c+f)+2)/3
  let v := l-b
  let w := 2*c+b-e
  let z := 7*c+f-a-e
  decide (w < v) && decide (4*(h-a+z)*(3*v-w) < lines (3*v-w) w z 12)
lemma testMarks.sound (ok : testMarks l h c f a b = true)
    (lo : l ≤ t) (hi : t ≤ h) (le : a ≤ t-N) (up : t-N ≤ b)
    (vn : V ≤ N) (nt : N ≤ t) (span : t+d ≤ V+7*c+f)
    (lim : t ≤ N+3*c+f+3*d) (cap : W+N+d ≤ 2*c+t)
    (count : eleven N W (N-V)) : False := by
  let e := (a-(3*c+f)+2)/3
  let v := l-b
  let w := 2*c+b-e
  let z := 7*c+f-a-e
  have E : e ≤ d := by unfold e;omega
  have sz : v ≤ N := by unfold v;omega
  have cut : W ≤ w := by unfold w;omega
  have genuine : N-V ≤ z := by unfold z;omega
  simp only [testMarks,Bool.and_eq_true,decide_eq_true_eq] at ok
  have h := count v w z ok.1 sz cut genuine
  rw [← lines_sum] at h
  exact not_le_of_gt ok.2 (h.trans (Nat.mul_le_mul_right _ (by omega)))
def sweep (l h c f m : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (3*c+f+3*(m-1) < a)
  | a, b::r => testMarks l h c f a b && sweep l h c f m (b+1) r
lemma sweep.sound {m : ℕ} {r : List ℕ} (ok : sweep l h c f m a r = true)
    (lo : l ≤ t) (hi : t ≤ h) (le : a ≤ t-N) (sm : d < m)
    (vn : V ≤ N) (nt : N ≤ t) (span : t+d ≤ V+7*c+f)
    (lim : t ≤ N+3*c+f+3*d) (cap : W+N+d ≤ 2*c+t)
    (count : eleven N W (N-V)) : False := by
  induction r generalizing a with
  | nil => simp only [sweep,decide_eq_true_eq] at ok;omega
  | cons b r ih =>
    rw [sweep,Bool.and_eq_true] at ok
    by_cases small : t-N ≤ b
    · exact testMarks.sound ok.1 lo hi le small vn nt span lim cap count
    exact ih ok.2 (by omega)
def twoChecks (l h c f m : ℕ) (u v : List ℕ) :=
  sweep l h c f m 0 u &&
    jumps 11 (9*c+f-2*m) (2*c+h-m) h (l-(7*c+f-m)) v
lemma markedBound.reject (p : markedBound t c f) (lo : l ≤ t) (hi : t ≤ h)
    (m : ℕ) (u v : List ℕ) (ok : twoChecks l h c f m u v = true) : False := by
  obtain ⟨d,V,C,N,W,vn,nt,span,cut,lim,cap,count,jump⟩ := p
  rw [twoChecks,Bool.and_eq_true] at ok
  by_cases sm : d < m
  · exact sweep.sound ok.1 lo hi (Nat.zero_le _) sm vn nt span lim cap count
  have := jumps.sound ok.2 (by omega : l-(7*c+f-m) ≤ V) (by omega : C ≤ _) (by omega) jump
  omega
lemma markedBound.mono (p : markedBound t c f) (x : c ≤ a) (y : f ≤ b) :
    markedBound t a b := by
  obtain ⟨d,V,C,N,W,vn,nt,span,cut,lim,cap,count,jump⟩ := p
  exact ⟨d,V,C,N,W,vn,nt,by omega,by omega,by omega,by omega,count,jump⟩
end Alpine.High

-- HighRoom
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d p r m t : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
private lemma shiftSix_HighRoom (sz : 480000 ≤ m) (close : 8*t ≤ m) :
    price18 m ≤ price18 (m-t) + 6 := by
  have cmp : 7*m ≤ 8*(m-t) := by omega
  apply shift (by omega) (by omega)
  · intro _; exact ratio (by omega) (by decide : 0 < 7) cmp (by decide)
  · intro _; exact ratio (by omega) (by decide : 0 < 7) cmp (by decide)
  · intro _; exact ratio (by omega) (by decide : 0 < 7) cmp (by decide)
private lemma shiftTwelve_HighRoom (sz : 480000 ≤ m) (close : 4*t ≤ m) :
    price18 m ≤ price18 (m-t) + 12 := by
  have cmp : 3*m ≤ 4*(m-t) := by omega
  apply shift (by omega) (by omega)
  · intro _; exact ratio (by omega) (by decide : 0 < 3) cmp (by decide)
  · intro _; exact ratio (by omega) (by decide : 0 < 3) cmp (by decide)
  · intro _; exact ratio (by omega) (by decide : 0 < 3) cmp (by decide)
private lemma scales_HighRoom (h : k ≤ rankLimit m) :
    (21 ≤ k → 3000000 ≤ m) ∧ (22 ≤ k → 5000000 ≤ m) := by
  by_cases a : m < 3000000
  · have x : rankLimit m ≤ 20 := by
      unfold rankLimit
      simp only [a,if_true]
      split_ifs <;> decide
    omega
  by_cases b : m < 5000000
  · have x : rankLimit m ≤ 21 := by
      unfold rankLimit
      simp only [b,if_true]
      split_ifs <;> decide
    omega
  omega
set_option maxHeartbeats 600000 in
private lemma upperRoom_HighRoom (h : k ≤ rankLimit m) (sz : 480000 ≤ m) (hi : k ≤ 24)
    (cap : c ≤ 3*k-3) (half : 2*t ≤ m) (large : m < 42*(t+c))
    (charge : price18 t + 2 + price18 (m-t) ≤
      max (price18 m) (price18 (m-t)+1) + 2*c) :
    k ≤ 20 ∧ t < 60000 := by
  have a := shift28 (m:=m) (s:=m-t) (by omega) (by omega)
  have sm : t < 300000 := by
    by_contra! h
    have := (show 169 ≤ price18 300000 by decide).trans (price18Mono16 h)
    omega
  obtain ⟨mid,top⟩ := scales_HighRoom h
  have low : k ≤ 20 := by
    by_contra! x
    have := mid x
    have := shiftSix_HighRoom (t:=t) sz (by omega)
    have := (show 131 ≤ price18 71000 by decide).trans
      (price18Mono16 (by omega : 71000 ≤ t))
    have step : 22 ≤ k := by omega
    have := top step
    have := (show 143 ≤ price18 118000 by decide).trans
      (price18Mono16 (by omega : 118000 ≤ t))
    omega
  have up : t < 120000 := by
    by_contra! h
    have := (show 143 ≤ price18 120000 by decide).trans (price18Mono16 h)
    omega
  have := shiftTwelve_HighRoom (t:=t) sz (by omega)
  refine ⟨low,?_⟩
  by_contra! l
  have := (show 127 ≤ price18 60000 by decide).trans (price18Mono16 l)
  omega
theorem Upper.room (b : Upper G col D S T i k d p r c)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 19 ≤ k) (hi : k ≤ 24) :
    42*((core18 G col i D S T).card + c) ≤ D.card := by
  let A := core18 G col i D S T
  have h : HighCost G D A c := b.cost
  change 42*(A.card+c) ≤ D.card
  by_contra! large
  have sz := h.size
  have cap := b.data.small
  have ct := h.charge
  have mn := h.min (by omega)
  obtain ⟨low,sm⟩ := upperRoom_HighRoom b.limit sz hi cap h.half large (by omega)
  have := shiftSix_HighRoom (t:=A.card) sz (by omega)
  have cost : boundary G A ≤ 119 := by omega
  have out : cross G A Dᶜ ≤ 62 := by have := h.exits;omega
  have dep := levelMono lo
  rw [show level 19 = 9 by decide] at dep
  have fl : farLinks G col i S T ≤ 37 := by
    have := b.data.far
    have := b.shore.surplus
    omega
  have links := (shallowLinks16 reg b.shore b.choice.deep (show A = _ from rfl)
    (j:=4) (by omega)).trans fl
  let V := A ∩ depths G D 5
  have er : A.card ≤ V.card + 2477 := erosion reg h.sub 4 out links
  have bd : boundary G V + V.card ≤ boundary G A + A.card := relativeStrip reg h.sub 5
  have ok : jumps 15 2596 60119 60000 8895 [17162,49661,98529] = true := by decide
  have big : 60000 < V.card := by
    apply jumps.sound (C:=boundary G V) ok (by omega) (by omega) (by omega)
    intro x y den small cp
    apply moore col reg (by omega) den (by rw [mul_comm _ x];exact Nat.mul_le_mul small cp)
    intro a le cyc
    have r : rank16 col D ≤ 15 := rankRegular col reg b.choice.no le
      (ring_mono (show V ⊆ depths G D (level 15) from inter_subset_right) cyc)
    rw [b.choice.rank] at r
    omega
  have := card_le_card (show V ⊆ A from inter_subset_left)
  omega
end Alpine.High

-- HighBubble
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k H i : ℕ} {G : SimpleGraph (Fin n)} {D S T : Finset (Fin n)}
    {x y v : Fin n} {col : G.Coloring (Fin 2)} {p q : List (Fin n)}
def bubble {V : Type} [Fintype V] (G : SimpleGraph V) (D : Finset V) (v : V) :=
  insert v (depths G D 2 ∪ nbr G (depths G D 1) v)
lemma memBubble {V : Type} [Fintype V] {G : SimpleGraph V} {D : Finset V} {x v : V}
    (m : x ∈ bubble G D v) :
    x = v ∨ x ∈ depths G D 2 ∨ x ∈ nbr G (depths G D 1) v :=
  (mem_insert.mp m).imp_right mem_union.mp
lemma toBubble {V : Type} [Fintype V] {G : SimpleGraph V}
    {D T : Finset V} {x y v : V} {p : List V} (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (hy : y ∈ depths G D i) (hp : p ∈ routes G T i x y) (endp : p.getLast? = some v) :
    y ∈ bubble G D v ∧ p ∈ routes G (bubble G D v) i x y := by
  induction i generalizing x y p with
  | zero =>
    rw [show p = [y] from mem_singleton.mp hp] at endp ⊢
    obtain rfl : y = v := by simpa using endp
    exact ⟨mem_insert_self _ _,mem_singleton_self _⟩
  | succ i ih =>
    obtain ⟨z,hz,a⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp a
    obtain ⟨ne,edge⟩ := mem_erase.mp hz
    have e := (mem_filter.mp edge).2
    have u := depthStep reg hy e
    obtain ⟨w,ew⟩ := starts hq
    have last : q.getLast? = some v := by rwa [ew] at endp ⊢
    obtain ⟨s,t⟩ := ih u hq last
    refine ⟨mem_insert_of_mem ?_,mem_biUnion.mpr ⟨z,mem_erase.mpr ⟨ne,mem_filter.mpr
      ⟨s,e⟩⟩,mem_image.mpr ⟨q,t,rfl⟩⟩⟩
    cases i with
    | zero =>
      rw [show q = [z] from mem_singleton.mp hq] at last
      obtain rfl : z = v := by simpa using last
      exact mem_union_right _ (mem_filter.mpr ⟨hy,e.symm⟩)
    | succ i => exact mem_union_left _ (depth_mono reg D (by omega : 2 ≤ i.succ.succ) hy)
lemma nearIndex {j : ℕ} [NeZero j] (lo : 16 ≤ j) (a b : Fin j)
    (e : b = a+1 ∨ b=a-1) :
    let z := (a.val-b.val)+(b.val-a.val)
    min z (j-z) ≤ 1 := by
  intro z
  have cmp (i t : Fin j) (eq : t = i+1) :=
    show i.val+1=t.val ∨ i.val+1=j ∧ t.val=0 by
      rw [eq]; exact Grove.next (by omega) _
  rcases e with e|e
  · have := cmp a b e
    unfold z;omega
  have := cmp b a (by rw [e,sub_add_cancel])
  unfold z;omega
lemma clearBubble (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sel : HighChoice G col D S k) (lo : 19 ≤ k) (d : v ∈ D) :
    clear G (bubble G D v) 8 := by
  apply forest_of_no_ring col
  intro m cap ring
  obtain ⟨l,e⟩ := evenRing col ring
  have lower : 8 ≤ l := by
    by_contra! h
    exact sel.no _ _ (by omega) ring
  have upper : l = 8 := by omega
  rw [show m=2*l by omega] at ring
  obtain ⟨_,f,mem,adj⟩ := ring
  have nz : NeZero (2*l) := ⟨by omega⟩
  have cyc (a) := adj a (a+1) (Grove.next (by omega) a)
  have short (t) (r : ringIn G (halo G (univ.image f)) t) : (2*l)/2+3 ≤ t := by
    by_contra! h
    exact sel.no _ _ (by omega) r
  have inside (a) : f a ∈ D := by
    rcases memBubble (mem a) with e|m
    · exact e.symm ▸ d
    rcases m with t|t
    · exact (depth_bounds reg D 2).1 t
    exact (depth_bounds reg D 1).1 (mem_filter.mp t).1
  have impossible : ¬ candidate G col D l := by
    intro c
    have := rankMin c
    rw [sel.rank] at this
    omega
  apply impossible
  refine ⟨lower,f,adj,?_⟩
  by_cases hit : v ∈ univ.image f
  · obtain ⟨a,_,eq⟩ := mem_image.mp hit
    right
    refine ⟨by omega,a,false,fun t => ?_⟩
    let j := (t.val-a.val)+(a.val-t.val)
    let w := min j (2*l-j)
    have atMost : bandDepth l w false ≤ w := by unfold bandDepth; split_ifs; omega
    rcases memBubble (mem t) with u|m
    · have h := f.injective (u.trans eq.symm)
      rw [h]
      change f a ∈ depths G D (bandDepth l (min ((a.val-a.val)+(a.val-a.val))
        (2*l-((a.val-a.val)+(a.val-a.val)))) false)
      simp [bandDepth,upper,depths,inside a]
    rcases m with t2|t1
    · have h : bandDepth l w false ≤ 2 := by
        by_cases low : l = 8
        · simp [bandDepth,low]
        omega
      exact depth_mono reg D h t2
    obtain ⟨b,ab⟩ := mem_filter.mp t1
    rw [← eq] at ab
    have e := (chord (by omega : 3 ≤ 2*l) cyc short a t ab).imp
      (fun h => f.injective h) (fun h => f.injective h)
    have c := nearIndex (by omega : 16 ≤ 2*l) a t e
    exact depth_mono reg D (show bandDepth l w false ≤ 1 by apply atMost.trans; unfold w j;omega) b
  have deep (a) : f a ∈ depths G D 1 := by
    rcases memBubble (mem a) with e|m
    · exact (hit (e ▸ mem_image_of_mem f (mem_univ a))).elim
    rcases m with t|t
    · exact depth_mono reg D (by decide : 1 ≤ 2) t
    exact (mem_filter.mp t).1
  refine .inl (.inr (.inl ⟨by omega,image_subset_iff.mpr (fun x _ => deep x),fun i => ?_⟩))
  apply le_trans _ (by decide : 1 ≤ 2)
  apply card_le_one.mpr
  have adjV (x) (hx : x ∈ (univ.image f).filter (fun u => col u ≠ i ∧ u ∉ depths G D 2)) :
      G.Adj v x ∧ x ∈ univ.image f := by
    obtain ⟨m,_,out⟩ := mem_filter.mp hx
    refine ⟨?_,m⟩
    obtain ⟨a,_,rfl⟩ := mem_image.mp m
    rcases memBubble (mem a) with e|s
    · exact (hit (e ▸ mem_image_of_mem f (mem_univ a))).elim
    exact (mem_filter.mp (s.resolve_left out)).2
  intro x hx y hy
  exact (clean (by omega : 5 ≤ 2*l) reg cyc short rfl).2 (adjV x hx).1 (adjV y hy).1
    (fun e => hit (e.mpr (adjV x hx).2)) (fun e => hit (e.mpr (adjV y hy).2))
theorem uniqueEight (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (sel : HighChoice G col D S k) (lo : 19 ≤ k)
    (sx : x ∈ S) (e : G.Adj x y)
    (hp : p ∈ ball G T 8 x y) (hq : q ∈ ball G T 8 x y)
    (eq : p.getLast? = q.getLast?) : p = q := by
  obtain ⟨v,endp⟩ : ∃ v, p.getLast? = some v := by
    obtain ⟨_,_,u⟩ := extract hp
    obtain ⟨_,rfl⟩ := starts u
    exact ⟨_,List.getLast?_eq_getLast_of_ne_nil (by simp)⟩
  have dep : 8+1 ≤ level k := le_trans (by decide : 9 ≤ level 19) (levelMono lo)
  have ys := depthStep reg (depth_mono reg D dep (sel.deep sx)) e
  have here {w} (a : w ∈ ball G T 8 x y) (b : w.getLast? = some v) :
      y ∈ bubble G D v ∧ w ∈ ball G (bubble G D v) 8 x y ∧ v ∈ D := by
    obtain ⟨i,hi,t⟩ := extract a
    have d := depth_mono reg D hi ys
    obtain ⟨m,l⟩ := toBubble reg d t b
    have last := (walkWithin reg (depth_mono reg D (by omega : 0+i ≤ 8) ys) t).1
    obtain ⟨_,ew⟩ := List.getLast?_eq_some_iff.mp b
    exact ⟨m,toBall l hi,last (by rw [ew]; simp)⟩
  obtain ⟨m,l,d⟩ := here hp endp
  exact same (clearBubble reg sel lo d) m e l (here hq (eq.symm.trans endp)).2.1 eq
end Alpine.High
end

-- HighEight
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
def liveEight (k : ℕ) (C : ℕ → ℕ) :=
  8+1 ≤ level k ∧ 19 ≤ k ∧
  ∀ z : Fin (8+1), capOK k z.val (C z.val) ∧ (2*z.val ≤ 8 → k+2*z.val < 2*C z.val)
instance (k : ℕ) (C : ℕ → ℕ) : Decidable (liveEight k C) := by unfold liveEight;infer_instance
section
variable {n k i j : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {x y : Fin n} {p q : List (Fin n)} {col : G.Coloring (Fin 2)} {C R E W P : ℕ → ℕ}
theorem okEight (h : Meeting G T f a b x y p q i j)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (sel : HighChoice G col D S k)
    (mem : ∀ r, f r ∈ S) (color : col x = col y)
    (run : liveEight k C) (le : i+j ≤ 2*8) :
    (i+j)%2=0 ∧ 8 < i+j ∧ 2*C ((i+j)/2) ≤ k+i+j ∧
    2*C ((i+j)/2) ≤ (b-a).val+i+j := by
  obtain ⟨u,e⟩ := h.parity col color
  obtain ⟨ok,small⟩ := run.2.2 ⟨(i+j)/2,by omega⟩
  dsimp only at ok small
  have L := capGap h reg sel mem (by omega) ok
  have R := capGap h.swap reg sel mem (by omega) ok
  have := gaps _ _ h.diff
  exact ⟨by omega,by omega,by omega,L⟩
end
variable {n k d B L : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p : List (Fin n)} {v : Fin n} {C R E W P : ℕ → ℕ}
    [Nonempty (Fin n)] {U : Finset (List (Fin n))}
    (b : Branch16 G col D S T i k d f)
include b
lemma Branch16.positiveEight (run : liveEight k C) (m : p ∈ walks G col S T i 8) :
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
    have win := uniqueEight b.reg b.sel run.2.1 h e (toBall r le) (toBall z' (Nat.zero_le _)) t
    have l := congrArg List.length win
    simp [steps,l] at pos
  have h : Meeting G T f a u y (tip p) p [tip p] (steps p) 0 :=
    ⟨b.cyc,same,b.out,b.sub hy,b.sub second,e,g,r,z,t⟩
  have := (okEight h b.reg b.sel b.mem
    ((root_mem hy).2.1.trans (root_mem second).2.1.symm) run (by omega)).2.1
  omega
lemma Branch16.packRadiusEight (run : liveEight k C) (fit : fitsRadius k 8 C R)
    (sub : U ⊆ walks G col S T i 8) (endp : ∀ p ∈ U, tip p = v) :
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
    exact a.distinct u v eq (uniqueEight b.reg b.sel run.2.1 x (a.spoke u) (a.route u) q (a.ends u v))
  let L (w : ↥U) := steps w.val
  have len (w : ↥U) : 0 < L w ∧ L w ≤ 8 :=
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
    obtain ⟨par,_,a1,a2⟩ := okEight h b.reg b.sel b.mem (a.color u w) run (by omega)
    have := ok par a1
    omega
  rw [← sum_coe_sort U (fun p => R (steps p))]
  refine pack16 a.pos (fun w => R (L w)) ?_ gap
  intro w
  have ok := facts w
  simp only [Nat.sub_add_cancel (len w).1] at ok
  exact ⟨ok.1,ok.2.1⟩
lemma Branch16.payEight {only : Bool} (run : liveEight k C) (ok : pays k 8 C R W B only)
    (color : only = true → col v = i) :
    payload G col S T i 8 v W ≤ B := by
  let U := (walks G col S T i 8).filter (fun p => tip p = v)
  have size := b.packRadiusEight run ok.1 (filter_subset _ _ : U ⊆ walks G col S T i 8)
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
lemma Branch16.economyEven (run : liveEight k C) (rec : recurrence 8 W P)
    (ok : pays k 8 C R W B false) (stop : pays k 8 C E P L true)
    (odd : ∀ t : Fin 8, (t.val+1)%2=1 → W (t.val+1)=0) :
    cross G (roots G col i S) T * P 0 ≤
      B * ((middle G col i D S T).filter (fun x => col x = i)).card + L * farLinks G col i S T := by
  refine (b.weightedBound W P rec.1 (fun t ht => rec.2 ⟨t,ht⟩)
    (fun _ m => b.positiveEight run m)
    (fun _ _ c => b.payEight run stop (fun _ => c))).trans (Nat.add_le_add_right ?_ _)
  let A := middle G col i D S T
  have cmp (x) (_ : x ∈ A) : payload G col S T i 8 x W ≤ if col x = i then B else 0 := by
    split
    · exact b.payEight run ok (by simp)
    rename_i c
    apply le_of_eq
    apply sum_eq_zero
    intro p hp
    obtain ⟨m,endp⟩ := mem_filter.mp hp
    have ⟨l,u,_⟩ := b.word m
    have h := odd ⟨steps p-1,by omega⟩
    simp only [Nat.sub_add_cancel l] at h
    obtain ⟨_,_,a,y,hy,_,r⟩ := b.word m
    have eq := colorRoute col r (tipSpec r)
    rw [endp,(root_mem hy).2.1] at eq
    exact h (by omega)
  refine (sum_le_sum cmp).trans ?_
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]
end Alpine.High
end

-- HighEven
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
private def vector_HighEven (l : List ℕ) (j : ℕ) := (l[j]?).getD 0
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} [Nonempty (Fin n)]
    (b : Branch16 G col D S T i k d f)
include b
set_option maxHeartbeats 1600000 in
theorem Branch16.small21 (e : k = 21) :
    666 * cross G (roots G col i S) T ≤
      21 * ((middle G col i D S T).filter (fun x => col x = i)).card + 174 * farLinks G col i S T := by
  subst k
  rw [mul_comm 666]
  exact b.economyEven (C:=vector_HighEven [20, 18, 17, 16, 15, 15, 13, 11, 11])
    (W:=vector_HighEven [0, 0, 17, 0, 11, 0, 5, 0, 3]) (P:=vector_HighEven [666, 333, 158, 79, 34, 17, 6, 3, 0])
    (R:=vector_HighEven [0, 1, 17, 1, 11, 1, 5, 1, 3]) (E:=vector_HighEven [0, 1, 19, 1, 5, 1, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1600000 in
theorem Branch16.small22 (e : k = 22) :
    794 * cross G (roots G col i S) T ≤
      22 * ((middle G col i D S T).filter (fun x => col x = i)).card + 220 * farLinks G col i S T := by
  subst k
  rw [mul_comm 794]
  exact b.economyEven (C:=vector_HighEven [21, 20, 18, 17, 16, 15, 15, 13, 11])
    (W:=vector_HighEven [0, 0, 17, 0, 11, 0, 9, 0, 3]) (P:=vector_HighEven [794, 397, 190, 95, 42, 21, 6, 3, 0])
    (R:=vector_HighEven [0, 1, 17, 1, 11, 1, 9, 1, 3]) (E:=vector_HighEven [0, 1, 19, 1, 5, 1, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1600000 in
theorem Branch16.small23 (e : k = 23) :
    794 * cross G (roots G col i S) T ≤
      23 * ((middle G col i D S T).filter (fun x => col x = i)).card + 230 * farLinks G col i S T := by
  subst k
  rw [mul_comm 794]
  exact b.economyEven (C:=vector_HighEven [21, 20, 18, 17, 16, 15, 15, 13, 11])
    (W:=vector_HighEven [0, 0, 17, 0, 11, 0, 9, 0, 3]) (P:=vector_HighEven [794, 397, 190, 95, 42, 21, 6, 3, 0])
    (R:=vector_HighEven [0, 1, 17, 1, 11, 1, 9, 1, 3]) (E:=vector_HighEven [0, 1, 19, 1, 5, 1, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1600000 in
theorem Branch16.small24 (e : k = 24) :
    1066 * cross G (roots G col i S) T ≤
      24 * ((middle G col i D S T).filter (fun x => col x = i)).card + 294 * farLinks G col i S T := by
  subst k
  rw [mul_comm 1066]
  exact b.economyEven (C:=vector_HighEven [23, 21, 20, 18, 17, 16, 15, 15, 13])
    (W:=vector_HighEven [0, 0, 17, 0, 13, 0, 9, 0, 5]) (P:=vector_HighEven [1066, 533, 258, 129, 58, 29, 10, 5, 0])
    (R:=vector_HighEven [0, 1, 17, 1, 13, 1, 9, 1, 5]) (E:=vector_HighEven [0, 1, 21, 1, 5, 1, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide)
end Alpine.High
end

-- HighVolume
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r t : ℕ} {G : SimpleGraph (Fin n)} {D U S T A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma evenSideSize (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (col : G.Coloring (Fin 2)) (i : Fin 2) (D S T : Finset (Fin n)) :
    6*((middle G col i D S T).filter (fun x => col x = i)).card ≤
      3*(core18 G col i D S T).card + boundary G (core18 G col i D S T) := by
  let A := core18 G col i D S T
  have cmp : ((middle G col i D S T).filter (fun x => col x = i)).card ≤
      (A.filter (fun x => col x = i)).card :=
    card_le_card (filter_subset_filter _ subset_union_left)
  obtain ⟨x,y,z⟩ := colorSides (B:=A) col i reg rfl rfl
  change _ ≤ 3*A.card + boundary G A
  omega
def evenBound (k p f t c : ℕ) :=
  if k = 21 then 3996*p ≤ 1044*f + 63*t + 42*c
  else if k = 22 then 4764*p ≤ 1320*f + 66*t + 44*c
  else if k = 23 then 4764*p ≤ 1380*f + 69*t + 46*c
  else 6396*p ≤ 1764*f + 72*t + 48*c
lemma Upper.evenVolume [Nonempty (Fin n)] (b : Upper G col D S T i k d p r c)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 21 ≤ k) (hi : k ≤ 24) :
    evenBound k p (farLinks G col i S T) (core18 G col i D S T).card c := by
  obtain ⟨inst,f,eq,cyc⟩ := b.anchor.ring
  let a : Branch16 G col D S T i k d f := ⟨reg,b.choice,b.anchor,b.shore,eq,cyc⟩
  have size := b.room reg (by omega) hi
  have cut := (b.cost.near (by omega)).1
  have side := evenSideSize reg col i D S T
  have count : cross G (roots G col i S) T = p := (b.shore.firstSteps reg rfl).trans b.step.symm
  rcases (by omega : k=21 ∨ k=22 ∨ k=23 ∨ k=24) with e|e|e|e
  · have h := a.small21 e
    rw [count] at h
    simp [evenBound,e]
    omega
  · have h := a.small22 e
    rw [count] at h
    simp [evenBound,e]
    omega
  · have h := a.small23 e
    rw [count] at h
    simp [evenBound,e]
    omega
  · have h := a.small24 e
    rw [count] at h
    simp [evenBound,e]
    omega
end Alpine.High
end

-- HighShapes
namespace Alpine.High
open Grove Canopy
variable {k c p f t : ℕ}
def weightLower (k p f t c : ℕ) :=
  if k ≤ 20 then 60*p ≤ t+15*f else evenBound k p f t c
def band (k c f t : ℕ) :=
  let u := max f (max (c-k) ((c-2)/2))
  if k ≤ 20 then 180+45*u ≤ t
  else if k = 21 then 11988+2952*u ≤ 63*t+42*c
  else if k = 22 then 14292+3444*u ≤ 66*t+44*c
  else if k = 23 then 14292+3384*u ≤ 69*t+46*c
  else 19188+4632*u ≤ 72*t+48*c
lemma derived {q : ℕ} (a : c ≤ k+f) (b : c ≤ 3*q+2*f) (pos : 1 ≤ q)
    (step : p = 3*q+f) (lo : weightLower k p f t c) : band k c f t := by
  let u := max f (max (c-k) ((c-2)/2))
  have sz : u ≤ 2*(q-1)+f := by unfold u;omega
  unfold weightLower evenBound at lo
  change (if k ≤ 20 then 180+45*u ≤ t
    else if k = 21 then 11988+2952*u ≤ 63*t+42*c
    else if k = 22 then 14292+3444*u ≤ 66*t+44*c
    else if k = 23 then 14292+3384*u ≤ 69*t+46*c
    else 19188+4632*u ≤ 72*t+48*c)
  split_ifs at lo ⊢ <;> omega
structure Frame (k c f t : ℕ) : Prop where
  range : 19 ≤ k ∧ k ≤ 24
  cut : c ≤ 3*k-3
  far : f ≤ 2*k-3
  vol : band k c f t
  plain : barrier k c f t
  marks : markedBound t c f
lemma Frame.limits (x : Frame k c f t) :
    180 ≤ t ∧ c ≤ 69 ∧ f ≤ 45 := by
  have := x.range
  have := x.cut
  have := x.far
  have b := x.vol
  unfold band at b
  dsimp only at b
  split_ifs at b <;> omega
end Alpine.High

-- HighPoint0
namespace Alpine.High
open Grove Canopy
variable {k c f t : ℕ}
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point180 (x : Frame k c f t) (lo : 180 ≤ t) : 630 ≤ t := by
  by_contra! hi
  have bound : c ≤ 21 ∧ f ≤ 9 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  have y := x.plain.mono x.range.1 bound.1 bound.2
  exact y.close lo (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point630 (x : Frame k c f t) (lo : 630 ≤ t) : 945 ≤ t := by
  by_contra! hi
  have bound : c ≤ 35 ∧ f ≤ 16 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  have y := x.plain.mono x.range.1 bound.1 bound.2
  exact not_le_of_gt hi (y.raise lo 9 944 [546, 578, 622, 692, 788, 892, 1264] (by decide))
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point945 (x : Frame k c f t) (lo : 945 ≤ t) : 1054 ≤ t := by
  by_contra! hi
  have bound : c ≤ 39 ∧ f ≤ 19 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  have y := x.plain.mono x.range.1 bound.1 bound.2
  exact not_le_of_gt hi (y.raise lo 9 1053 [846, 863, 879, 893, 905, 915, 923, 929, 934, 938, 948, 993, 1250] (by decide))
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1054 (x : Frame k c f t) (lo : 1054 ≤ t) : 1101 ≤ t := by
  by_contra! hi
  have bound : c ≤ 40 ∧ f ≤ 20 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1100) 15
    [131, 145, 153, 161, 168, 175, 182]
    [770, 773, 782, 809, 886, 1743] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1101 (x : Frame k c f t) (lo : 1101 ≤ t) : 1160 ≤ t := by
  by_contra! hi
  have bound : c ≤ 42 ∧ f ≤ 21 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1159) 20
    [135, 147, 153, 157, 161, 164, 167, 170, 172, 175, 177, 180, 183, 186, 190, 194, 197, 201, 204]
    [820, 860, 971, 2314] (by decide)
end Alpine.High

-- HighPoint1
namespace Alpine.High
open Grove Canopy
variable {k c f t : ℕ}
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1160 (x : Frame k c f t) (lo : 1160 ≤ t) : 1215 ≤ t := by
  by_contra! hi
  have bound : c ≤ 44 ∧ f ≤ 22 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1214) 22
    [141, 153, 157, 161, 164, 166, 169, 172, 174, 175, 177, 178, 180, 181, 183, 184, 186, 187, 189, 190, 192, 193, 195, 196, 198, 200, 202, 205, 208, 211, 215, 217]
    [854, 859, 872, 905, 994, 2005] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1215 (x : Frame k c f t) (lo : 1215 ≤ t) : 1305 ≤ t := by
  by_contra! hi
  have bound : c ≤ 45 ∧ f ≤ 24 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1304) 23
    [147, 160, 166, 170, 173, 175, 178, 180, 183, 186, 188, 190, 192, 194, 195, 197, 198, 200, 201, 203, 205, 207, 210, 213, 217, 221, 225]
    [922, 982, 1127, 2970] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1305 (x : Frame k c f t) (lo : 1305 ≤ t) : 1402 ≤ t := by
  by_contra! hi
  have bound : c ≤ 47 ∧ f ≤ 27 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1401) 24
    [156, 171, 179, 184, 188, 191, 194, 197, 200, 203, 206, 209, 212, 215, 218, 221, 224, 228, 233, 237]
    [995, 1047, 1167, 2302] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1402 (x : Frame k c f t) (lo : 1402 ≤ t) : 1498 ≤ t := by
  by_contra! hi
  have bound : c ≤ 49 ∧ f ≤ 29 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1497) 25
    [167, 184, 194, 203, 210, 216, 222, 228, 234, 241, 248]
    [1080, 1134, 1258, 2460] (by decide)
end Alpine.High

-- HighPoint2
namespace Alpine.High
open Grove Canopy
variable {k c f t : ℕ}
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1498 (x : Frame k c f t) (lo : 1498 ≤ t) : 1608 ≤ t := by
  by_contra! hi
  have bound : c ≤ 52 ∧ f ≤ 31 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1607) 31
    [174, 191, 199, 206, 211, 215, 218, 220, 222, 223, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 240, 241, 243, 244, 246, 247, 249, 250, 252, 253, 255, 256, 258, 259, 262, 265, 269, 273, 277]
    [1158, 1211, 1322, 2178] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1608 (x : Frame k c f t) (lo : 1608 ≤ t) : 1740 ≤ t := by
  by_contra! hi
  have bound : c ≤ 54 ∧ f ≤ 34 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1739) 31
    [185, 203, 213, 220, 227, 232, 237, 240, 242, 244, 247, 249, 250, 252, 253, 255, 257, 259, 262, 265, 268, 271, 274, 277, 280, 284, 286]
    [1238, 1261, 1307, 1416, 2057] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1740 (x : Frame k c f t) (lo : 1740 ≤ t) : 1864 ≤ t := by
  by_contra! hi
  have bound : c ≤ 57 ∧ f ≤ 37 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1863) 35
    [196, 216, 226, 235, 242, 247, 252, 256, 260, 263, 265, 267, 268, 270, 271, 273, 274, 275, 276, 277, 279, 280, 282, 283, 285, 286, 288, 290, 292, 295, 298, 301, 304, 308, 310]
    [1342, 1349, 1366, 1407, 1500, 1935] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1864 (x : Frame k c f t) (lo : 1864 ≤ t) : 1978 ≤ t := by
  by_contra! hi
  have bound : c ≤ 59 ∧ f ≤ 38 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 1977) 34
    [208, 231, 246, 258, 269, 279, 287, 294, 300, 307, 314]
    [1454, 1469, 1501, 1566, 1732, 3398] (by decide)
end Alpine.High

-- HighPoint3
namespace Alpine.High
open Grove Canopy
variable {k c f t : ℕ}
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point1978 (x : Frame k c f t) (lo : 1978 ≤ t) : 2107 ≤ t := by
  by_contra! hi
  have bound : c ≤ 62 ∧ f ≤ 39 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 2106) 39
    [215, 237, 250, 260, 268, 275, 280, 285, 290, 294, 298, 301, 304, 307, 309, 311, 312, 314, 315, 317, 318, 320, 321, 322, 323, 324, 326, 327, 329, 330, 332, 334, 336, 339]
    [1545, 1547, 1551, 1558, 1572, 1600, 1654, 1753, 2430] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point2107 (x : Frame k c f t) (lo : 2107 ≤ t) : 2224 ≤ t := by
  by_contra! hi
  have bound : c ≤ 64 ∧ f ≤ 41 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 2223) 40
    [225, 250, 265, 277, 287, 297, 306, 314, 321, 327, 333, 338, 343, 347, 350]
    [1659, 1661, 1664, 1670, 1681, 1700, 1734, 1791, 1978, 3750] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point2224 (x : Frame k c f t) (lo : 2224 ≤ t) : 2381 ≤ t := by
  by_contra! hi
  have bound : c ≤ 66 ∧ f ≤ 43 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 2380) 43
    [231, 256, 270, 280, 289, 297, 303, 308, 313, 318, 322, 326, 330, 333, 336, 339, 341, 344, 346, 349, 351, 353, 355, 357, 358, 360, 361, 363, 364, 366, 367]
    [1763, 1765, 1768, 1773, 1781, 1794, 1815, 1848, 1899, 1980, 2477] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point2381 (x : Frame k c f t) (lo : 2381 ≤ t) : 2737 ≤ t := by
  by_contra! hi
  have bound : c ≤ 66 ∧ f ≤ 43 := by
    obtain ⟨r,u,v,b,_⟩ := x
    unfold band at b
    dsimp only at b
    split_ifs at b <;> omega
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 2736) 35
    [234, 262, 275, 283, 290, 296, 301, 305, 309, 312, 315, 317, 319, 322, 324, 325, 327, 328, 330, 331, 333, 334, 336, 337, 339, 340, 341, 342, 343]
    [1914, 1919, 1927, 1939, 1957, 1985, 2026, 2084, 2163, 2282, 2567, 5260] (by decide)
end Alpine.High

-- HighPoint4
namespace Alpine.High
open Grove Canopy
variable {k c f t : ℕ}
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point2737 (x : Frame k c f t) (lo : 2737 ≤ t) : 3171 ≤ t := by
  by_contra! hi
  have bound : c ≤ 69 ∧ f ≤ 45 := by
    exact x.limits.2
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 3170) 36
    [249, 284, 299, 309, 316, 321, 326, 329, 332, 334, 336, 339, 341, 342, 344, 345, 347, 348, 350, 351, 353, 354, 355, 356, 357]
    [2253, 2264, 2280, 2302, 2331, 2370, 2420, 2501, 2631, 2821, 3891] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point3171 (x : Frame k c f t) (lo : 3171 ≤ t) : 4001 ≤ t := by
  by_contra! hi
  have bound : c ≤ 69 ∧ f ≤ 45 := by
    exact x.limits.2
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 4000) 20
    [238, 279, 295, 303, 307, 308, 309]
    [2670, 2680, 2694, 2714, 2741, 2778, 2828, 2892, 2971, 3064, 3166, 3272, 3376, 3471, 3552, 3900, 6635] (by decide)
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point4001 (x : Frame k c f t) (lo : 4001 ≤ t) : 4800 ≤ t := by
  by_contra! hi
  have bound : c ≤ 69 ∧ f ≤ 45 := by
    exact x.limits.2
  exact (x.marks.mono bound.1 bound.2).reject lo (by omega : t ≤ 4799) 37
    [242, 298, 326, 341, 350, 355, 358, 359, 360]
    [3745, 3921, 4050, 4137, 4192, 4232, 4261, 4282, 4297, 4308, 4315, 4355, 4624, 6527] (by decide)
end Alpine.High

-- HighPoint5
namespace Alpine.High
open Grove Canopy
variable {k c f t : ℕ}
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point4800 (x : Frame k c f t) (lo : 4800 ≤ t) : 27251 ≤ t := by
  by_contra! hi
  have bound : c ≤ 69 ∧ f ≤ 45 := by
    exact x.limits.2
  have y := x.plain.mono x.range.1 bound.1 bound.2
  exact not_le_of_gt hi (y.raise lo 13 27250 [3694, 3855, 4234, 5152, 7474, 12428, 18470, 23260, 25255, 25859, 26023, 26066, 26077, 26080, 26081, 26086, 26114, 26266, 27087, 31305] (by decide))
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point27251 (x : Frame k c f t) (lo : 27251 ≤ t) : 237907 ≤ t := by
  by_contra! hi
  have bound : c ≤ 69 ∧ f ≤ 45 := by
    exact x.limits.2
  have y := x.plain.mono x.range.1 bound.1 bound.2
  exact not_le_of_gt hi (y.raise lo 16 237906 [48968, 126069, 207753, 229316, 232426, 232827, 232878, 232884, 232885, 232891, 232926, 233130, 234319, 241195] (by decide))
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3200 in
lemma Frame.point237907 (x : Frame k c f t) (lo : 237907 ≤ t) : False := by
  have bound : c ≤ 69 ∧ f ≤ 45 := by
    exact x.limits.2
  have y := x.plain.mono x.range.1 bound.1 bound.2
  exact y.close lo (by decide)
end Alpine.High

-- HighGrid
namespace Alpine.High
theorem Frame.impossible {k c f t : ℕ} (x : Frame k c f t) : False := by
  have lo := x.limits.1
  have lo := x.point180 lo
  have lo := x.point630 lo
  have lo := x.point945 lo
  have lo := x.point1054 lo
  have lo := x.point1101 lo
  have lo := x.point1160 lo
  have lo := x.point1215 lo
  have lo := x.point1305 lo
  have lo := x.point1402 lo
  have lo := x.point1498 lo
  have lo := x.point1608 lo
  have lo := x.point1740 lo
  have lo := x.point1864 lo
  have lo := x.point1978 lo
  have lo := x.point2107 lo
  have lo := x.point2224 lo
  have lo := x.point2381 lo
  have lo := x.point2737 lo
  have lo := x.point3171 lo
  have lo := x.point4001 lo
  have lo := x.point4800 lo
  have lo := x.point27251 lo
  exact x.point237907 lo
end Alpine.High

-- HighBlock25
namespace Alpine.High
open Grove
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop0_HighBlock25 {t : ℕ} (h : 401 ≤ t) (p : barrier 25 28 (min 28 (2*27-3)) t) : False := by
  have h := p.raise h 9 801 [334, 371, 454, 608, 864] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop29_HighBlock25 {t : ℕ} (h : 1810 ≤ t) (p : barrier 25 49 (min 49 (2*27-3)) t) : False := by
  have h := p.raise h 11 6219 [1460, 1549, 1729, 2048, 2602, 3424, 4192, 4869, 5347, 5609, 5733, 5788, 5812, 5822, 5826, 5827, 5828, 5833, 5860, 6004, 6742] (by decide)
  have h := p.raise h 13 28959 [11786, 21557, 26716, 27899, 28108, 28291, 29185] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop50_HighBlock25 {t : ℕ} (h : 3001 ≤ t) (p : barrier 25 62 (min 62 (2*27-3)) t) : False := by
  have h := p.raise h 11 4565 [2557, 2620, 2712, 2840, 3004, 3191, 3383, 3557, 3702, 3814, 3894, 3951, 3992, 4021, 4041, 4055, 4064, 4070, 4074, 4077, 4079, 4080, 4081, 4086, 4111, 4246, 5239] (by decide)
  have h := p.raise h 13 27847 [4049, 5602, 9400, 15999, 22623, 25647, 26500, 26704, 26751, 26762, 26765, 26770, 26797, 26939, 27680, 31384] (by decide)
  have h := p.raise h 15 96031 [71726, 110347] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop63_HighBlock25 {t : ℕ} (h : 4301 ≤ t) (p : barrier 25 63 (min 63 (2*27-3)) t) : False := by
  have h := p.raise h 11 4439 [3851, 3881, 3901, 3915, 3924, 3931, 3936, 3940, 3943, 3945, 3946, 3947, 3948, 3953, 3980, 4122, 5147] (by decide)
  have h := p.raise h 13 27751 [3555, 4106, 5602, 9231, 15654, 22243, 25419, 26352, 26583, 26637, 26650, 26653, 26654, 26659, 26685, 26823, 27548, 31195] (by decide)
  have h := p.raise h 15 68815 [70574] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop64_HighBlock25 {t : ℕ} (h : 4410 ≤ t) (p : barrier 25 64 (min 64 (2*27-3)) t) : False := by
  have h := p.raise h 13 27653 [3315, 3363, 3489, 3813, 4629, 6862, 11991, 18716, 23879, 25834, 26368, 26499, 26531, 26538, 26540, 26541, 26546, 26573, 26716, 27471, 31282] (by decide)
  have h := p.raise h 15 70559 [69538, 120908] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop65_HighBlock25 {t : ℕ} (h : 4518 ≤ t) (p : barrier 25 65 (min 65 (2*27-3)) t) : False := by
  have h := p.raise h 13 27553 [3440, 3568, 3894, 4704, 6890, 11861, 18355, 23573, 25645, 26230, 26378, 26414, 26423, 26425, 26426, 26431, 26458, 26603, 27372, 31272] (by decide)
  have h := p.raise h 15 72287 [68667, 108509] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop66_HighBlock25 {t : ℕ} (h : 4626 ≤ t) (p : barrier 25 66 (min 66 (2*27-3)) t) : False := by
  have h := p.raise h 13 27452 [3559, 3747, 4209, 5401, 8295, 14027, 20480, 24433, 25806, 26182, 26278, 26302, 26308, 26310, 26315, 26342, 26488, 27267, 31237] (by decide)
  have h := p.raise h 15 74015 [67785, 107907] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop67_HighBlock25 {t : ℕ} (h : 4735 ≤ t) (p : barrier 25 67 (min 67 (2*27-3)) t) : False := by
  have h := p.raise h 13 27350 [3674, 3917, 4494, 6047, 9513, 15402, 21455, 24712, 25792, 26089, 26166, 26186, 26191, 26193, 26198, 26225, 26372, 27161, 31202] (by decide)
  have h := p.raise h 16 151519 [50242, 128877, 209372] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop68_HighBlock25 {t : ℕ} (h : 4843 ≤ t) (p : barrier 25 68 (min 68 (2*27-3)) t) : False := by
  have h := p.raise h 13 27246 [3788, 4074, 4758, 6562, 10588, 16411, 22026, 24819, 25730, 25983, 26050, 26068, 26073, 26074, 26079, 26107, 26259, 27080, 31299] (by decide)
  have h := p.raise h 16 154975 [48397, 124705, 206879] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop69_HighBlock25 {t : ℕ} (h : 4951 ≤ t) (p : barrier 25 69 (min 69 (2*27-3)) t) : False := by
  have h := p.raise h 13 27141 [3899, 4214, 4961, 6897, 11135, 16819, 22154, 24762, 25620, 25864, 25930, 25947, 25952, 25953, 25954, 25959, 25987, 26140, 26971, 31264] (by decide)
  have h := p.raise h 16 158431 [46532, 120350, 204122] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop70_HighBlock25 {t : ℕ} (h : 5060 ≤ t) (p : barrier 25 71 (min 71 (2*27-3)) t) : False := by
  have h := p.raise h 13 26925 [3858, 3895, 3982, 4177, 4626, 5775, 8322, 13297, 18887, 23096, 24894, 25473, 25642, 25690, 25703, 25707, 25708, 25713, 25741, 25897, 26754, 31227] (by decide)
  have h := p.raise h 16 161919 [42668, 110598, 197332] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop72_HighBlock25 {t : ℕ} (h : 5276 ≤ t) (p : barrier 25 73 (min 73 (2*27-3)) t) : False := by
  have h := p.raise h 13 26702 [4061, 4133, 4285, 4634, 5488, 7469, 11557, 16670, 21491, 24077, 25028, 25328, 25418, 25444, 25452, 25454, 25455, 25460, 25489, 25652, 26559, 31335] (by decide)
  have h := p.raise h 16 168831 [38766, 98931, 187760] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop74_HighBlock25 {t : ℕ} (h : 5493 ≤ t) (p : barrier 25 75 (min 75 (2*27-3)) t) : False := by
  have h := p.raise h 13 26471 [4247, 4312, 4453, 4777, 5567, 7361, 11003, 15880, 20616, 23473, 24627, 25016, 25139, 25177, 25189, 25193, 25194, 25200, 25234, 25428, 26519] (by decide)
  have h := p.raise h 16 175775 [35668, 87268, 175567, 259468] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop76_HighBlock25 {t : ℕ} (h : 5710 ≤ t) (p : barrier 25 77 (min 77 (2*27-3)) t) : False := by
  have h := p.raise h 13 26232 [4424, 4475, 4591, 4845, 5449, 6852, 9535, 14055, 18643, 22212, 23946, 24598, 24819, 24891, 24914, 24921, 24924, 24925, 24930, 24959, 25127, 26087, 31258] (by decide)
  have h := p.raise h 16 234424 [32775, 74071, 157318, 213474, 226393, 228450, 228756, 228801, 228808, 228809, 228815, 228851, 229066, 230348, 237925] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop78_HighBlock25 {t : ℕ} (h : 5926 ≤ t) (p : barrier 25 78 (min 78 (2*27-3)) t) : False := by
  have h := p.raise h 13 26109 [4757, 5076, 5884, 7582, 10922, 15433, 19791, 22721, 24045, 24535, 24703, 24759, 24778, 24784, 24786, 24787, 24792, 24822, 24996, 25998, 31416] (by decide)
  have h := p.raise h 16 234042 [31373, 68572, 147353, 209545, 225302, 227901, 228295, 228354, 228363, 228364, 228370, 228406, 228621, 229907, 237526] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
lemma block25 {k c t : ℕ} (h : barrier k c (min c (2*k-3)) t)
    (cut : c ≤ 3*k-3) (lo : 25 ≤ k) (hi : k ≤ 27)
    (vol : 1359+325*max (c-27) ((c-2)/2) ≤ 3*t+156) : False := by
  by_cases e0 : c ≤ 28
  · exact stop0_HighBlock25 (by omega) (h.mono lo e0 (by omega))
  by_cases e29 : c ≤ 49
  · exact stop29_HighBlock25 (by omega) (h.mono lo e29 (by omega))
  by_cases e50 : c ≤ 62
  · exact stop50_HighBlock25 (by omega) (h.mono lo e50 (by omega))
  by_cases e63 : c ≤ 63
  · exact stop63_HighBlock25 (by omega) (h.mono lo e63 (by omega))
  by_cases e64 : c ≤ 64
  · exact stop64_HighBlock25 (by omega) (h.mono lo e64 (by omega))
  by_cases e65 : c ≤ 65
  · exact stop65_HighBlock25 (by omega) (h.mono lo e65 (by omega))
  by_cases e66 : c ≤ 66
  · exact stop66_HighBlock25 (by omega) (h.mono lo e66 (by omega))
  by_cases e67 : c ≤ 67
  · exact stop67_HighBlock25 (by omega) (h.mono lo e67 (by omega))
  by_cases e68 : c ≤ 68
  · exact stop68_HighBlock25 (by omega) (h.mono lo e68 (by omega))
  by_cases e69 : c ≤ 69
  · exact stop69_HighBlock25 (by omega) (h.mono lo e69 (by omega))
  by_cases e70 : c ≤ 71
  · exact stop70_HighBlock25 (by omega) (h.mono lo e70 (by omega))
  by_cases e72 : c ≤ 73
  · exact stop72_HighBlock25 (by omega) (h.mono lo e72 (by omega))
  by_cases e74 : c ≤ 75
  · exact stop74_HighBlock25 (by omega) (h.mono lo e74 (by omega))
  by_cases e76 : c ≤ 77
  · exact stop76_HighBlock25 (by omega) (h.mono lo e76 (by omega))
  by_cases e78 : c ≤ 78
  · exact stop78_HighBlock25 (by omega) (h.mono lo e78 (by omega))
  omega
end Alpine.High

-- HighNine
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
private def vector_HighNine (l : List ℕ) (j : ℕ) := (l[j]?).getD 0
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} [Nonempty (Fin n)]
    (b : Branch16 G col D S T i k d f)
include b
set_option maxHeartbeats 1600000 in
theorem Branch16.small25 (e : k = 25) :
    453 * cross G (roots G col i S) T ≤
      6 * ((middle G col i D S T).filter (fun x => col x ≠ i)).card + 128 * farLinks G col i S T := by
  subst k
  rw [mul_comm 453]
  exact b.economyOdd (H:=9) (C:=vector_HighNine [24, 23, 21, 20, 18, 17, 16, 15, 15, 13])
    (W:=vector_HighNine [0, 5, 0, 4, 0, 3, 0, 2, 0, 1]) (P:=vector_HighNine [453, 224, 112, 54, 27, 12, 6, 2, 1, 0])
    (R:=vector_HighNine [0, 20, 18, 16, 14, 12, 10, 8, 6, 4]) (E:=vector_HighNine [0, 1, 23, 1, 6, 1, 2, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1600000 in
theorem Branch16.small26 (e : k = 26) :
    453 * cross G (roots G col i S) T ≤
      6 * ((middle G col i D S T).filter (fun x => col x ≠ i)).card + 128 * farLinks G col i S T := by
  subst k
  rw [mul_comm 453]
  exact b.economyOdd (H:=9) (C:=vector_HighNine [25, 24, 23, 21, 20, 18, 17, 16, 15, 15])
    (W:=vector_HighNine [0, 5, 0, 4, 0, 3, 0, 2, 0, 1]) (P:=vector_HighNine [453, 224, 112, 54, 27, 12, 6, 2, 1, 0])
    (R:=vector_HighNine [0, 20, 18, 16, 14, 12, 10, 8, 6, 4]) (E:=vector_HighNine [0, 1, 23, 1, 6, 1, 2, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide)
set_option maxHeartbeats 1600000 in
theorem Branch16.small27 (e : k = 27) :
    453 * cross G (roots G col i S) T ≤
      6 * ((middle G col i D S T).filter (fun x => col x ≠ i)).card + 128 * farLinks G col i S T := by
  subst k
  rw [mul_comm 453]
  exact b.economyOdd (H:=9) (C:=vector_HighNine [26, 25, 24, 23, 21, 20, 18, 17, 16, 15])
    (W:=vector_HighNine [0, 5, 0, 4, 0, 3, 0, 2, 0, 1]) (P:=vector_HighNine [453, 224, 112, 54, 27, 12, 6, 2, 1, 0])
    (R:=vector_HighNine [0, 20, 18, 16, 14, 12, 10, 8, 6, 4]) (E:=vector_HighNine [0, 1, 24, 1, 6, 1, 2, 1, 1, 1])
    (by decide) (by decide) (by decide) (by decide) (by decide)
end Alpine.High
end

-- HighBlock28
namespace Alpine.High
open Grove
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop0_HighBlock28 {t : ℕ} (h : 614 ≤ t) (p : barrier 28 35 (min 35 (2*31-3)) t) : False := by
  have h := p.raise h 9 1335 [524, 545, 577, 621, 691, 787, 891, 981, 1047, 1095, 1128, 1153, 1173, 1189, 1201, 1210, 1216, 1221, 1224, 1226, 1228, 1229, 1230, 1231, 1236, 1264, 1414] (by decide)
  have h := p.raise h 11 7028 [1588, 2908, 4766, 6135, 6602, 6717, 6742, 6748, 6749, 6754, 6776, 6872, 7282] (by decide)
  have h := p.raise h 13 9823 [17885] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop36_HighBlock28 {t : ℕ} (h : 3225 ≤ t) (p : barrier 28 62 (min 62 (2*31-3)) t) : False := by
  have h := p.raise h 11 4457 [2820, 2934, 3070, 3219, 3370, 3508, 3624, 3718, 3790, 3842, 3879, 3904, 3921, 3933, 3942, 3949, 3954, 3957, 3960, 3962, 3963, 3964, 3965, 3970, 3996, 4133, 5119] (by decide)
  have h := p.raise h 13 27713 [3529, 3990, 5169, 8197, 14294, 21145, 24985, 26201, 26510, 26584, 26602, 26606, 26607, 26612, 26639, 26782, 27535, 31324] (by decide)
  have h := p.raise h 15 51599 [69848] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop63_HighBlock28 {t : ℕ} (h : 5529 ≤ t) (p : barrier 28 74 (min 74 (2*31-3)) t) : False := by
  have h := p.raise h 13 26425 [4260, 4296, 4368, 4535, 4907, 5840, 7842, 11831, 16613, 21109, 23649, 24649, 24985, 25091, 25124, 25135, 25138, 25139, 25145, 25179, 25373, 26468] (by decide)
  have h := p.raise h 16 176927 [34505, 82190, 169174, 217518] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop75_HighBlock28 {t : ℕ} (h : 7373 ≤ t) (p : barrier 28 90 (min 90 (2*31-3)) t) : False := by
  have h := p.raise h 13 24145 [5858, 5883, 5935, 6042, 6254, 6651, 7355, 8481, 10453, 13306, 16009, 18275, 20130, 21328, 21988, 22321, 22480, 22555, 22590, 22606, 22613, 22617, 22619, 22626, 22671, 22965, 24848] (by decide)
  have h := p.raise h 15 115691 [46140, 85099, 106428, 111419, 112309, 112459, 112484, 112488, 112489, 112494, 112523, 112689, 113635, 118955] (by decide)
  have h := p.raise h 17 450764 [201579, 333630, 410119, 431647, 436316, 437267, 437458, 437497, 437504, 437506, 437513, 437560, 437876, 439998, 454143] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
lemma block28 {k c t : ℕ} (h : Cell16 k c t) (lo : 28 ≤ k) (hi : k ≤ 31) : False := by
  have := h.cut
  by_cases e0 : c ≤ 35
  · obtain ⟨l,p⟩ := h.get 28 31 0 35 614 lo hi (by omega) e0 (by decide)
    exact stop0_HighBlock28 l p
  by_cases e36 : c ≤ 62
  · obtain ⟨l,p⟩ := h.get 28 31 36 62 3225 lo hi (by omega) e36 (by decide)
    exact stop36_HighBlock28 l p
  by_cases e63 : c ≤ 74
  · obtain ⟨l,p⟩ := h.get 28 31 63 74 5529 lo hi (by omega) e63 (by decide)
    exact stop63_HighBlock28 l p
  by_cases e75 : c ≤ 90
  · obtain ⟨l,p⟩ := h.get 28 31 75 90 7373 lo hi (by omega) e75 (by decide)
    exact stop75_HighBlock28 l p
  omega
end Alpine.High

-- HighBlock32
namespace Alpine.High
open Grove
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop0_HighBlock32 {t : ℕ} (h : 1117 ≤ t) (p : barrier 32 37 (min 37 (2*35-3)) t) : False := by
  have h := p.raise h 9 1179 [1027, 1041, 1050, 1055, 1059, 1062, 1064, 1066, 1067, 1068, 1069, 1073, 1093, 1206] (by decide)
  have h := p.raise h 11 6935 [964, 1168, 1725, 3003, 4682, 5974, 6464, 6597, 6630, 6638, 6640, 6644, 6662, 6743, 7099] (by decide)
  have h := p.raise h 13 8935 [16929] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop38_HighBlock32 {t : ℕ} (h : 6144 ≤ t) (p : barrier 32 78 (min 78 (2*35-3)) t) : False := by
  have h := p.raise h 13 25753 [4800, 4855, 4966, 5212, 5817, 7103, 9427, 13404, 17353, 20884, 22943, 23845, 24190, 24315, 24359, 24375, 24380, 24382, 24383, 24389, 24424, 24632, 25852] (by decide)
  have h := p.raise h 16 232620 [26645, 50616, 115012, 191669, 220155, 225638, 226534, 226676, 226698, 226702, 226708, 226744, 226962, 228277, 236139] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop79_HighBlock32 {t : ℕ} (h : 13964 ≤ t) (p : barrier 32 102 (min 102 (2*35-3)) t) : False := by
  have h := p.raise h 13 20513 [13687, 14963, 15920, 16591, 17073, 17413, 17641, 17844, 18020, 18169, 18293, 18395, 18478, 18544, 18597, 18638, 18671, 18696, 18716, 18731, 18743, 18752, 18759, 18765, 18769, 18773, 18776, 18778, 18779, 18780, 18781, 18782, 18783, 18791, 18857, 19398, 23647] (by decide)
  have h := p.raise h 15 112999 [28370, 55164, 87538, 103876, 108207, 109133, 109321, 109359, 109367, 109368, 109369, 109374, 109404, 109582, 110634, 116756] (by decide)
  have h := p.raise h 17 437174 [163976, 262610, 358869, 403876, 417465, 420985, 421859, 422074, 422127, 422140, 422143, 422144, 422151, 422200, 422544, 424959, 441766] (by decide)
  have h := p.raise h 20 893695 [974909] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
lemma block32 {k c t : ℕ} (h : Cell16 k c t) (lo : 32 ≤ k) (hi : k ≤ 35) : False := by
  have := h.cut
  by_cases e0 : c ≤ 37
  · obtain ⟨l,p⟩ := h.get 32 35 0 37 1117 lo hi (by omega) e0 (by decide)
    exact stop0_HighBlock32 l p
  by_cases e38 : c ≤ 78
  · obtain ⟨l,p⟩ := h.get 32 35 38 78 6144 lo hi (by omega) e38 (by decide)
    exact stop38_HighBlock32 l p
  by_cases e79 : c ≤ 102
  · obtain ⟨l,p⟩ := h.get 32 35 79 102 13964 lo hi (by omega) e79 (by decide)
    exact stop79_HighBlock32 l p
  omega
end Alpine.High

-- HighBlock36
namespace Alpine.High
open Grove
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop0_HighBlock36 {t : ℕ} (h : 1755 ≤ t) (p : barrier 36 48 (min 48 (2*41-3)) t) : False := by
  have h := p.raise h 11 6294 [1418, 1523, 1740, 2124, 2817, 3716, 4504, 5173, 5576, 5770, 5854, 5888, 5902, 5908, 5910, 5911, 5916, 5942, 6079, 6769] (by decide)
  have h := p.raise h 13 14039 [12296, 22260] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop49_HighBlock36 {t : ℕ} (h : 11849 ≤ t) (p : barrier 36 107 (min 107 (2*41-3)) t) : False := by
  have h := p.raise h 13 17811 [10136, 10334, 10628, 11044, 11593, 12253, 12970, 13662, 14270, 14754, 15123, 15391, 15577, 15702, 15784, 15839, 15878, 15906, 15925, 15939, 15949, 15956, 15960, 15963, 15965, 15967, 15968, 15969, 15970, 15976, 16012, 16231, 17725, 30535] (by decide)
  have h := p.raise h 15 111413 [17037, 25974, 47614, 77061, 98071, 105240, 107023, 107428, 107519, 107539, 107543, 107544, 107550, 107587, 107811, 109162, 117154] (by decide)
  have h := p.raise h 17 428748 [142228, 227659, 319807, 379740, 402883, 409952, 411950, 412502, 412654, 412696, 412707, 412710, 412711, 412718, 412769, 413137, 415794, 434787] (by decide)
  have h := p.raise h 20 1516671 [841719, 2121157] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop108_HighBlock36 {t : ℕ} (h : 32914 ≤ t) (p : barrier 36 120 (min 120 (2*41-3)) t) : False := by
  have h := p.raise h 15 108459 [47498, 71052, 91379, 100356, 103145, 103911, 104115, 104168, 104182, 104186, 104187, 104193, 104231, 104470, 105971, 115188] (by decide)
  have h := p.raise h 17 413311 [115727, 164885, 236270, 306594, 357519, 381678, 390848, 394027, 395094, 395449, 395566, 395605, 395617, 395621, 395623, 395631, 395692, 396156, 399683, 426130] (by decide)
  have h := p.raise h 20 2106495 [603429, 1505405, 2910645] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
lemma block36 {k c t : ℕ} (h : Cell16 k c t) (lo : 36 ≤ k) (hi : k ≤ 41) : False := by
  have := h.cut
  by_cases e0 : c ≤ 48
  · obtain ⟨l,p⟩ := h.get 36 41 0 48 1755 lo hi (by omega) e0 (by decide)
    exact stop0_HighBlock36 l p
  by_cases e49 : c ≤ 107
  · obtain ⟨l,p⟩ := h.get 36 41 49 107 11849 lo hi (by omega) e49 (by decide)
    exact stop49_HighBlock36 l p
  by_cases e108 : c ≤ 120
  · obtain ⟨l,p⟩ := h.get 36 41 108 120 32914 lo hi (by omega) e108 (by decide)
    exact stop108_HighBlock36 l p
  omega
end Alpine.High

-- HighBlock42
namespace Alpine.High
open Grove
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop0_HighBlock42 {t : ℕ} (h : 3072 ≤ t) (p : barrier 42 62 (min 62 (2*48-3)) t) : False := by
  have h := p.raise h 11 4411 [2579, 2584, 2591, 2602, 2618, 2642, 2676, 2725, 2792, 2881, 2991, 3118, 3254, 3388, 3510, 3612, 3695, 3759, 3807, 3841, 3865, 3882, 3894, 3902, 3907, 3910, 3912, 3914, 3915, 3916, 3921, 3947, 4086, 5076] (by decide)
  have h := p.raise h 13 27662 [3319, 3381, 3543, 3960, 5008, 7753, 13556, 20400, 24635, 26056, 26428, 26519, 26541, 26546, 26547, 26552, 26579, 26723, 27483, 31316] (by decide)
  have h := p.raise h 15 98303 [69319, 108923] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop63_HighBlock42 {t : ℕ} (h : 26112 ≤ t) (p : barrier 42 141 (min 141 (2*48-3)) t) : False := by
  have h := p.raise h 15 102026 [23747, 29116, 39016, 54902, 70012, 83531, 91391, 94871, 96224, 96723, 96904, 96969, 96992, 97000, 97003, 97004, 97005, 97011, 97053, 97342, 99326, 112521] (by decide)
  have h := p.raise h 16 196775 [118668, 141939, 162147, 174886, 181373, 184319, 185587, 186120, 186342, 186434, 186472, 186488, 186494, 186497, 186498, 186506, 186567, 187038, 190655, 217632] (by decide)
  have h := p.raise h 17 375710 [219201, 256759, 288350, 314844, 332871, 343460, 349152, 352066, 353520, 354237, 354588, 354759, 354842, 354883, 354903, 354913, 354918, 354920, 354921, 354930, 355008, 355685, 361547, 411061] (by decide)
  have h := p.raise h 18 705168 [395686, 459700, 509685, 546436, 578759, 605650, 625782, 639696, 648789, 654516, 658039, 660176, 661460, 662228, 662686, 662958, 663120, 663216, 663273, 663307, 663327, 663339, 663346, 663350, 663353, 663354, 663355, 663365, 663464, 664448, 674207, 768903] (by decide)
  have h := p.raise h 20 3645631 [1262052, 2382967, 3245142, 3499516, 3550426, 3559733, 3561405, 3561704, 3561758, 3561768, 3561769, 3561770, 3561777, 3561832, 3562258, 3565561, 3591138, 3787057] (by decide)
  have h := p.raise h 21 6684671 [5638817, 6703293] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
lemma block42 {k c t : ℕ} (h : Cell16 k c t) (lo : 42 ≤ k) (hi : k ≤ 48) : False := by
  have := h.cut
  by_cases e0 : c ≤ 62
  · obtain ⟨l,p⟩ := h.get 42 48 0 62 3072 lo hi (by omega) e0 (by decide)
    exact stop0_HighBlock42 l p
  by_cases e63 : c ≤ 141
  · obtain ⟨l,p⟩ := h.get 42 48 63 141 26112 lo hi (by omega) e63 (by decide)
    exact stop63_HighBlock42 l p
  omega
end Alpine.High

-- HighBlock49
namespace Alpine.High
open Grove
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop0_HighBlock49 {t : ℕ} (h : 9830 ≤ t) (p : barrier 49 97 (min 97 (2*51-3)) t) : False := by
  have h := p.raise h 13 20357 [8112, 8151, 8204, 8276, 8372, 8498, 8682, 8953, 9331, 9950, 10929, 12241, 13665, 14917, 15857, 16522, 16991, 17326, 17554, 17727, 17879, 18010, 18122, 18216, 18293, 18357, 18409, 18451, 18484, 18511, 18532, 18549, 18563, 18574, 18582, 18589, 18594, 18598, 18601, 18604, 18606, 18608, 18609, 18610, 18611, 18612, 18620, 18687, 19242, 23643] (by decide)
  have h := p.raise h 15 112730 [27290, 52764, 84961, 102705, 107668, 108760, 108987, 109033, 109043, 109045, 109051, 109086, 109295, 110533, 117743] (by decide)
  have h := p.raise h 17 434885 [158008, 253205, 349321, 398186, 413865, 418101, 419190, 419467, 419537, 419555, 419559, 419560, 419567, 419617, 419971, 422475, 440027] (by decide)
  have h := p.raise h 18 629119 [580094, 724856] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop98_HighBlock49 {t : ℕ} (h : 127795 ≤ t) (p : barrier 49 148 (min 148 (2*51-3)) t) : False := by
  have h := p.raise h 16 190015 [135151, 151411, 163601, 171113, 175198, 177269, 178281, 178767, 178999, 179109, 179161, 179186, 179197, 179203, 179205, 179206, 179207, 179215, 179280, 179806, 184044, 216998] (by decide)
  have h := p.raise h 17 357195 [200666, 233588, 259047, 278055, 295347, 309095, 318900, 325365, 329409, 331857, 333308, 334159, 334654, 334941, 335106, 335202, 335257, 335289, 335307, 335318, 335324, 335327, 335329, 335330, 335331, 335340, 335424, 336204, 343426, 408183] (by decide)
  have h := p.raise h 18 639883 [345837, 389365, 435853, 475525, 504346, 524041, 537691, 547605, 554874, 561518, 567437, 572589, 576985, 580673, 583722, 586213, 588229, 589847, 591137, 592161, 592971, 593609, 594110, 594503, 594811, 595052, 595240, 595387, 595502, 595592, 595662, 595717, 595759, 595792, 595818, 595838, 595854, 595866, 595876, 595883, 595889, 595893, 595897, 595900, 595902, 595904, 595905, 595906, 595907, 595918, 596042, 597438, 613101, 782224] (by decide)
  have h := p.raise h 20 3609203 [984326, 1919498, 2950478, 3389494, 3494650, 3515882, 3520014, 3520812, 3520966, 3520996, 3521002, 3521003, 3521011, 3521074, 3521569, 3525461, 3556015, 3792756] (by decide)
  have h := p.raise h 21 7129944 [5455372, 6554884, 6865264, 6934732, 6949421, 6952489, 6953128, 6953261, 6953289, 6953295, 6953296, 6953304, 6953371, 6953933, 6958647, 6998148, 7326341] (by decide)
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
private lemma stop149_HighBlock49 {t : ℕ} (h : 13369344 ≤ t) (p : barrier 49 150 (min 150 (2*51-3)) t) : False := by
  exact p.close h (by decide)
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
lemma block49 {k c t : ℕ} (h : Cell16 k c t) (lo : 49 ≤ k) (hi : k ≤ 51) : False := by
  have := h.cut
  by_cases e0 : c ≤ 97
  · obtain ⟨l,p⟩ := h.get 49 51 0 97 9830 lo hi (by omega) e0 (by decide)
    exact stop0_HighBlock49 l p
  by_cases e98 : c ≤ 148
  · obtain ⟨l,p⟩ := h.get 49 51 98 148 127795 lo hi (by omega) e98 (by decide)
    exact stop98_HighBlock49 l p
  by_cases e149 : c ≤ 150
  · obtain ⟨l,p⟩ := h.get 49 51 149 150 13369344 lo hi (by omega) e149 (by decide)
    exact stop149_HighBlock49 l p
  omega
end Alpine.High

-- HighBand
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r t : ℕ} {G : SimpleGraph (Fin n)} {D U S T A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma Upper.cell [Nonempty (Fin n)] (b : Upper G col D S T i k d p r c)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 25 ≤ k) (hi : k ≤ 51) :
    Cell16 k c (core18 G col i D S T).card := by
  have cap := b.data.small
  refine ⟨cap,b.volume reg lo,b.barrierOf reg (by omega) ?_ ?_⟩
  · have := b.change lo hi
    omega
  have := b.data.far
  have := b.shore.surplus
  have := b.data.eq
  have := b.data.roots
  omega
theorem below28 [Nonempty (Fin n)] (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (h : remaining16 col U S T i k d) : k ≤ 27 := by
  by_contra! lo
  have hi := below52 reg no h
  obtain ⟨p,r,c,b⟩ := upperWitness reg no h (by omega)
  have w := b.cell reg (by omega) hi
  by_cases a : k ≤ 31
  · exact block28 w lo a
  by_cases z : k ≤ 35
  · exact block32 w (by omega) z
  by_cases y : k ≤ 41
  · exact block36 w (by omega) y
  by_cases v : k ≤ 48
  · exact block42 w (by omega) v
  exact block49 w (by omega) hi
end Alpine.High
end

-- HighSide
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r t : ℕ} {G : SimpleGraph (Fin n)} {D U S T A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
lemma sideSize (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (col : G.Coloring (Fin 2)) (i : Fin 2) (D S T : Finset (Fin n)) :
    6*((middle G col i D S T).filter (fun x => col x ≠ i)).card ≤
      3*(core18 G col i D S T).card + boundary G (core18 G col i D S T) := by
  let A := core18 G col i D S T
  have cmp : ((middle G col i D S T).filter (fun x => col x ≠ i)).card ≤
      (A.filter (fun x => col x ≠ i)).card :=
    card_le_card (filter_subset_filter _ subset_union_left)
  obtain ⟨x,y,z⟩ := colorSides (B:=A) col i reg rfl rfl
  change _ ≤ 3*A.card + boundary G A
  omega
lemma Upper.nine [Nonempty (Fin n)] (b : Upper G col D S T i k d p r c)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 25 ≤ k) (hi : k ≤ 27) :
    1359+325*max (c-27) ((c-2)/2) ≤ 3*(core18 G col i D S T).card+156 := by
  obtain ⟨inst,f,eq,cyc⟩ := b.anchor.ring
  let a : Branch16 G col D S T i k d f := ⟨reg,b.choice,b.anchor,b.shore,eq,cyc⟩
  have size := b.change lo (by omega)
  have cut := (b.cost.near (by omega)).1
  have cp := b.data.small
  have pos := b.shore.surplus
  have := b.data.one
  have := b.data.two
  have side := sideSize reg col i D S T
  have h : 453 * cross G (roots G col i S) T ≤
      6 * ((middle G col i D S T).filter (fun x => col x ≠ i)).card +
      128 * farLinks G col i S T := by
    rcases (by omega : k=25 ∨ k=26 ∨ k=27) with e|e|e
    · exact a.small25 e
    · exact a.small26 e
    exact a.small27 e
  rw [b.shore.firstSteps reg rfl] at h
  have below : max (c-27) ((c-2)/2) ≤ 2*((k-d)-1)+farLinks G col i S T := by omega
  unfold farLinks at *
  omega
end Alpine.High
end

-- HighShorter
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k d : ℕ} {G : SimpleGraph (Fin n)} {U S T : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
theorem below25 [Nonempty (Fin n)] (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (h : remaining16 col U S T i k d) : k ≤ 24 := by
  by_contra! lo
  have hi := below28 reg no h
  obtain ⟨p,r,c,b⟩ := upperWitness reg no h (by omega)
  have w := b.cell reg lo (by omega)
  exact block25 w.ok w.cut lo hi (b.nine reg lo hi)
end Alpine.High
end

-- HighResult
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k c d F p r t : ℕ} {G : SimpleGraph (Fin n)} {D U S T A : Finset (Fin n)}
    {col : G.Coloring (Fin 2)} {i : Fin 2}
theorem Upper.reject [Nonempty (Fin n)] (b : Upper G col D S T i k d p r c)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) (lo : 19 ≤ k) (hi : k ≤ 24)
    (short : k ≤ 20 → 60 * cross G (roots G col i S) T ≤
      (middle G col i D S T).card + 15 * farLinks G col i S T) : False := by
  let f := farLinks G col i S T
  let t := (core18 G col i D S T).card
  have cmp : weightLower k p f t c := by
    unfold weightLower
    split
    · rename_i h
      have count : cross G (roots G col i S) T = p := (b.shore.firstSteps reg rfl).trans b.step.symm
      have ext : (middle G col i D S T).card ≤ t := card_le_card subset_union_left
      rw [← count]
      exact (short h).trans (Nat.add_le_add_right ext _)
    exact b.evenVolume reg (by omega) hi
  have room := b.room reg lo hi
  have q := b.shore.surplus
  have s := b.data.far
  have model : Frame k c f t :=
    ⟨⟨lo,hi⟩,b.data.small,by unfold f;omega,derived b.data.one b.data.two (by omega) b.step cmp,
      b.barrierOf reg lo room le_rfl,b.marked reg lo room le_rfl⟩
  exact model.impossible
theorem below19_of_short [Nonempty (Fin n)] (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (h : remaining16 col U S T i k d)
    (short : ∀ [NeZero (2*k)] {f : Fin (2*k) ↪ Fin n},
      Branch16 G col (sat G U) S T i k d f → 19 ≤ k → k ≤ 20 →
      60 * cross G (roots G col i S) T ≤
      (middle G col i (sat G U) S T).card + 15 * farLinks G col i S T) : k ≤ 18 := by
  by_contra! lo
  have hi := below25 reg no h
  obtain ⟨p,r,c,b⟩ := upperWitness reg no h lo
  obtain ⟨inst,f,eq,cyc⟩ := b.anchor.ring
  let a : Branch16 G col (sat G U) S T i k d f := ⟨reg,b.choice,b.anchor,b.shore,eq,cyc⟩
  exact b.reject reg lo hi (short a lo)
end Alpine.High
end

-- MidPrice
noncomputable section
namespace Alpine.High.Mid
open SimpleGraph Finset Classical Grove Canopy
structure Four where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq
def zero : Four := ⟨0,0,0,0⟩
def within (u x : Four) := u.a ≤ x.a ∧ u.b ≤ x.b ∧ u.c ≤ x.c ∧ u.d ≤ x.d
def leave (x u : Four) : Four := ⟨x.a-u.a,x.b-u.b,x.c-u.c,x.d-u.d⟩
def lift (x u : Four) : Four := ⟨0,x.a-u.a,x.b-u.b,x.c-u.c⟩
def key (e o : Four) : ℕ :=
  e.a*1000000+e.b*100000+e.c*10000+e.d*1000+o.b*100+o.c*10+o.d
structure Plane where
  z : ℤ
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
def Plane.eval (p : Plane) (u : Four) : ℤ :=
  p.z + p.a*u.a + p.b*u.b + p.c*u.c + p.d*u.d
def charge (φ : Four → Four → ℤ) (odd : Bool) (x u : Four) : ℤ :=
  if odd then 1080*u.a - φ (leave x u) u else φ u (lift x u)
def Cert (φ : Four → Four → ℤ) (odd : Bool) (x : Four) :=
  ∃ p : Plane, p.eval x + 2*p.z ≤ 18 ∧ (odd = false → -270 ≤ p.z) ∧
    ∀ u, within u x → charge φ odd x u ≤ p.eval u
def test (φ : Four → Four → ℤ) (odd : Bool) (x : Four) (p : Plane) :=
  p.eval x + 2*p.z ≤ 18 ∧ (odd = false → -270 ≤ p.z) ∧
    ∀ a : Fin (x.a+1), ∀ b : Fin (x.b+1), ∀ c : Fin (x.c+1), ∀ d : Fin (x.d+1),
      let u : Four := ⟨a.val,b.val,c.val,d.val⟩
      charge φ odd x u ≤ p.eval u
instance (φ : Four → Four → ℤ) (odd : Bool) (x : Four) (p : Plane) :
    Decidable (test φ odd x p) := by unfold test;infer_instance
lemma checked {φ : Four → Four → ℤ} {odd : Bool} (x : Four) (p : Plane)
    (t : test φ odd x p) : Cert φ odd x := by
  refine ⟨p,t.1,t.2.1,?_⟩
  rintro ⟨a,b,c,d⟩ ⟨ha,hb,hc,hd⟩
  exact t.2.2 ⟨a,Nat.lt_succ_of_le ha⟩ ⟨b,Nat.lt_succ_of_le hb⟩
    ⟨c,Nat.lt_succ_of_le hc⟩ ⟨d,Nat.lt_succ_of_le hd⟩
end Alpine.High.Mid
end

-- MidTable
namespace Alpine.High.Mid
private def table_MidTable (t : ℕ) : ℤ :=
  if t < 12000 then
    if t < 1101 then
      if t < 100 then
        if t < 11 then
          if t < 4 then
            if t < 2 then
              if t = 1 then -30 else 0
            else
              if t < 3 then
                if t = 2 then -30 else 0
              else
                if t = 3 then -30 else 0
          else
            if t < 5 then
              if t = 4 then -22 else 0
            else
              if t < 10 then
                if t = 5 then -6 else 0
              else
                if t = 10 then -66 else 0
        else
          if t < 20 then
            if t < 12 then
              if t = 11 then -78 else 0
            else
              if t < 13 then
                if t = 12 then -90 else 0
              else
                if t = 13 then -94 else 0
          else
            if t < 22 then
              if t < 21 then
                if t = 20 then -114 else 0
              else
                if t = 21 then -126 else 0
            else
              if t < 30 then
                if t = 22 then -138 else 0
              else
                if t = 30 then -134 else 0
      else
        if t < 1004 then
          if t < 110 then
            if t < 101 then
              if t = 100 then -270 else 0
            else
              if t < 102 then
                if t = 101 then -282 else 0
              else
                if t = 102 then -294 else 0
          else
            if t < 1002 then
              if t < 1001 then
                if t = 110 then -310 else 0
              else
                if t = 1001 then -12 else 0
            else
              if t < 1003 then
                if t = 1002 then -18 else 0
              else
                if t = 1003 then -15 else 0
        else
          if t < 1012 then
            if t < 1010 then
              if t = 1004 then -6 else 0
            else
              if t < 1011 then
                if t = 1010 then -60 else 0
              else
                if t = 1011 then -72 else 0
          else
            if t < 1021 then
              if t < 1020 then
                if t = 1012 then -80 else 0
              else
                if t = 1020 then -104 else 0
            else
              if t < 1100 then
                if t = 1021 then -118 else 0
              else
                if t = 1100 then -265 else 0
    else
      if t < 5001 then
        if t < 2020 then
          if t < 2003 then
            if t < 2001 then
              if t = 1101 then -277 else 0
            else
              if t < 2002 then
                if t = 2001 then -6 else 0
              else
                if t = 2002 then -12 else 0
          else
            if t < 2010 then
              if t = 2003 then -6 else 0
            else
              if t < 2011 then
                if t = 2010 then -54 else 0
              else
                if t = 2011 then -66 else 0
        else
          if t < 3002 then
            if t < 2100 then
              if t = 2020 then -98 else 0
            else
              if t < 3001 then
                if t = 2100 then -260 else 0
              else
                if t = 3001 then -3 else 0
          else
            if t < 4001 then
              if t < 3010 then
                if t = 3002 then -6 else 0
              else
                if t = 3010 then -52 else 0
            else
              if t < 4010 then
                if t = 4001 then -6 else 0
              else
                if t = 4010 then -42 else 0
      else
        if t < 10020 then
          if t < 10003 then
            if t < 10000 then
              if t = 5001 then 12 else 0
            else
              if t < 10001 then
                if t = 10000 then 24 else 0
              else
                if t = 10001 then 12 else 0
          else
            if t < 10011 then
              if t < 10010 then
                if t = 10003 then -4 else 0
              else
                if t = 10010 then -33 else 0
            else
              if t < 10012 then
                if t = 10011 then -47 else 0
              else
                if t = 10012 then -59 else 0
        else
          if t < 11001 then
            if t < 10100 then
              if t = 10020 then -70 else 0
            else
              if t < 11000 then
                if t = 10100 then -222 else 0
              else
                if t = 11000 then 30 else 0
          else
            if t < 11010 then
              if t < 11002 then
                if t = 11001 then 18 else 0
              else
                if t = 11002 then 10 else 0
            else
              if t < 11011 then
                if t = 11010 then -25 else 0
              else
                if t = 11011 then -39 else 0
  else
    if t < 101001 then
      if t < 21010 then
        if t < 15000 then
          if t < 13000 then
            if t < 12001 then
              if t = 12000 then 36 else 0
            else
              if t < 12010 then
                if t = 12001 then 24 else 0
              else
                if t = 12010 then -19 else 0
          else
            if t < 13001 then
              if t = 13000 then 38 else 0
            else
              if t < 14000 then
                if t = 13001 then 30 else 0
              else
                if t = 14000 then 48 else 0
        else
          if t < 20002 then
            if t < 20000 then
              if t = 15000 then 54 else 0
            else
              if t < 20001 then
                if t = 20000 then 48 else 0
              else
                if t = 20001 then 32 else 0
          else
            if t < 21000 then
              if t < 20010 then
                if t = 20002 then 20 else 0
              else
                if t = 20010 then -6 else 0
            else
              if t < 21001 then
                if t = 21000 then 54 else 0
              else
                if t = 21001 then 40 else 0
      else
        if t < 100000 then
          if t < 30000 then
            if t < 22000 then
              if t = 21010 then 2 else 0
            else
              if t < 23000 then
                if t = 22000 then 60 else 0
              else
                if t = 23000 then 66 else 0
          else
            if t < 31000 then
              if t < 30001 then
                if t = 30000 then 58 else 0
              else
                if t = 30001 then 41 else 0
            else
              if t < 40000 then
                if t = 31000 then 78 else 0
              else
                if t = 40000 then 62 else 0
        else
          if t < 100010 then
            if t < 100001 then
              if t = 100000 then 126 else 0
            else
              if t < 100002 then
                if t = 100001 then 115 else 0
              else
                if t = 100002 then 104 else 0
          else
            if t < 100100 then
              if t < 100011 then
                if t = 100010 then 58 else 0
              else
                if t = 100011 then 44 else 0
            else
              if t < 101000 then
                if t = 100100 then -270 else 0
              else
                if t = 101000 then 132 else 0
    else
      if t < 120000 then
        if t < 104000 then
          if t < 102000 then
            if t < 101002 then
              if t = 101001 then 121 else 0
            else
              if t < 101010 then
                if t = 101002 then 112 else 0
              else
                if t = 101010 then 58 else 0
          else
            if t < 102010 then
              if t < 102001 then
                if t = 102000 then 138 else 0
              else
                if t = 102001 then 127 else 0
            else
              if t < 103000 then
                if t = 102010 then 58 else 0
              else
                if t = 103000 then 142 else 0
        else
          if t < 110010 then
            if t < 110000 then
              if t = 104000 then 150 else 0
            else
              if t < 110001 then
                if t = 110000 then 146 else 0
              else
                if t = 110001 then 141 else 0
          else
            if t < 111001 then
              if t < 111000 then
                if t = 110010 then 100 else 0
              else
                if t = 111000 then 168 else 0
            else
              if t < 112000 then
                if t = 111001 then 153 else 0
              else
                if t = 112000 then 174 else 0
      else
        if t < 1000000 then
          if t < 200001 then
            if t < 121000 then
              if t = 120000 then 178 else 0
            else
              if t < 200000 then
                if t = 121000 then 194 else 0
              else
                if t = 200000 then 214 else 0
          else
            if t < 202000 then
              if t < 201000 then
                if t = 200001 then 214 else 0
              else
                if t = 201000 then 214 else 0
            else
              if t < 210000 then
                if t = 202000 then 214 else 0
              else
                if t = 210000 then 270 else 0
        else
          if t < 1001000 then
            if t < 1000001 then
              if t = 1000000 then 548 else 0
            else
              if t < 1000010 then
                if t = 1000001 then 510 else 0
              else
                if t = 1000010 then 558 else 0
          else
            if t < 1010000 then
              if t < 1002000 then
                if t = 1001000 then 548 else 0
              else
                if t = 1002000 then 558 else 0
            else
              if t < 1100000 then
                if t = 1010000 then 558 else 0
              else
                if t = 1100000 then 558 else 0
def tariff (e o : Four) : ℤ :=
  if e.a+e.b+e.c+o.b+o.c+o.d = 0 then (if e.d = 0 then 0 else 6) else table_MidTable (key e o)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_10_MidTable : Cert tariff false ⟨0,0,1,0⟩ :=
  checked _ ⟨-3,0,0,27,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_11_MidTable : Cert tariff false ⟨0,0,1,1⟩ :=
  checked _ ⟨-30,0,0,90,18⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_12_MidTable : Cert tariff false ⟨0,0,1,2⟩ :=
  checked _ ⟨-30,0,0,72,18⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_13_MidTable : Cert tariff false ⟨0,0,1,3⟩ :=
  checked _ ⟨-30,0,0,54,18⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_14_MidTable : Cert tariff false ⟨0,0,1,4⟩ :=
  checked _ ⟨-21,0,0,45,9⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_15_MidTable : Cert tariff false ⟨0,0,1,5⟩ :=
  checked _ ⟨-18,0,0,42,6⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_20_MidTable : Cert tariff false ⟨0,0,2,0⟩ :=
  checked _ ⟨-30,0,0,54,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_21_MidTable : Cert tariff false ⟨0,0,2,1⟩ :=
  checked _ ⟨-30,0,0,42,24⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_22_MidTable : Cert tariff false ⟨0,0,2,2⟩ :=
  checked _ ⟨-30,0,0,42,12⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_23_MidTable : Cert tariff false ⟨0,0,2,3⟩ :=
  checked _ ⟨-24,0,0,36,6⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_30_MidTable : Cert tariff false ⟨0,0,3,0⟩ :=
  checked _ ⟨-20,0,0,26,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_31_MidTable : Cert tariff false ⟨0,0,3,1⟩ :=
  checked _ ⟨-30,0,0,31,15⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_40_MidTable : Cert tariff false ⟨0,0,4,0⟩ :=
  checked _ ⟨-22,0,0,21,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_100_MidTable : Cert tariff false ⟨0,1,0,0⟩ :=
  checked _ ⟨-54,0,180,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_101_MidTable : Cert tariff false ⟨0,1,0,1⟩ :=
  checked _ ⟨-66,0,192,0,24⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_102_MidTable : Cert tariff false ⟨0,1,0,2⟩ :=
  checked _ ⟨-60,0,192,0,3⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_103_MidTable : Cert tariff false ⟨0,1,0,3⟩ :=
  checked _ ⟨-62,0,192,0,4⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_104_MidTable : Cert tariff false ⟨0,1,0,4⟩ :=
  checked _ ⟨-66,0,192,0,6⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_110_MidTable : Cert tariff false ⟨0,1,1,0⟩ :=
  checked _ ⟨-64,0,179,31,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_111_MidTable : Cert tariff false ⟨0,1,1,1⟩ :=
  checked _ ⟨-78,0,193,45,14⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_112_MidTable : Cert tariff false ⟨0,1,1,2⟩ :=
  checked _ ⟨-78,0,193,47,6⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_120_MidTable : Cert tariff false ⟨0,1,2,0⟩ :=
  checked _ ⟨-80,0,184,37,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_121_MidTable : Cert tariff false ⟨0,1,2,1⟩ :=
  checked _ ⟨-88,0,192,41,8⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_200_MidTable : Cert tariff false ⟨0,2,0,0⟩ :=
  checked _ ⟨-114,0,180,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_201_MidTable : Cert tariff false ⟨0,2,0,1⟩ :=
  checked _ ⟨-114,0,175,0,10⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_202_MidTable : Cert tariff false ⟨0,2,0,2⟩ :=
  checked _ ⟨-98,0,156,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_210_MidTable : Cert tariff false ⟨0,2,1,0⟩ :=
  checked _ ⟨-126,0,170,56,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_1000_MidTable : Cert tariff false ⟨1,0,0,0⟩ :=
  checked _ ⟨-265,813,0,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_1001_MidTable : Cert tariff false ⟨1,0,0,1⟩ :=
  checked _ ⟨-265,813,0,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_1002_MidTable : Cert tariff false ⟨1,0,0,2⟩ :=
  checked _ ⟨-270,818,0,0,5⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_1010_MidTable : Cert tariff false ⟨1,0,1,0⟩ :=
  checked _ ⟨-270,780,0,48,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost0_1100_MidTable : Cert tariff false ⟨1,1,0,0⟩ :=
  checked _ ⟨-270,828,0,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_1_MidTable : Cert tariff true ⟨0,0,0,1⟩ :=
  checked _ ⟨-6,0,0,0,36⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_2_MidTable : Cert tariff true ⟨0,0,0,2⟩ :=
  checked _ ⟨-6,0,0,0,18⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_3_MidTable : Cert tariff true ⟨0,0,0,3⟩ :=
  checked _ ⟨-6,0,0,0,12⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_4_MidTable : Cert tariff true ⟨0,0,0,4⟩ :=
  checked _ ⟨-6,0,0,0,9⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_5_MidTable : Cert tariff true ⟨0,0,0,5⟩ :=
  checked _ ⟨6,0,0,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_10_MidTable : Cert tariff true ⟨0,0,1,0⟩ :=
  checked _ ⟨-24,0,0,90,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_11_MidTable : Cert tariff true ⟨0,0,1,1⟩ :=
  checked _ ⟨-30,0,0,90,18⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_12_MidTable : Cert tariff true ⟨0,0,1,2⟩ :=
  checked _ ⟨-36,0,0,90,18⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_13_MidTable : Cert tariff true ⟨0,0,1,3⟩ :=
  checked _ ⟨-38,0,0,90,14⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_20_MidTable : Cert tariff true ⟨0,0,2,0⟩ :=
  checked _ ⟨-48,0,0,81,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_21_MidTable : Cert tariff true ⟨0,0,2,1⟩ :=
  checked _ ⟨-54,0,0,79,22⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_22_MidTable : Cert tariff true ⟨0,0,2,2⟩ :=
  checked _ ⟨-60,0,0,79,20⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_30_MidTable : Cert tariff true ⟨0,0,3,0⟩ :=
  checked _ ⟨-58,0,0,64,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_100_MidTable : Cert tariff true ⟨0,1,0,0⟩ :=
  checked _ ⟨-126,0,396,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_101_MidTable : Cert tariff true ⟨0,1,0,1⟩ :=
  checked _ ⟨-132,0,397,0,17⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_102_MidTable : Cert tariff true ⟨0,1,0,2⟩ :=
  checked _ ⟨-138,0,398,0,17⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_110_MidTable : Cert tariff true ⟨0,1,1,0⟩ :=
  checked _ ⟨-146,0,368,88,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_1000_MidTable : Cert tariff true ⟨1,0,0,0⟩ :=
  checked _ ⟨-548,1662,0,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma cost1_0_MidTable : Cert tariff true zero :=
  checked _ ⟨0,0,0,0,0⟩ (by decide)
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
private lemma alone_MidTable (d : ℕ) : Cert tariff false ⟨0,0,0,d⟩ := by
  refine ⟨⟨6,0,0,0,0⟩,by simp [Plane.eval],by simp,?_⟩
  rintro ⟨a,b,c,f⟩ ⟨ha,hb,hc,_⟩
  change a ≤ 0 at ha
  change b ≤ 0 at hb
  change c ≤ 0 at hc
  obtain rfl := Nat.eq_zero_of_le_zero ha
  obtain rfl := Nat.eq_zero_of_le_zero hb
  obtain rfl := Nat.eq_zero_of_le_zero hc
  simp [charge,lift,tariff,Plane.eval]
  split <;> decide
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
lemma evenCert (x : Four)
    (ok : 0 < x.a+x.b+x.c → 13*x.a+7*x.b+5*x.c+3*x.d ≤ 20) : Cert tariff false x := by
  obtain ⟨a,b,c,d⟩ := x
  dsimp only at ok
  by_cases e : a = 0
  · subst a
    by_cases e : b = 0
    · subst b
      by_cases e : c = 0
      · subst c
        exact alone_MidTable d
      have bound : 1 ≤ c := by omega
      clear e
      by_cases e : c = 1
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_10_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost0_11_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost0_12_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        by_cases e : d = 3
        · subst d
          exact cost0_13_MidTable
        have bound : 4 ≤ d := by omega
        clear e
        by_cases e : d = 4
        · subst d
          exact cost0_14_MidTable
        have bound : 5 ≤ d := by omega
        clear e
        by_cases e : d = 5
        · subst d
          exact cost0_15_MidTable
        have bound : 6 ≤ d := by omega
        clear e
        omega
      have bound : 2 ≤ c := by omega
      clear e
      by_cases e : c = 2
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_20_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost0_21_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost0_22_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        by_cases e : d = 3
        · subst d
          exact cost0_23_MidTable
        have bound : 4 ≤ d := by omega
        clear e
        omega
      have bound : 3 ≤ c := by omega
      clear e
      by_cases e : c = 3
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_30_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost0_31_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        omega
      have bound : 4 ≤ c := by omega
      clear e
      by_cases e : c = 4
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_40_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        omega
      have bound : 5 ≤ c := by omega
      clear e
      omega
    have bound : 1 ≤ b := by omega
    clear e
    by_cases e : b = 1
    · subst b
      by_cases e : c = 0
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_100_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost0_101_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost0_102_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        by_cases e : d = 3
        · subst d
          exact cost0_103_MidTable
        have bound : 4 ≤ d := by omega
        clear e
        by_cases e : d = 4
        · subst d
          exact cost0_104_MidTable
        have bound : 5 ≤ d := by omega
        clear e
        omega
      have bound : 1 ≤ c := by omega
      clear e
      by_cases e : c = 1
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_110_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost0_111_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost0_112_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        omega
      have bound : 2 ≤ c := by omega
      clear e
      by_cases e : c = 2
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_120_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost0_121_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        omega
      have bound : 3 ≤ c := by omega
      clear e
      omega
    have bound : 2 ≤ b := by omega
    clear e
    by_cases e : b = 2
    · subst b
      by_cases e : c = 0
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_200_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost0_201_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost0_202_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        omega
      have bound : 1 ≤ c := by omega
      clear e
      by_cases e : c = 1
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_210_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        omega
      have bound : 2 ≤ c := by omega
      clear e
      omega
    have bound : 3 ≤ b := by omega
    clear e
    omega
  have bound : 1 ≤ a := by omega
  clear e
  by_cases e : a = 1
  · subst a
    by_cases e : b = 0
    · subst b
      by_cases e : c = 0
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_1000_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost0_1001_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost0_1002_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        omega
      have bound : 1 ≤ c := by omega
      clear e
      by_cases e : c = 1
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_1010_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        omega
      have bound : 2 ≤ c := by omega
      clear e
      omega
    have bound : 1 ≤ b := by omega
    clear e
    by_cases e : b = 1
    · subst b
      by_cases e : c = 0
      · subst c
        specialize ok (by decide)
        by_cases e : d = 0
        · subst d
          exact cost0_1100_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        omega
      have bound : 1 ≤ c := by omega
      clear e
      omega
    have bound : 2 ≤ b := by omega
    clear e
    omega
  have bound : 2 ≤ a := by omega
  clear e
  omega
set_option maxHeartbeats 1300000 in
set_option maxRecDepth 3500 in
lemma oddCert (x : Four)
    (ok : 20*x.a+12*x.b+6*x.c+4*x.d ≤ 20) : Cert tariff true x := by
  obtain ⟨a,b,c,d⟩ := x
  dsimp only at ok
  by_cases e : a = 0
  · subst a
    by_cases e : b = 0
    · subst b
      by_cases e : c = 0
      · subst c
        by_cases e : d = 0
        · subst d
          exact cost1_0_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost1_1_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost1_2_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        by_cases e : d = 3
        · subst d
          exact cost1_3_MidTable
        have bound : 4 ≤ d := by omega
        clear e
        by_cases e : d = 4
        · subst d
          exact cost1_4_MidTable
        have bound : 5 ≤ d := by omega
        clear e
        by_cases e : d = 5
        · subst d
          exact cost1_5_MidTable
        have bound : 6 ≤ d := by omega
        clear e
        omega
      have bound : 1 ≤ c := by omega
      clear e
      by_cases e : c = 1
      · subst c
        by_cases e : d = 0
        · subst d
          exact cost1_10_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost1_11_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost1_12_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        by_cases e : d = 3
        · subst d
          exact cost1_13_MidTable
        have bound : 4 ≤ d := by omega
        clear e
        omega
      have bound : 2 ≤ c := by omega
      clear e
      by_cases e : c = 2
      · subst c
        by_cases e : d = 0
        · subst d
          exact cost1_20_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost1_21_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost1_22_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        omega
      have bound : 3 ≤ c := by omega
      clear e
      by_cases e : c = 3
      · subst c
        by_cases e : d = 0
        · subst d
          exact cost1_30_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        omega
      have bound : 4 ≤ c := by omega
      clear e
      omega
    have bound : 1 ≤ b := by omega
    clear e
    by_cases e : b = 1
    · subst b
      by_cases e : c = 0
      · subst c
        by_cases e : d = 0
        · subst d
          exact cost1_100_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        by_cases e : d = 1
        · subst d
          exact cost1_101_MidTable
        have bound : 2 ≤ d := by omega
        clear e
        by_cases e : d = 2
        · subst d
          exact cost1_102_MidTable
        have bound : 3 ≤ d := by omega
        clear e
        omega
      have bound : 1 ≤ c := by omega
      clear e
      by_cases e : c = 1
      · subst c
        by_cases e : d = 0
        · subst d
          exact cost1_110_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        omega
      have bound : 2 ≤ c := by omega
      clear e
      omega
    have bound : 2 ≤ b := by omega
    clear e
    omega
  have bound : 1 ≤ a := by omega
  clear e
  by_cases e : a = 1
  · subst a
    by_cases e : b = 0
    · subst b
      by_cases e : c = 0
      · subst c
        by_cases e : d = 0
        · subst d
          exact cost1_1000_MidTable
        have bound : 1 ≤ d := by omega
        clear e
        omega
      have bound : 1 ≤ c := by omega
      clear e
      omega
    have bound : 1 ≤ b := by omega
    clear e
    omega
  have bound : 2 ≤ a := by omega
  clear e
  omega
end Alpine.High.Mid

-- MidTransfer
noncomputable section
namespace Alpine.High.Mid
open SimpleGraph Finset Classical Grove Canopy
variable {n j : ℕ} [Nonempty (Fin n)]
    {G : SimpleGraph (Fin n)} {R T : Finset (Fin n)}
    {p : List (Fin n)} {u v x y : Fin n}
def arrivals (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) (x : Fin n) (j : ℕ) :=
  (wordsAt G R T j x).card
def via (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) (x y : Fin n) (j : ℕ) :=
  ((wordsAt G R T j x).filter (fun p => tip p.dropLast = y)).card
set_option maxHeartbeats 650000 in
lemma viaLE (G : SimpleGraph (Fin n)) (R T : Finset (Fin n)) (x y : Fin n) (j : ℕ) :
    via G R T x y j ≤ arrivals G R T x j := card_le_card (filter_subset _ _)
set_option maxHeartbeats 650000 in
lemma prior (s : R ⊆ T) (hp : p ∈ wordsAt G R T j x) :
    tip p.dropLast ∈ T ∧ G.Adj x (tip p.dropLast) ∧ p.dropLast ++ [x] = p := by
  obtain ⟨m,e⟩ := mem_filter.mp hp
  obtain ⟨u,ur,t⟩ := inStage.mp m
  obtain ⟨pr,a,b,t1,t2,ad⟩ := Grove.shorten t
  refine ⟨(shape pr (s ur)).2 (tipMem (tipSpec pr)),?_,?_⟩
  · rw [← e]
    simpa [tip,t1,t2] using ad
  rw [← e]
  obtain ⟨r,rfl⟩ := List.getLast?_eq_some_iff.mp t1
  simp [tip]
set_option maxHeartbeats 650000 in
lemma noReverse {V : Type} [Nonempty V] {G : SimpleGraph V} {T : Finset V}
    {u v : V} {p : List V} (hp : p ∈ routes G T (j+2) u v) :
    tip p.dropLast.dropLast ≠ tip p := by
  induction j generalizing p u v with
  | zero =>
    obtain ⟨a,h,e⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp e
    obtain ⟨b,t,e⟩ := mem_biUnion.mp hq
    obtain ⟨z,hz,rfl⟩ := mem_image.mp e
    rw [show z = [b] from mem_singleton.mp hz]
    exact (mem_erase.mp t).1.symm
  | succ j ih =>
    obtain ⟨a,h,e⟩ := mem_biUnion.mp hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp e
    have pq := ih hq
    obtain ⟨b,t,e⟩ := mem_biUnion.mp hq
    obtain ⟨r,hr,rfl⟩ := mem_image.mp e
    obtain ⟨c,m,e⟩ := mem_biUnion.mp hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp e
    obtain ⟨w,rfl⟩ := starts hs
    simpa [tip,List.getLast?_cons_cons] using pq
set_option maxHeartbeats 650000 in
lemma viaSum (s : R ⊆ T) (G : SimpleGraph (Fin n)) (x : Fin n) (j : ℕ) :
    ∑ y ∈ nbr G univ x, via G R T x y j = arrivals G R T x j := by
  have t (p) (hp : p ∈ wordsAt G R T j x) : tip p.dropLast ∈ nbr G univ x :=
    mem_filter.mpr ⟨mem_univ _,(prior s hp).2.1⟩
  have e := sum_fiberwise_of_maps_to t (fun _ => (1:ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at e
  exact e
set_option maxHeartbeats 650000 in
lemma viaOut (s : R ⊆ T) (G : SimpleGraph (Fin n)) (x : Fin n) (out : y ∉ T) (j : ℕ) :
    via G R T x y j = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro p h
  obtain ⟨m,e⟩ := mem_filter.mp h
  exact out (e ▸ (prior s m).1)
set_option maxHeartbeats 650000 in
lemma transfer (s : R ⊆ T) (a : G.Adj x y) (m : y ∈ T) (j : ℕ) :
    arrivals G R T x j - via G R T x y j = via G R T y x (j+1) := by
  let W := wordsAt G R T j x
  let B := W.filter (fun p => tip p.dropLast ≠ y)
  let C := (wordsAt G R T (j+1) y).filter (fun p => tip p.dropLast = x)
  have size : W.card - via G R T x y j = B.card := by
    have := card_filter_add_card_filter_not (s:=W) (fun p => tip p.dropLast = y)
    change via G R T x y j + B.card = W.card at this
    omega
  change W.card - via G R T x y j = C.card
  rw [size]
  apply le_antisymm
  · refine card_le_card_of_injOn (fun p => p ++ [y]) ?_
      (fun p _ q _ e => List.append_cancel_right e)
    intro p hp
    obtain ⟨h,no⟩ := mem_filter.mp hp
    obtain ⟨t,e⟩ := mem_filter.mp h
    obtain ⟨u,ur,b⟩ := inStage.mp t
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨inStage.mpr ⟨u,ur,extendWord b m (e ▸ a) ?_⟩,
      by simp [tip]⟩,by simp [e]⟩
    intro q _ id
    have z := congrArg List.dropLast id
    simp only [List.dropLast_concat] at z
    rwa [z]
  refine card_le_card_of_injOn List.dropLast ?_ ?_
  · intro p hp
    obtain ⟨m,e⟩ := mem_filter.mp hp
    obtain ⟨t,z⟩ := mem_filter.mp m
    obtain ⟨u,ur,b⟩ := inStage.mp t
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨inStage.mpr ⟨u,ur,(Grove.shorten b).1⟩,e⟩,
      (noReverse b).trans_eq z⟩
  intro p hp q hq e
  have x := (prior s (mem_filter.mp (show p ∈ C from hp)).1).2.2
  have y := (prior s (mem_filter.mp (show q ∈ C from hq)).1).2.2
  rw [e,y] at x
  exact x.symm
end Alpine.High.Mid
end

-- MidBalance
noncomputable section
namespace Alpine.High.Mid
open SimpleGraph Finset Classical Grove Canopy
variable {n : ℕ} [Nonempty (Fin n)]
    {G : SimpleGraph (Fin n)} {R T M : Finset (Fin n)}
    {x y : Fin n} {col : G.Coloring (Fin 2)} {i : Fin 2}
def frame (p : Bool) (f : ℕ → ℕ) : Four :=
  if p then ⟨f 0,f 2,f 4,f 6⟩ else ⟨f 1,f 3,f 5,f 7⟩
def odd (col : G.Coloring (Fin 2)) (i : Fin 2) (x : Fin n) : Bool :=
  decide (col x ≠ i)
def shift (p : Bool) (s t : Four) : ℤ :=
  if p then -tariff (leave s t) t else tariff t (lift s t)
def flow (G : SimpleGraph (Fin n)) (R T : Finset (Fin n))
    (col : G.Coloring (Fin 2)) (i : Fin 2) (x y : Fin n) : ℤ :=
  shift (odd col i x) (frame (odd col i x) (arrivals G R T x))
    (frame (odd col i x) (via G R T x y))
set_option maxHeartbeats 650000 in
lemma wire (s : R ⊆ T) (a : G.Adj x y) (xt : x ∈ T) (yt : y ∈ T)
    (xo : odd col i x = true) (ye : odd col i y = false) :
    flow G R T col i x y = -flow G R T col i y x := by
  simp only [flow,xo,ye,frame,shift,Bool.false_eq_true,if_false,if_true,leave,lift]
  rw [transfer s a yt 0,transfer s a yt 2,transfer s a yt 4,transfer s a yt 6,
    transfer s a.symm xt 1,transfer s a.symm xt 3,transfer s a.symm xt 5]
  rfl
set_option maxHeartbeats 650000 in
lemma skew (s : R ⊆ T) (a : G.Adj x y) (xt : x ∈ T) (yt : y ∈ T)
    (col : G.Coloring (Fin 2)) (i : Fin 2) :
    flow G R T col i x y = -flow G R T col i y x := by
  have ne := col.valid a
  by_cases e : col x = i
  · have g := wire (col:=col) (i:=i) s a.symm yt xt (by simp [odd];omega) (by simp [odd,e])
    omega
  exact wire s a xt yt (by simp [odd,e]) (by simp [odd];omega)
set_option maxHeartbeats 650000 in
lemma balance (s : R ⊆ T) (col : G.Coloring (Fin 2)) (i : Fin 2) :
    (∑ x ∈ T, ∑ y ∈ nbr G T x, flow G R T col i x y) = 0 := by
  let f := flow G R T col i
  have h : (∑ x ∈ T, ∑ y ∈ nbr G T x, f x y) = -(∑ x ∈ T, ∑ y ∈ nbr G T x, f x y) := by
    unfold nbr
    simp only [sum_filter]
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y yt => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x xt => ?_
    by_cases e : G.Adj x y
    · rw [if_pos e,if_pos e.symm];exact skew s e xt yt col i
    rw [if_neg e,if_neg (fun g : G.Adj y x => e g.symm),neg_zero]
  unfold f at h
  omega
set_option maxHeartbeats 650000 in
lemma sumPlane (s : R ⊆ T) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (p : Plane) (x : Fin n) (o : Bool) :
    ∑ y ∈ nbr G univ x, p.eval (frame o (via G R T x y)) =
      p.eval (frame o (arrivals G R T x)) + 2*p.z := by
  cases o <;>
    simp only [Plane.eval,frame,Bool.false_eq_true,if_false,if_true,sum_add_distrib,
      ← mul_sum,← Nat.cast_sum,viaSum s,sum_const,degree reg,nsmul_eq_mul] <;> ring
set_option maxHeartbeats 650000 in
lemma localFlow (s : R ⊆ T) (reg : ∀ v, (G.neighborSet v).ncard = 3)
    (x : Fin n) (cert : Cert tariff (odd col i x) (frame (odd col i x) (arrivals G R T x)))
    (closed : col x ≠ i → ∀ y, G.Adj x y → y ∈ T)
    (source : col x = i → arrivals G R T x 0 = 0) :
    (∑ y ∈ nbr G T x, flow G R T col i x y) + 1080*↑(arrivals G R T x 0) ≤
      18 + 270*↑(nbr G Tᶜ x).card := by
  let o := odd col i x
  let f := flow G R T col i x
  let g (y : Fin n) := if y ∈ T then f y else -270
  obtain ⟨p,total,out,edge⟩ := cert
  have each (y : Fin n) (m : y ∈ nbr G univ x) :
      g y + 1080*↑(via G R T x y 0) ≤ p.eval (frame o (via G R T x y)) := by
    have le (j) := viaLE G R T x y j
    have oddEq : o = true ↔ col x ≠ i := by simp [o,odd]
    by_cases yt : y ∈ T
    · have h : within (frame o (via G R T x y)) (frame o (arrivals G R T x)) := by
        cases e : o <;> exact ⟨le _,le _,le _,le _⟩
      have z := edge _ h
      unfold g f flow
      rw [if_pos yt]
      by_cases eo : odd col i x = true
      · simp only [o,charge,shift,eo,if_true,frame] at z ⊢
        omega
      have t := source (not_not.mp (mt oddEq.mpr eo))
      have v : via G R T x y 0 = 0 := Nat.eq_zero_of_le_zero ((le _).trans t.le)
      simp only [o,charge,shift,eo,v,Nat.cast_zero,mul_zero,add_zero] at z ⊢
      exact z
    have ef : odd col i x = false := by
      have neq := mt (fun h => closed h y (mem_filter.mp m).2) yt
      simp [odd,neq]
    have zero (j) : via G R T x y j = 0 := viaOut s G x yt j
    simpa [g,yt,o,ef,frame,Plane.eval,zero] using out ef
  have e := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,viaSum s,sumPlane s reg] at e
  have eq : (∑ y ∈ nbr G univ x, g y) = (∑ y ∈ nbr G T x, f y) + ↑(nbr G Tᶜ x).card*(-270) := by
    have spl : nbr G univ x = nbr G T x ∪ nbr G Tᶜ x := by
      rw [← union_compl T,nbr,filter_union]; rfl
    have dj : Disjoint (nbr G T x) (nbr G Tᶜ x) :=
      disjoint_compl_right.mono (filter_subset _ _) (filter_subset _ _)
    rw [spl,sum_union dj]
    congr 1
    · exact sum_congr rfl fun _ h => if_pos (mem_filter.mp h).1
    rw [sum_congr (s₁:=nbr G Tᶜ x) rfl (fun y h => show g y = -270 from
      if_neg (mem_compl.mp (mem_filter.mp h).1)),sum_const,nsmul_eq_mul]
  rw [eq] at e
  unfold o f at e
  omega
end Alpine.High.Mid
end

-- MidSegment
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {V : Type} {k i j : ℕ} {G : SimpleGraph V}
    {D S T : Finset V} {f : Fin (2*k) ↪ V} {a b : Fin (2*k)}
    {y z : V} {p q : List V}
lemma insideSegment (left : y ∈ T) (right : z ∈ T)
    (route₁ : p ∈ routes G T i (f a) y) (route₂ : q ∈ routes G T j (f b) z)
    (eq : p.getLast? = q.getLast?) :
    ∃ r ≤ i+j, ∃ Q, Segment G T z y r Q ∧ ∀ u ≤ r, Q u ∈ p.toFinset ∪ q.toFinset := by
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
  exact ⟨P.length,by omega,P.getVert,⟨P.getVert_zero,P.getVert_length,fun u v => sub (valid u v),
    fun _ e => (P.adj_getVert_succ e).1,inj⟩,valid⟩
end Alpine.High
end

-- MidHalo
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k i j m r : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {f : Fin (2*k) ↪ Fin n} {a b : Fin (2*k)}
    {y z : Fin n} {p q : List (Fin n)} {Q : ℕ → Fin n}
omit [NeZero (2*k)] in
lemma deepEven {col : G.Coloring (Fin 2)} {v x : Fin n} {l : Fin 2}
    (reg : ∀ u, (G.neighborSet u).ncard = 3)
    (start : y ∈ depths G D 8) (hp : p ∈ routes G T 8 z y)
    (last : p.getLast? = some v) (deep : v ∈ depths G D 2) (cv : col v = l)
    (cx : col x = l) (mem : x ∈ p.toFinset) : x ∈ depths G D 2 := by
  obtain ⟨h7,u,w,hu,hw,adj⟩ := Grove.shorten hp
  have eq : u = v := Option.some.inj (hu.symm.trans last)
  subst u
  have ne : x ≠ w := fun e => col.valid adj (cv.trans ((congrArg col e).symm.trans cx).symm)
  obtain ⟨s,rfl⟩ := List.getLast?_eq_some_iff.mp last
  simp only [List.dropLast_concat] at hw h7
  obtain ⟨s,rfl⟩ := List.getLast?_eq_some_iff.mp hw
  have h6 := (Grove.shorten h7).1
  simp only [List.dropLast_concat] at h6
  by_cases e : x = v
  · exact e.symm ▸ deep
  apply (walkWithin reg (show y ∈ depths G D (2+6) from start) h6).1
  simpa [e,ne] using mem
omit [NeZero (2*k)] in
lemma sameEight {col : G.Coloring (Fin 2)}
    (s : Segment G T z y r Q) (len : 8 ≤ r) : col (Q 8) = col z := by
  have c (t : ℕ) (u : t+2 ≤ r) : col (Q (t+2)) = col (Q t) := by
    have := col.valid (s.step t (by omega))
    have := col.valid (s.step (t+1) (by omega))
    change col (Q (t+1)) ≠ col (Q (t+2)) at this
    omega
  exact (c 6 len).trans ((c 4 (by omega)).trans ((c 2 (by omega)).trans
    ((c 0 (by omega)).trans (congrArg col s.start))))
set_option maxHeartbeats 1300000 in
theorem mixedGap (h : Meeting G T f a b y z p q 8 8)
    (reg : ∀ x, (G.neighborSet x).ncard = 3) {col : G.Coloring (Fin 2)}
    (sel : HighChoice G col D S k) (mem : ∀ r, f r ∈ S)
    (low : 19 ≤ k) {v : Fin n} (last : p.getLast? = some v)
    (deep : v ∈ depths G D 2) : 6 ≤ (b-a).val := by
  by_contra! hsmall
  obtain ⟨r,rr,Q,s,sub⟩ := insideSegment h.left h.right h.route₁ h.route₂ h.eq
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
  have upper : l ≤ 11 := by omega
  obtain ⟨g,cyc,part⟩ := splice h s (by omega : 2*l = (b-a).val+r+2)
  have impossible : ¬ candidate G col D l := by
    intro c
    have := rankMin c
    rw [sel.rank] at this
    omega
  apply impossible

  have dep : 9 ≤ level k := le_trans (by decide : 9 ≤ level 19) (levelMono low)
  let center := L+1+min r 8
  refine ⟨lower,g,cyc,.inr ⟨by omega,⟨center,by unfold center;omega⟩,true,?_⟩⟩
  intro t
  let j' := (t.val-center)+(center-t.val)
  let w := min j' (2*l-j')
  change g t ∈ depths G D (bandDepth l w true)
  have bd : bandDepth l w true ≤ 9 := by
    unfold bandDepth
    split_ifs <;> omega
  rcases part t with ⟨u,uEq⟩|⟨u,ur,index,uEq⟩
  · rw [uEq]
    exact depth_mono reg D (le_trans bd dep) (sel.deep (mem u))
  rw [uEq]
  have Y := depthStep reg (depth_mono reg D dep (sel.deep (mem a))) h.first
  have Z := depthStep reg (depth_mono reg D dep (sel.deep (mem b))) h.second
  have d : w ≤ j' := min_le_left _ _
  have small : j' + min u (r-u) ≤ 8 := by unfold j' center L;omega
  by_cases special : u = 8
  · subst u
    have zero : j' = 0 := by unfold j' center L;omega
    have sh : bandDepth l w true ≤ 2 := by unfold bandDepth; split_ifs <;> omega
    apply depth_mono reg D sh
    have same := sameEight (col:=col) s ur
    have last' := h.eq.symm.trans last
    have cv : col v = col z := by
      have := colorRoute col h.route₂ last'
      omega
    have dec : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n := Subsingleton.elim _ _
    rw [dec] at sub
    rcases mem_union.mp (sub 8 ur) with left|right
    · exact deepEven reg Y h.route₁ last deep cv same left
    exact deepEven reg Z h.route₂ last' deep cv same right
  apply s.depth reg Z Y ur
  have nonzero : w = 0 → min u (r-u) ≤ 6 := by
    intro we
    unfold w j' center L at we
    omega
  by_cases zero : w = 0
  · have := nonzero zero
    simp [bandDepth,zero,upper];omega
  have wle : bandDepth l w true ≤ w := by simp [bandDepth,zero,upper];split_ifs <;> omega
  exact (Nat.add_le_add_right (wle.trans d) _).trans small
end Alpine.High
end

-- MidRing
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
variable {n k d B L : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} {p : List (Fin n)} {v : Fin n} {C R E W P : ℕ → ℕ}
    [Nonempty (Fin n)] {U : Finset (List (Fin n))}
    (b : Branch16 G col D S T i k d f)
include b
lemma Branch16.packMixed (run : liveEight k C) (deep : v ∈ depths G D 2)
    (fit : fitsRadius k 8 (fun j => if j = 8 then 11 else C j) R)
    (sub : U ⊆ walks G col S T i 8) (endp : ∀ p ∈ U, tip p = v) :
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
    exact a.distinct u v eq (uniqueEight b.reg b.sel run.2.1 x (a.spoke u) (a.route u) q (a.ends u v))
  let L (w : ↥U) := steps w.val
  have len (w : ↥U) : 0 < L w ∧ L w ≤ 8 :=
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
    obtain ⟨par,_,a1,a2⟩ := okEight h b.reg b.sel b.mem (a.color u w) run (by omega)
    by_cases full : (L u+L w)/2 = 8
    · have eq1 : L u = 8 := by omega
      have eq2 : L w = 8 := by omega
      have endp' : (a.word u).getLast? = some v := (tipSpec (spec u).2.2).trans
        (congrArg some (by rw [(spec u).1];exact endp _ u.property))
      rw [eq1,eq2] at h
      have := mixedGap h b.reg b.sel b.mem run.2.1 endp' deep
      rw [if_pos full] at ok
      specialize ok par (by have := run.2.1;omega)
      omega
    rw [if_neg full] at ok
    have := ok par a1
    omega
  rw [← sum_coe_sort U (fun p => R (steps p))]
  refine pack16 a.pos (fun w => R (L w)) ?_ gap
  intro w
  have ok := facts w
  simp only [Nat.sub_add_cancel (len w).1] at ok
  exact ⟨ok.1,ok.2.1⟩
private def bounds20_MidRing (j : ℕ) := ([18,17,16,15,15,13,11,11,9] : List ℕ)[j]?.getD 0
private def rad20_MidRing (k m j : ℕ) := ([0,k,13,12,7,6,5,4,m] : List ℕ)[j]?.getD 0
omit b [NeZero (2*k)] [Nonempty (Fin n)] in
private lemma params20_MidRing (lo : 19 ≤ k) (hi : k ≤ 20) :
    liveEight k bounds20_MidRing ∧ fitsRadius k 8 bounds20_MidRing (rad20_MidRing k 1) ∧
    fitsRadius k 8 (fun j => if j = 8 then 11 else bounds20_MidRing j) (rad20_MidRing k 3) := by
  interval_cases k <;> decide
theorem Branch16.tip20 (lo : 19 ≤ k) (hi : k ≤ 20)
    (m : p ∈ walks G col S T i 8) : tip p ∈ middle G col i D S T :=
  b.positiveEight (params20_MidRing lo hi).1 m
lemma Branch16.mass20 (W : ℕ → ℕ) (v : Fin n) :
    payload G col S T i 8 v W =
      ∑ j ∈ range 8, (wordsAt G (roots G col i S) T j v).card * W (j+1) := by
  unfold payload walks
  rw [sum_filter,sumPool G b.sub]
  apply sum_congr rfl
  intro j _
  rw [← sum_filter]
  exact (sum_const_nat (m:=W (j+1)) (fun p hp => by
    rw [(stageInfo b.sub (mem_filter.mp hp).1).1]))
lemma Branch16.shortDepth20 (lo : 19 ≤ k) {j : ℕ} (hj : j ≤ 5)
    (pos : 0 < (wordsAt G (roots G col i S) T j v).card) : v ∈ depths G D 2 := by
  obtain ⟨p,hp⟩ := card_pos.mp pos
  obtain ⟨m,endp⟩ := mem_filter.mp hp
  have t := (stageInfo b.sub m).1
  have dep := levelMono lo
  rw [show level 19 = 9 by decide] at dep
  have mem : p ∈ walks G col S T i 8 := stagePool9 (by omega : j < 8) m
  obtain ⟨_,_,a,y,_,e,path⟩ := b.word mem
  have ys : y ∈ depths G D (2+steps p) := depthStep b.reg
    (depth_mono b.reg D (by omega : 2+steps p+1 ≤ level k) (b.sel.deep (b.mem a))) e
  rw [← endp]
  exact (walkWithin b.reg ys path).1 (tipMem (tipSpec path))
set_option maxHeartbeats 850000 in
theorem Branch16.ring20 (lo : 19 ≤ k) (hi : k ≤ 20) (v : Fin n) :
    let N := fun j => (wordsAt G (roots G col i S) T j v).card
    (20*N 0 + 12*N 2 + 6*N 4 + 4*N 6 ≤ 20) ∧
    (N 1 + N 3 + N 5 > 0 → 13*N 1 + 7*N 3 + 5*N 5 + 3*N 7 ≤ 20) := by
  intro N
  let U := (walks G col S T i 8).filter (fun p => tip p = v)
  have sub : U ⊆ walks G col S T i 8 := filter_subset _ _
  have ep : ∀ p ∈ U, tip p = v := fun _ h => (mem_filter.mp h).2
  obtain ⟨run,norm,strong⟩ := params20_MidRing lo hi
  constructor
  · have bound : payload G col S T i 8 v (rad20_MidRing k 1) ≤ k := b.packRadiusEight run norm sub ep
    rw [b.mass20] at bound
    simp [Finset.sum_range_succ,rad20_MidRing] at bound
    unfold N
    interval_cases k <;> omega
  intro gt
  have deep : v ∈ depths G D 2 := by
    rcases (by omega : 0 < N 1 ∨ 0 < N 3 ∨ 0 < N 5) with h|h|h
    · exact b.shortDepth20 lo (by decide : 1 ≤ 5) h
    · exact b.shortDepth20 lo (by decide : 3 ≤ 5) h
    exact b.shortDepth20 lo (by decide : 5 ≤ 5) h
  have bound : payload G col S T i 8 v (rad20_MidRing k 3) ≤ k := b.packMixed run deep strong sub ep
  rw [b.mass20] at bound
  simp [Finset.sum_range_succ,rad20_MidRing] at bound
  unfold N
  interval_cases k <;> omega
end Alpine.High
end

-- MidDense
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy Mid
variable {n k d : ℕ} [NeZero (2*k)] {G : SimpleGraph (Fin n)}
    {D S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    {f : Fin (2*k) ↪ Fin n} [Nonempty (Fin n)]
    (b : Branch16 G col D S T i k d f)
include b
set_option maxHeartbeats 850000 in
lemma Branch16.zero20 (lo : 19 ≤ k) (hi : k ≤ 20)
    {x : Fin n} (m : x ∉ middle G col i D S T) (y : Fin n) :
    flow G (roots G col i S) T col i x y = 0 := by
  let R := roots G col i S
  have none (j : ℕ) (u : j < 8) : arrivals G R T x j = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨z,e⟩ := mem_filter.mp hp
    exact m (e ▸ b.tip20 lo hi (stagePool9 u z))
  have no (j : ℕ) (u : j < 8) : via G R T x y j = 0 :=
    Nat.eq_zero_of_le_zero ((viaLE G R T x y j).trans (none j u).le)
  change flow G R T col i x y = 0
  unfold flow
  cases h : odd col i x <;>
    simp only [frame,Mid.shift,Bool.false_eq_true,if_false,if_true,leave,lift]
  all_goals
    simp only [none 0 (by decide), none 1 (by decide), none 2 (by decide), none 3 (by decide),
      none 4 (by decide), none 5 (by decide), none 6 (by decide),
      no 0 (by decide), no 1 (by decide), no 2 (by decide), no 3 (by decide),
      no 4 (by decide), no 5 (by decide), no 6 (by decide), no 7 (by decide),
      tsub_zero]
    decide
set_option maxHeartbeats 850000 in
theorem Branch16.dense20 (lo : 19 ≤ k) (hi : k ≤ 20) :
    60 * cross G (roots G col i S) T ≤
      (middle G col i D S T).card + 15 * farLinks G col i S T := by
  let M := middle G col i D S T
  let R := roots G col i S
  have mt : M ⊆ T := sdiff_subset.trans inter_subset_right
  have cost (x : Fin n) (xm : x ∈ M) :
      (∑ y ∈ nbr G T x, flow G R T col i x y) + 1080*↑(arrivals G R T x 0) ≤
        18 + 270*↑(nbr G Tᶜ x).card := by
    refine localFlow b.sub b.reg x ?_ (b.bank.closed x (mt xm)) ?_
    · have h := b.ring20 lo hi x
      cases o : odd col i x
      · exact evenCert _ h.2
      exact oddCert _ h.1
    intro e
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨m,endp⟩ := mem_filter.mp hp
    obtain ⟨u,ur,t⟩ := inStage.mp m
    have := colorRoute col t (tipSpec t)
    rw [endp,e,(root_mem ur).2.1] at this
    omega
  have total : (∑ x ∈ M, ∑ y ∈ nbr G T x, flow G R T col i x y) = 0 := by
    refine Eq.trans (sum_subset mt ?_) (balance b.sub col i)
    intro x _ no
    exact sum_eq_zero fun y _ => b.zero20 lo hi no y
  have init : ∑ x ∈ M, arrivals G R T x 0 = cross G R T := by
    have inc (p) (hp : p ∈ stage G R T 0) : tip p ∈ M := b.tip20 lo hi
      (stagePool9 (by decide : 0 < 8) hp)
    have e := sum_fiberwise_of_maps_to inc (fun _ => (1:ℕ))
    simp only [sum_const,smul_eq_mul,mul_one,startCount] at e
    exact e
  have cap : ∑ x ∈ M, (nbr G Tᶜ x).card ≤ farLinks G col i S T :=
    crossSub G (show M ⊆ T \ R from sdiff_subset_sdiff inter_subset_right Subset.rfl) Subset.rfl
  have z := sum_le_sum cost
  rw [sum_add_distrib,total,← mul_sum,← Nat.cast_sum,init,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← Nat.cast_sum] at z
  change 60 * cross G R T ≤ M.card + 15 * farLinks G col i S T
  omega
end Alpine.High
end

-- HighMain
noncomputable section
namespace Alpine.High
open SimpleGraph Finset Classical Grove Canopy
theorem below19 {n k d : ℕ} [Nonempty (Fin n)] {G : SimpleGraph (Fin n)}
    {U S T : Finset (Fin n)} {col : G.Coloring (Fin 2)} {i : Fin 2}
    (reg : ∀ x, (G.neighborSet x).ncard = 3)
    (no : long G 7) (h : remaining16 col U S T i k d) : k ≤ 18 :=
  below19_of_short reg no h (fun b lo hi => b.dense20 lo hi)
end Alpine.High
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
    (bound : (let k := Classical.choose (coreRank col (fun D j => (fun S : Finset (Fin n) => S.filter fun x => (S.filter (G.Adj x)).card = 3)^[j] D)); 19 ≤ k)) :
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
  have hi := High.below19 reg no w
  omega
end Splice
end

open Splice Grove
theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1.H4 := by
  intro n inst G col reg no dense B l sz price bound
  have cut : boundary G B ≤ 42 := by
    unfold boundary nbr
    have eq : (fun a b : Fin n => Classical.propDecidable (a = b)) = instDecidableEqFin n :=
      Subsingleton.elim _ _
    rw [eq]
    exact price
  obtain ⟨S,sub,pos,den,m,hm,off⟩ := localMatch42 col reg no l sz cut bound
  exact ⟨S,sub,pos,den,m,hm.adj,hm.rev,off⟩
