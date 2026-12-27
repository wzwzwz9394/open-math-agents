import OMAStatements.S_oeis_a240825

open OMA.S_oeis_a240825

abbrev MM := Std.HashMap ℕ ℕ

def calcM (k : ℕ) : ℕ → ℕ → StateM MM ℕ
  | 0, _ => pure 0
  | t+1, i => do
    if i ≤ 2*k then return i
    if let some v := (← get)[i]? then return v
    let a ← calcM k t (i-k)
    let b ← calcM k t (i-2*k)
    let p ← calcM k t (i-a)
    let q ← calcM k t (i-b)
    modify fun s => s.insert i (p+q)
    return p+q

def kk : ℕ := 3521820862352063737651940256726584056118675
def tt : ℕ := 60*kk + 892043907990318009413751191264813064208627

inductive CT where
  | nil
  | node (l : CT) (i v : ℕ) (r : CT)
  deriving Inhabited, Lean.ToExpr

def mkCT (a : Array (ℕ × ℕ)) : ℕ → ℕ → ℕ → CT
  | 0, _, _ => .nil
  | t+1, j, n => if n = 0 then .nil else
    let h := n/2
    let p := a[j+h]!
    .node (mkCT a t j h) p.1 p.2 (mkCT a t (j+h+1) (n-h-1))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 10000000 in
def ctData : CT := eval% (let s := (calcM kk 160 tt {}).2; let a := (s.toList.mergeSort (fun p q => p.1 ≤ q.1)).toArray; mkCT a 20 0 a.size)

def CT.read : CT → ℕ → ℕ
  | .nil, _ => 0
  | .node l j v r, i => if i < j then l.read i else if i = j then v else r.read i

def CT.allB (p : ℕ → ℕ → Bool) : CT → Bool
  | .nil => true
  | .node l i v r => p i v && l.allB p && r.allB p

def cv (k : ℕ) (t : CT) (i : ℕ) : ℕ := if i ≤ 2*k then i else t.read i

def pointB (k : ℕ) (g : ℕ → ℕ) (i v : ℕ) : Bool :=
  let a := g (i-k)
  let b := g (i-2*k)
  let c := g (i-a)
  let d := g (i-b)
  decide (0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ v = c+d)

set_option maxHeartbeats 10000000 in
lemma dataGood : ctData.allB (pointB kk (cv kk ctData)) = true := by decide +kernel

lemma finalLarge : tt+kk ≤ cv kk ctData tt := by decide +kernel

lemma CT.readGood {p : ℕ → ℕ → Bool} {t : CT} (hp : t.allB p = true) {i : ℕ}
    (hi : t.read i ≠ 0) : p i (t.read i) = true := by
  induction t with
  | nil => simp [CT.read] at hi
  | node l j v r hl hr =>
    simp only [CT.allB, Bool.and_eq_true] at hp
    simp only [CT.read] at hi ⊢
    split <;> rename_i hc
    · exact hl hp.1.2 (by simpa [hc] using hi)
    · split <;> rename_i he
      · subst j; exact hp.1.1
      · exact hr hp.2 (by simpa [hc,he] using hi)

lemma noLarge (k : ℕ) (hk : 0 < k) (ct : CT) (hg : ct.allB (pointB k (cv k ct)) = true)
    (j : ℕ) (hj : 0 < j) (hlarge : j+k ≤ cv k ct j) : ¬ Immortal (2*k) k := by
  rintro ⟨f, hinit, rest⟩
  have recu (i : ℕ) (hi : 2*k < i) : i - f (i-k) ∈ Set.Ico 1 i ∧
      i - f (i-2*k) ∈ Set.Ico 1 i ∧ f i = f (i-f (i-k))+f (i-f (i-2*k)) := by
    obtain ⟨a,b,c,d,e⟩ := rest i hi
    exact ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,e⟩
  have sound (i : ℕ) (hi : 0 < i) (hn : cv k ct i ≠ 0) : f i = cv k ct i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases small : i ≤ 2*k
      · simpa [cv,small] using hinit i hi small
      have hn' : ct.read i ≠ 0 := by simpa [cv,small] using hn
      have ok := CT.readGood hg hn'
      simp only [pointB, decide_eq_true_eq] at ok
      obtain ⟨ha,hb,hc,hd,he⟩ := ok
      have ea := ih (i-k) (by omega) (by omega) (by omega)
      have eb := ih (i-2*k) (by omega) (by omega) (by omega)
      obtain ⟨⟨h1,h2⟩, ⟨h3,h4⟩, h5⟩ := recu i (by omega)
      simp only [ea,eb] at h1 h2 h3 h4 h5
      rw [h5, ih _ h2 h1 (by omega), ih _ h4 h3 (by omega)]
      rw [show cv k ct i = ct.read i from if_neg small]
      exact he.symm
  have eqj := sound j hj (by omega)
  by_cases h : j+k ≤ 2*k
  · have hs : j ≤ 2*k := by omega
    simp [cv,hs] at hlarge
    omega
  · have h0 := ((recu (j+k) (by omega)).1).1
    rw [Nat.add_sub_cancel, eqj] at h0
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a240825.main) := by
  intro hm
  apply noLarge kk (by decide) ctData dataGood tt (by decide) finalLarge
  exact (hm (2*kk) kk (by decide) (by decide)).2 (Or.inl rfl)
