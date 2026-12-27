import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-! A bounded arithmetic filter for common-tail witnesses. -/

-- Credit: @TheBeems
-- The smaller hypotheses only need inputs for which a bounded deterministic inverse-unit
-- decoder has no positive smaller three-unit witness. The decoder is proven sound at any depth.
namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
open CollatzConjecture
private def affStep (p : ℕ × ℕ) : Option (ℕ × ℕ) :=
  if p.1 % 2 ≠ 0 then none
  else if p.2 % 2 = 0 then some (p.1/2,p.2/2)
  else some (3*p.1,3*p.2+1)
private def affRun : ℕ → (ℕ × ℕ) → Option (ℕ × ℕ)
  | 0, p => some p
  | t+1, p => (affStep p).bind (affRun t)

private theorem affStep_sound (p r : ℕ × ℕ) (h : affStep p = some r) (q : ℕ) :
    collatzStep (p.1*q+p.2) = r.1*q+r.2 := by
  rcases p with ⟨a,b⟩
  simp only [affStep] at h
  split at h
  · contradiction
  rename_i ha
  have ha0 : a%2=0 := by omega
  have hp : (a*q+b)%2=b%2 := by
    rw [Nat.add_mod, Nat.mul_mod, ha0]
    simp
  have ha' : a=2*(a/2) := by omega
  simp only [collatzStep,Nat.even_iff,hp]
  split at h
  · rename_i hb
    simp only [Option.some.injEq] at h
    subst r
    rw [if_pos hb]
    have hb' : b=2*(b/2) := by omega
    have eq : a*q+b=2*((a/2)*q+b/2) := by
      conv_lhs => rw [ha',hb']
      ring
    rw [eq]
    simp
  · rename_i hb
    simp only [Option.some.injEq] at h
    subst r
    rw [if_neg hb]
    simp only
    ring

private theorem affRun_sound (t : ℕ) (p r : ℕ × ℕ) (h : affRun t p=some r) (q : ℕ) :
    (collatzStep^[t]) (p.1*q+p.2) = r.1*q+r.2 := by
  induction t generalizing p with
  | zero =>
    simp only [affRun,Option.some.injEq] at h
    subst r
    rfl
  | succ t ih =>
    simp only [affRun] at h
    cases hs : affStep p with
    | none => simp [hs] at h
    | some p' =>
      simp only [hs,Option.bind_some] at h
      rw [Function.iterate_succ_apply, affStep_sound p p' hs q, ih p' h]



private def inverseUnit (y : ℕ) : ℕ :=
  match y % 9 with
  | 1 => 12*(y/9)+1
  | 2 => 6*(y/9)+1
  | 4 => 12*(y/9)+5
  | 5 => 24*(y/9)+13
  | 7 => 48*(y/9)+37
  | 8 => 6*(y/9)+5
  | _ => y

private theorem inverse1 (q : ℕ) :
    (collatzStep^[3]) (12*q+1) = 9*q+1 :=
  affRun_sound 3 (12,1) (9,1) (by decide) q
private theorem inverse2 (q : ℕ) :
    (collatzStep^[2]) (6*q+1) = 9*q+2 :=
  affRun_sound 2 (6,1) (9,2) (by decide) q
private theorem inverse4 (q : ℕ) :
    (collatzStep^[3]) (12*q+5) = 9*q+4 :=
  affRun_sound 3 (12,5) (9,4) (by decide) q
private theorem inverse5 (q : ℕ) :
    (collatzStep^[4]) (24*q+13) = 9*q+5 :=
  affRun_sound 4 (24,13) (9,5) (by decide) q
private theorem inverse7 (q : ℕ) :
    (collatzStep^[5]) (48*q+37) = 9*q+7 :=
  affRun_sound 5 (48,37) (9,7) (by decide) q
private theorem inverse8 (q : ℕ) :
    (collatzStep^[2]) (6*q+5) = 9*q+8 :=
  affRun_sound 2 (6,5) (9,8) (by decide) q

theorem inverseUnit_sound (y : ℕ) :
    ∃ t : ℕ, t ≤ 5 ∧ (collatzStep^[t]) (inverseUnit y) = y := by
  have hy := Nat.mod_add_div y 9
  have hy9 : y % 9 < 9 := Nat.mod_lt _ (by decide)
  interval_cases h : y % 9
  · exact ⟨0, by decide, by simp [inverseUnit, h]⟩
  · refine ⟨3, by decide, ?_⟩
    simp only [inverseUnit,h]
    rw [inverse1]
    omega
  · refine ⟨2, by decide, ?_⟩
    simp only [inverseUnit,h]
    rw [inverse2]
    omega
  · exact ⟨0, by decide, by simp [inverseUnit, h]⟩
  · refine ⟨3, by decide, ?_⟩
    simp only [inverseUnit,h]
    rw [inverse4]
    omega
  · refine ⟨4, by decide, ?_⟩
    simp only [inverseUnit,h]
    rw [inverse5]
    omega
  · exact ⟨0, by decide, by simp [inverseUnit, h]⟩
  · refine ⟨5, by decide, ?_⟩
    simp only [inverseUnit,h]
    rw [inverse7]
    omega
  · refine ⟨2, by decide, ?_⟩
    simp only [inverseUnit,h]
    rw [inverse8]
    omega

theorem inverseUnit_iter_sound (j y : ℕ) :
    ∃ t : ℕ, t ≤ 5*j ∧ (collatzStep^[t]) ((inverseUnit^[j]) y) = y := by
  induction j generalizing y with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ j ih =>
      obtain ⟨u,hu,hu'⟩ := inverseUnit_sound y
      obtain ⟨v,hv,hv'⟩ := ih (inverseUnit y)
      refine ⟨u+v, by omega, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_add_apply, hv', hu']

theorem bounded_filter_sound (n i j : ℕ)
    (h : 0 < (inverseUnit^[j]) ((collatzStep^[i]) n))
    (hsmall : (inverseUnit^[j]) ((collatzStep^[i]) n) < n)
    (hunit : (inverseUnit^[j]) ((collatzStep^[i]) n) % 3 ≠ 0) :
    ∃ m i j : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧
      (collatzStep^[i]) n = (collatzStep^[j]) m := by
  obtain ⟨t, _, ht⟩ := inverseUnit_iter_sound j ((collatzStep^[i]) n)
  exact ⟨_,i,t,h,hsmall,hunit,ht.symm⟩


def H1 : Prop :=
  ∀ n:ℕ,300<n→n%4608∈[167,347,743,1607,1787,1895,2075,2471]→n%73728∉[6143,347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]→n%124416∉[2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]→n%147456∉[74399,6503,84767,24647,98555,102335,106223,32603,108455,42215,121595,133799,60719]→n%294912∉[73967,78503,152879,9959,89339,166559,241439,20507,246119,248999,102047,249575,176927,33863,181607,185063,260123,41819,42143,264263,265127,193703,47039,195359,121703,195611,198383,272219,198887,200615,129191,277439,133871,134375,135419,213755,217391,217535]→n%243=167→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

def H2 : Prop :=
  ∀ n:ℕ,300<n→n%4608∈[167,347,743,1607,1787,1895,2075,2471]→n%73728∉[6143,347,815,1535,1607,1787,1823,2075,2471,2975,3119,3911,4091,4199,4379,4955,6215,6431,6683,7079,7259,8447,8699,8735,8807,8987,9383,9563,10031,10175,10823,11687,11867,12443,13307,13991,14063,14171,14567,14639,15431,15647,15899,16295,17519,17663,17915,17951,18779,19247,19967,20039,20219,20903,21407,21551,21659,22127,22343,22811,23387,23783,24863,25115,25511,26303,26879,27131,27167,27239,27995,28463,29255,29435,30119,30191,30299,30623,30875,30911,31559,32423,32999,33071,33791,34043,34079,34331,34799,35375,36095,36167,36347,36455,36635,37211,37679,38399,38471,38651,38687,39335,39515,39839,39983,40559,40775,41243,41639,42287,43259,43295,43547,45311,45383,45563,45671,45851,46427,46895,47687,48551,48731,49343,49775,50171,50855,51503,52295,52511,52763,53231,53375,54527,54779,55643,55967,56111,56831,56903,57083,57119,57767,58415,58559,58991,59207,59423,59675,60251,61727,61799,61979,62375,62447,63131,63743,63995,64031,64859,65255,65327,66119,66335,66983,67163,67631,67739,67775,68603,69287,69863,70655,70727,70907,70943,71195,71663,72095,72959,73031,73211]→n%124416∉[2075,7259,10823,18599,22811,23783,31559,34151,39335,40955,48731,53915,54887,61691,64283,65255,69467,73031,80807,85019,93767,95387,96359,101543,103163,110939,117095,123899]→n%147456∉[74399,6503,84767,24647,98555,102335,106223,32603,108455,42215,121595,133799,60719]→n%294912∉[73967,78503,152879,9959,89339,166559,241439,20507,246119,248999,102047,249575,176927,33863,181607,185063,260123,41819,42143,264263,265127,193703,47039,195359,121703,195611,198383,272219,198887,200615,129191,277439,133871,134375,135419,213755,217391,217535]→n%243≠167→let g:ℕ→ℕ:=fun y=>match y%9 with |1=>12*(y/9)+1|2=>6*(y/9)+1|4=>12*(y/9)+5|5=>24*(y/9)+13|7=>48*(y/9)+37|8=>6*(y/9)+5|_=>y;(∀ i≤100,∀ j≤8,let m:=(g^[j]) ((collatzStep^[i]) n);m=0 ∨ n ≤ m ∨ m%3=0)→(∃ B:ℕ,∀ t:ℕ,(collatzStep^[t]) n ≤ B) ∨ (∃ m i j:ℕ,0 < m ∧ m < n ∧ m%3≠0 ∧ (collatzStep^[i]) n=(collatzStep^[j]) m)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hn h0 ha hb hc hd he
  by_cases hgood : ∃ i j : ℕ, i ≤ 100 ∧ j ≤ 8 ∧
      0 < (inverseUnit^[j]) ((collatzStep^[i]) n) ∧
      (inverseUnit^[j]) ((collatzStep^[i]) n) < n ∧
      (inverseUnit^[j]) ((collatzStep^[i]) n) % 3 ≠ 0
  · obtain ⟨i,j,_,_,hp,hs,hu⟩ := hgood
    exact Or.inr (bounded_filter_sound n i j hp hs hu)
  · have hfail : ∀ i ≤ 100, ∀ j ≤ 8, let m := (inverseUnit^[j]) ((collatzStep^[i]) n); m=0 ∨ n ≤ m ∨ m%3=0 := by
      intro i hi j hj
      let m := (inverseUnit^[j]) ((collatzStep^[i]) n)
      change m=0 ∨ n ≤ m ∨ m%3=0
      by_cases hzero : m=0
      · exact Or.inl hzero
      by_cases hge : n ≤ m
      · exact Or.inr (Or.inl hge)
      by_cases hdiv : m%3=0
      · exact Or.inr (Or.inr hdiv)
      exfalso
      apply hgood
      exact ⟨i,j,hi,hj,by omega,by omega,hdiv⟩
    have hc' : n%73728 ≠ 6143 := by simpa using hc
    have ha' : n%73728 ∉ (6143 :: _) := fun h => (List.mem_cons.mp h).elim hc' ha
    by_cases hz : n%243=167
    · exact h1 n hn h0 ha' hb hd he hz hfail
    · exact h2 n hn h0 ha' hb hd he hz hfail
end OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
