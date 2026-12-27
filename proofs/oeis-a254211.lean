import OMAStatements.S_oeis_a254211
import Mathlib.Data.Nat.Prime.Basic

open OMA.S_oeis_a254211

def run (a b k : ℕ) := (List.replicate k [a,1,b]).flatten
def safe (b s : ℕ) (w : List ℕ) :=
  validSteps b w ∧ sumsSatisfy (fun x => ¬ x.Prime) s w

theorem np (d : ℕ) {n : ℕ} (h : d ∣ n := by omega)
    (l : 2 ≤ d := by decide) (u : d < n := by omega) : ¬ n.Prime :=
  Nat.not_prime_of_dvd_of_lt h l u

-- Each copy adds six. In either direction all intermediate sums
-- have divisor two or three.
theorem repeatSafe {a b : ℕ} (e : a=3 ∧ b=2 ∨ a=2 ∧ b=3) (k s) (w : List ℕ)
    (h : 6 ∣ s) (l : 6≤s) (g : safe b (s+6*k) w) :
    safe b s (run a b k ++ w) := by
  induction k generalizing s with
  | zero => simpa [run] using g
  | succ k ih =>
    rw [show run a b (k+1) = [a,1,b] ++ run a b k by simp [run,List.replicate_succ],
        List.append_assoc]
    have t := ih (s+6) (by omega) (by omega) (by rwa [show s+6+6*k=s+6*(k+1) by omega])
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [safe,validSteps,sumsSatisfy] at t ⊢
    · exact ⟨t.1,np 3,np 2,np 2,t.2⟩
    · exact ⟨t.1,np 2,np 3,np 2,t.2⟩

def half (k) := [1,3,2] ++ run 3 2 k ++ [3,2,3]
def word (k) := half k ++ [2] ++ (half k).reverse

theorem OMA.solution : type_of% @OMA.S_oeis_a254211.main := by
  intro n
  let k := 35*n+11
  have h : safe 0 0 (word k) := by
    have e : (run 3 2 k).reverse = run 2 3 k := by simp [run,List.reverse_flatten]
    have t : safe 2 6 (run 3 2 k ++ ([3,2,3,2,3,2,3] ++ (run 2 3 k ++ [2,3,1]))) := by
      apply repeatSafe (by decide) _ _ _ (by decide) (by decide)
      have b := repeatSafe (a:=2) (b:=3) (by decide) k (6+6*k+18) [2,3,1]
        (by omega) (by omega) (by
          simp [safe,validSteps,sumsSatisfy,k]
          exact ⟨np 2,np 7,np 2⟩)
      simp [safe,validSteps,sumsSatisfy,k] at b ⊢
      exact ⟨b.1,np 3,np 7,np 2,np 2,np 5,np 3,np 2,b.2⟩
    rw [show word k = [1,3,2] ++ (run 3 2 k ++ ([3,2,3,2,3,2,3] ++ (run 2 3 k ++ [2,3,1]))) by
      simp [word,half,e,List.append_assoc]]
    exact ⟨by simpa [validSteps] using t.1,by exact ⟨by decide,by decide,by decide,t.2⟩⟩
  refine ⟨word k,?_,h.1,h.2,?_⟩
  · simp [word,half,run,List.length_flatten,k]; omega
  · simpa [word] using h.2
