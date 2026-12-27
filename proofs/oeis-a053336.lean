import OMAStatements.S_oeis_a053336
import Mathlib.Data.List.Induction

namespace OMA.P_oeis_a053336

open Nat OMA.S_oeis_a053336

def P (d n : ℕ) (l : List ℕ) : Prop :=
  l.length = n ∧ (∀ a ∈ l, a=d ∨ a=d+1) ∧ 2^n ∣ ofDigits 10 l

-- Adjoining the most significant digit gives exactly one parity choice.
lemma liftDigit (d n m : ℕ) (hm : 2^n ∣ m) :
    ∃! a, (a=d ∨ a=d+1) ∧ 2^(n+1) ∣ m + 10^n*a := by
  obtain ⟨q,rfl⟩ := hm
  have e (a : ℕ) : 2^(n+1) ∣ 2^n*q+10^n*a ↔ (q+a)%2=0 := by
    have ho : 5^n%2=1 := by rw [Nat.pow_mod]; simp
    rw [show 10^n=(2:ℕ)^n*5^n from mul_pow 2 5 n, mul_assoc,
        ← mul_add,pow_succ,Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos _),Nat.dvd_iff_mod_eq_zero]
    simp [Nat.add_mod,Nat.mul_mod,ho]
  simp only [ExistsUnique,e]
  by_cases h : (q+d)%2=0
  · exact ⟨d,by omega,by intros; omega⟩
  · exact ⟨d+1,by omega,by intros; omega⟩

lemma lists (d n : ℕ) : ∃! l, P d n l := by
  induction n with
  | zero => exact ⟨[],by simp [P],fun l h => List.eq_nil_of_length_eq_zero h.1⟩
  | succ n ih =>
    obtain ⟨l,⟨hl,hm,hd⟩,u⟩ := ih
    obtain ⟨c,⟨hc,he⟩,v⟩ := liftDigit d n _ hd
    refine ⟨l++[c],?_,?_⟩
    · simp [P,hl,ofDigits_append,he]
      rintro a (h|rfl)
      · exact hm a h
      · exact hc
    · rintro s ⟨hs,ha,hb⟩
      induction s using List.reverseRecOn with
      | nil => simp at hs
      | append_singleton r b _ =>
        simp at hs
        simp only [List.forall_mem_append,List.forall_mem_singleton] at ha
        rw [ofDigits_append,ofDigits_singleton,hs] at hb
        have e : 2^n ∣ 10^n*b := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by decide) n) _
        have j := u r ⟨hs,ha.1,(Nat.dvd_add_left e).mp
          ((pow_dvd_pow 2 (Nat.le_succ n)).trans hb)⟩
        rw [j] at hb ⊢
        rw [v _ ⟨ha.2,hb⟩]

lemma recover {d : ℕ} {l : List ℕ} (h : d=3 ∨ d=5) (p : ∀ x ∈ l, x=d ∨ x=d+1) :
    digits 10 (ofDigits 10 l) = l :=
  digits_ofDigits 10 (by decide) l (fun a ha => by have := p a ha; omega)
    fun ne => by have := p _ (List.getLast_mem ne); omega

lemma numbers (d n : ℕ) (h : d=3 ∨ d=5) :
    ∃! m, (digits 10 m).length=n ∧ (∀ a ∈ digits 10 m,a=d ∨ a=d+1) ∧ 2^n ∣ m := by
  obtain ⟨l,p,u⟩ := lists d n
  refine ⟨ofDigits 10 l,by simp only [recover h p.2.1]; exact p,?_⟩
  rintro m ⟨f,g,j⟩
  rw [← u (digits 10 m) ⟨f,g,by rwa [ofDigits_digits]⟩,ofDigits_digits]

lemma ofDigits_add_complement (l : List ℕ) (hl : ∀ d ∈ l, d ≤ 9) :
    ofDigits 10 l + ofDigits 10 (l.map (fun d => 9 - d)) + 1 = 10 ^ l.length := by
  induction l with
  | nil => simp [ofDigits]
  | cons a t ih =>
    have ha : a ≤ 9 := hl a (List.mem_cons_self ..)
    have ht : ∀ d ∈ t, d ≤ 9 := fun d hd => hl d (List.mem_cons_of_mem _ hd)
    have ih' := ih ht
    simp only [List.map_cons, ofDigits, List.length_cons, pow_succ, Nat.cast_id]
    omega

end OMA.P_oeis_a053336

open Nat OMA.P_oeis_a053336 OMA.S_oeis_a053336 in
theorem OMA.solution : type_of% @OMA.S_oeis_a053336.main := by
  intro n hn
  have u : ∃! m, IsA053336 n m := numbers 5 n (by decide)
  refine ⟨u,numbers 3 n (by decide),?_⟩
  rintro x y hx ⟨len,mem,dvd⟩
  apply u.unique hx
  have hd : 2^n ∣ 10^n - y := Nat.dvd_sub (pow_dvd_pow_of_dvd (by decide) n) dvd
  have eq := ofDigits_digits 10 y
  cases h : digits 10 y with
  | nil => simp [h] at len; omega
  | cons c l =>
    rw [h,List.length_cons] at len
    simp only [h,List.forall_mem_cons] at mem
    rw [h,ofDigits_cons] at eq
    have h2 : 2 ∣ y := (pow_dvd_pow 2 hn).trans dvd
    have hc : c = 4 := by omega
    subst c
    let t := 6 :: l.map (fun z => 9-z)
    have ht : ∀ z ∈ t, z=5 ∨ z=6 := by
      intro z hz
      simp only [t,List.mem_cons,List.mem_map] at hz
      rcases hz with rfl | ⟨w,hw,rfl⟩
      · omega
      · have := mem.2 w hw; omega
    have hs : ofDigits 10 t = 10^n - y := by
      have := ofDigits_add_complement l (fun w hw => by have := mem.2 w hw; omega)
      rw [← len,pow_succ]
      simp only [t,ofDigits_cons]
      omega
    refine ⟨?_,?_,hd⟩ <;> rw [← hs,recover (d:=5) (by decide) ht]
    · simpa [t] using len
    · exact ht
