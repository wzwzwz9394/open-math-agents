import OMAStatements.S_mo_486998

-- Credit: @sunidhiashtekar. @hkvst suggested imposing vanishing residues at
-- split poles. The polynomial congruence below allows arbitrary separable poles.
namespace OMA.R_mo_486998_R1

open Polynomial

/-- Find a pole polynomial and the set of critical coordinates. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ (h : ℚ[X]) (s : Finset ℚ),
    h.Monic ∧ h.natDegree = m ∧ h.Separable ∧ s.card = 2*m ∧
    let w : ℚ[X] := ∏ x ∈ s, (X - C x)
    h ∣ w.derivative*h.derivative - w*h.derivative.derivative

/-- Hermite reduction for a proper fraction p/h² when h has only simple roots. -/
def H2 : Prop :=
  ∀ h p : ℚ[X], 0 < h.natDegree → p.natDegree < 2*h.natDegree →
    IsCoprime h h.derivative →
    h ∣ p.derivative*h.derivative - p*h.derivative.derivative →
    ∃ a : ℚ[X], a.natDegree < h.natDegree ∧ a.derivative*h-a*h.derivative = p

theorem main : H1 → H2 → type_of% @OMA.S_mo_486998.main := by
  intro configs primitive n hn
  cases n with
  | zero => omega
  | succ m =>
    by_cases hm : m = 0
    · subst m
      refine ⟨X,1,⟨0,1,by simp⟩,one_ne_zero,?_,?_,?_,?_⟩ <;> simp [separable_def, IsCoprime]
    have hpos : 0 < m := Nat.pos_of_ne_zero hm
    obtain ⟨h,s,hmon,hdeg,hs,hcard,hr⟩ := configs m hpos
    let w : ℚ[X] := ∏ x ∈ s, (X - C x)
    change h ∣ w.derivative*h.derivative - w*h.derivative.derivative at hr
    have hwdeg : w.natDegree = 2*m := (natDegree_finsetProd_X_sub_C_eq_card s id).trans hcard
    have hwmon : w.Monic := monic_prod_X_sub_C id s
    have hwsep : w.Separable := (separable_prod_X_sub_C_iff' (f := id)).mpr (by intros; assumption)
    have hhdeg : (h^2).natDegree = 2*m := by rw [natDegree_pow,hdeg]
    have hsmall := IsMonicOfDegree.natDegree_sub_lt (by omega : 2*m ≠ 0)
      (show IsMonicOfDegree w (2*m) from ⟨hwdeg,hwmon⟩)
      (show IsMonicOfDegree (h^2) (2*m) from ⟨hhdeg,hmon.pow 2⟩)
    obtain ⟨b,hb⟩ := hr
    have hproper : h ∣ (w-h^2).derivative*h.derivative-(w-h^2)*h.derivative.derivative := by
      refine ⟨b-2*h.derivative^2+h*h.derivative.derivative, ?_⟩
      simp only [derivative_sub, pow_two, derivative_mul]
      linear_combination hb
    obtain ⟨a,ha,hprim⟩ := primitive h (w-h^2) (by omega) (by omega) hs hproper
    let g := X*h+a
    have hg : g.natDegree = m+1 := by
      have he : (X*h).natDegree = m+1 := by rw [natDegree_X_mul hmon.ne_zero,hdeg]
      exact (natDegree_add_eq_left_of_natDegree_lt (by omega : a.natDegree < (X*h).natDegree)).trans he
    have hw : g.derivative*h-g*h.derivative = w := by
      dsimp [g]
      simp only [derivative_add, derivative_mul, derivative_X]
      linear_combination hprim
    obtain ⟨u,v,huv⟩ := hs
    obtain ⟨i,j,hij⟩ := hwsep
    have hcop : IsCoprime w h := by
      refine ⟨i + v*j*h.derivative.derivative, u*j*w.derivative+v*j*b, ?_⟩
      linear_combination hij + j*w.derivative*huv - v*j*hb
    obtain ⟨c,d,hcd⟩ := hcop
    refine ⟨g,h,⟨-c*h.derivative,c*g.derivative+d,?_⟩,hmon.ne_zero,?_,?_,?_,?_⟩
    · linear_combination hcd + c*hw
    · rw [hg,hdeg]; omega
    · rw [hw,hwdeg]; omega
    · rw [hw]; exact ⟨i,j,hij⟩
    · rw [hw,hwdeg,← hcard]
      exact congrArg Multiset.card (roots_prod_X_sub_C s)

end OMA.R_mo_486998_R1
