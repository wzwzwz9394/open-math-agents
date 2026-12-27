import OMAStatements.S_wp_uniqueness_conjecture_for_markov_numbers

/-!
# A short norm equation with a projection constraint

Polarize 3cxy-x²-y² at two points (a,b) and (u,v).
The mixed value K and determinant D satisfy a norm equation,
with D² at most c³ by normalization. The norm equation alone
has spurious solutions: c=5, D=3, K=67 is one.

H1 concerns solutions with c dividing D, without a projection test.
H2 concerns the rest, imposing an integral projection strictly
between zero and a. Neither test assumes a second Markov triple.
Both tests are open here. The projection recovers a hypothetical
smaller first coordinate. Equal first coordinates force equal
second coordinates by the sector bounds.

Credit: @TheBeems
-/

namespace OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R2

private lemma sqMono {x y : ℤ} (hx : 0 ≤ x) (h : x ≤ y) : x^2 ≤ y^2 := by
  simpa only [pow_two] using mul_le_mul h h hx (hx.trans h)

private lemma small {a b c : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (eq : a^2 + b^2 + c^2 = 3*a*b*c) : a^2 ≤ c := by
  have hc := ha.trans_le (hab.trans hbc)
  have h1 := sqMono ha.le (hab.trans hbc)
  have h2 := sqMono (ha.le.trans hab) hbc
  have h3 : a*b*c ≤ c*c := by linarith only [eq, h1, h2]
  have h4 : a*b ≤ c := by
    by_contra! h
    exact (mul_lt_mul_of_pos_right h hc).not_ge h3
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left hab ha.le).trans h4

private lemma detBound {a b c u v : ℤ}
    (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (eq : a^2+b^2+c^2 = 3*a*b*c)
    (hu : 0 < u) (huv : u ≤ v) (hvc : v ≤ c) (eq' : u^2+v^2+c^2 = 3*u*v*c) :
    (a*v-u*b)^2 ≤ c^3 := by
  have hb := ha.le.trans hab
  have hv := hu.le.trans huv
  have hc := hb.trans hbc
  by_cases h : u*b ≤ a*v
  · calc
      _ ≤ (a*v)^2 := sqMono (sub_nonneg.mpr h) (sub_le_self _ (mul_nonneg hu.le hb))
      _ = a^2*v^2 := by ring
      _ ≤ c*c^2 := mul_le_mul (small ha hab hbc eq) (sqMono hv hvc) (sq_nonneg v) hc
      _ = _ := by ring
  · calc
      _ = (u*b-a*v)^2 := by ring
      _ ≤ (u*b)^2 := sqMono (sub_nonneg.mpr (le_of_not_ge h))
        (sub_le_self _ (mul_nonneg ha.le hv))
      _ = u^2*b^2 := by ring
      _ ≤ c*c^2 := mul_le_mul (small hu huv hvc eq') (sqMono hb hbc) (sq_nonneg b) hc
      _ = _ := by ring


/-- Exclude nonzero short determinants divisible by the largest coordinate. -/
def H1 : Prop :=
  ∀ a b c D K : ℤ, 0 < a → a ≤ b → b ≤ c →
    a^2+b^2+c^2 = 3*a*b*c → 2 ≤ c → D^2 ≤ c^3 →
    K^2 - (9*c^2-4)*D^2 = 4*c^4 → c ∣ D → D = 0

/-- Exclude the complementary determinants by the first projection. -/
def H2 : Prop :=
  ∀ a b c D K : ℤ, 0 < a → a ≤ b → b ≤ c →
    a^2+b^2+c^2 = 3*a*b*c → 2 ≤ c → D^2 ≤ c^3 →
    K^2 - (9*c^2-4)*D^2 = 4*c^4 → ¬ c ∣ D →
    0 < a*K+(2*b-3*c*a)*D → a*K+(2*b-3*c*a)*D < 2*c^2*a →
    ¬ (2*c^2 ∣ a*K+(2*b-3*c*a)*D)

theorem main : H1 → H2 → type_of% @OMA.S_wp_uniqueness_conjecture_for_markov_numbers.main := by
  intro h1 h2
  have noDrop : ∀ a b c u v : ℤ, 0 < a → a ≤ b → b ≤ c →
      a^2+b^2+c^2 = 3*a*b*c → 0 < u → u ≤ v → v ≤ c →
      u^2+v^2+c^2 = 3*u*v*c → u < a → False := by
    intro a b c u v ha hab hbc eq hu huv hvc eq' lt
    have hc : 2 ≤ c := by omega
    have pos : 0 < c := by omega
    let K := 3*c*(a*v+u*b)-2*a*u-2*b*v
    let D := a*v-u*b
    have f : 3*c*a*b-a^2-b^2 = c^2 := by linarith only [eq]
    have g : 3*c*u*v-u^2-v^2 = c^2 := by linarith only [eq']
    have norm : K^2 - (9*c^2-4)*D^2 = 4*c^4 := by
      calc
        _ = 4*(3*c*a*b-a^2-b^2)*(3*c*u*v-u^2-v^2) := by dsimp only [K,D]; ring
        _ = _ := by rw [f,g]; ring
    have proj : a*K+(2*b-3*c*a)*D = 2*c^2*u := by
      calc
        _ = 2*(3*c*a*b-a^2-b^2)*u := by dsimp only [K,D]; ring
        _ = _ := by rw [f]
    have xpos : 0 < a*K+(2*b-3*c*a)*D := by rw [proj]; positivity
    have xlt : a*K+(2*b-3*c*a)*D < 2*c^2*a := by
      rw [proj]
      exact mul_lt_mul_of_pos_left lt (by positivity)
    have bd : D^2 ≤ c^3 := detBound ha hab hbc eq hu huv hvc eq'
    by_cases dv : c ∣ D
    · have dz := h1 a b c D K ha hab hbc eq hc bd norm dv
      have hs : K^2 = 4*c^4 := by simpa [dz] using norm
      have hx : 0 < a*K := by simpa [dz] using xpos
      have hy : a*K < 2*c^2*a := by simpa [dz] using xlt
      have hsquare : (a*K)^2 = (2*c^2*a)^2 := by rw [mul_pow,hs]; ring
      have hp : 0 < 2*c^2*a + a*K := by linarith only [hx,hy]
      nlinarith only [hsquare, mul_pos (sub_pos.mpr hy) hp]
    · exact h2 a b c D K ha hab hbc eq hc bd norm dv xpos xlt ⟨u,proj⟩
  intro a b c u v p q
  obtain ⟨ha,hab,hbc,eq⟩ := p
  obtain ⟨hu,huv,hvc,eq'⟩ := q
  zify at ha hab hbc eq hu huv hvc eq'
  have h := noDrop a b c u v ha hab hbc eq hu huv hvc eq'
  have k := noDrop u v c a b hu huv hvc eq' ha hab hbc eq
  have same : a = u := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with lt | gt
    · exact k (by exact_mod_cast lt)
    · exact h (by exact_mod_cast gt)
  subst u
  refine ⟨rfl, ?_⟩
  have factor : ((b : ℤ)-v)*((b : ℤ)+v-3*(a : ℤ)*c) = 0 := by linarith only [eq,eq']
  have big : (b : ℤ)+v < 3*(a : ℤ)*c := by
    have hmin : 1 ≤ (a : ℤ) := by omega
    have hc : 0 ≤ (c : ℤ) := by omega
    nlinarith only [mul_le_mul_of_nonneg_right hmin hc, hbc, hvc, ha, hab]
  rcases mul_eq_zero.mp factor with hzero | hzero <;> omega

end OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R2
