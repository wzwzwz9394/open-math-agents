import OMAReductions.R_oeis_a373443_R3_H2_R1_H1_R1
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Reduction oeis-a373443.R3.H2.R1.H1.R1.H2.R1 of step oeis-a373443.R3.H2.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

/-!
# A373443. Reuse each binary modulus across two adjacent intervals

The binary root method is due to ddanila and the multiplier bound to
Ali Romman. This adapts the argument of #368903 and #370144.
Source: https://oeis.org/A373443
Source: https://github.com/ddanila/lefttosolve/blob/8991408e4d560b67ed5bcda6adb63251f7278dcb/problems/a373443/README.md
Source: https://github.com/aliromman/math/blob/b325e32dd14577d5003da8e1ffe3e99246e917a5/conjectures/PracticalPolygons/Practicals.lean#L18-L66

Given B = 2^e, use D = B/32 below 4B² and D = B/16 above it.
For each interior D this joins the two ranges [1024D²,2048D²] and
[2048D²,4096D²]. At the two ends only one side is needed. The residue
y is the least nonnegative representative of k modulo D.

The remaining tasks involve only natural numbers and small factors.
For a row y, one may take j = y + iD. The desired product b*c is then
v - i*(4*y+2*i*D-1). Thus a single table of admissible products works
across both ranges at a given D. The exact endpoints avoid padding.
The interior ranges are separated at D = 2^16, the last modulus for
which the upper quotient bound 4096D fits in 2^28.
-/

namespace OMA.R_oeis_a373443_R3_H2_R1_H1_R1_H2_R1
open OMA.R_oeis_a373443_R3.HexLift

def H1 : Prop :=
  ∀ D y v : ℕ, D = 2^12 → y < D →
    2048*D^2 ≤ y*(2*y-1)+D*v → y*(2*y-1)+D*v ≤ 4096*D^2 →
    ∃ j b c : ℕ, j ≡ y [MOD D] ∧ 0 < b ∧ b ≤ 2*D ∧ 0 < c ∧ c ≤ 2*D*b ∧
      y*(2*y-1)+D*v = j*(2*j-1)+D*(b*c)

def H2 : Prop :=
  ∀ a D y v : ℕ, 13 ≤ a → a ≤ 16 → D = 2^a → y < D →
    1024*D^2 ≤ y*(2*y-1)+D*v → y*(2*y-1)+D*v ≤ 4096*D^2 →
    ∃ j b c : ℕ, j ≡ y [MOD D] ∧ 0 < b ∧ b ≤ 2*D ∧ 0 < c ∧ c ≤ 2*D*b ∧
      y*(2*y-1)+D*v = j*(2*j-1)+D*(b*c)

def H3 : Prop :=
  ∀ a D y v : ℕ, 17 ≤ a → a ≤ 22 → D = 2^a → y < D →
    1024*D^2 ≤ y*(2*y-1)+D*v → y*(2*y-1)+D*v ≤ 4096*D^2 →
    ∃ j b c : ℕ, j ≡ y [MOD D] ∧ 0 < b ∧ b ≤ 2*D ∧ 0 < c ∧ c ≤ 2*D*b ∧
      y*(2*y-1)+D*v = j*(2*j-1)+D*(b*c)

def H4 : Prop :=
  ∀ D y v : ℕ, D = 2^23 → y < D →
    1024*D^2 ≤ y*(2*y-1)+D*v → y*(2*y-1)+D*v ≤ 2048*D^2 →
    ∃ j b c : ℕ, j ≡ y [MOD D] ∧ 0 < b ∧ b ≤ 2*D ∧ 0 < c ∧ c ≤ 2*D*b ∧
      y*(2*y-1)+D*v = j*(2*j-1)+D*(b*c)

lemma no_large_prime {D b c a p : ℕ}
    (bp : 0 < b) (bu : b ≤ 2*D) (cp : 0 < c) (cu : c ≤ 2*D*b)
    (ap : 0 < a) (pp : p.Prime) (pu : 2*D*a < p) (eq : b*c = a*p) : False := by
  have lt : b < p := lt_of_le_of_lt (bu.trans (Nat.le_mul_of_pos_right _ ap)) pu
  have pd : p ∣ b*c := eq.symm ▸ dvd_mul_left p a
  have pc : p ≤ c := Nat.le_of_dvd cp ((pp.dvd_mul.mp pd).resolve_left
    (fun h => lt.not_ge (Nat.le_of_dvd bp h)))
  have ba : b ≤ a := Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left b pc).trans_eq eq) pp.pos
  exact pu.not_ge (pc.trans (cu.trans (Nat.mul_le_mul_left _ ba)))

lemma thin_band {D B s n k t : ℕ}
    (hd : ∃ a : ℕ, D = 2^a) (hb : B = D*s) (hs : 0 < s) (sd : 2*s^2 ≤ D)
    (cert : ∀ y v : ℕ, y < D → n = y*(2*y-1)+D*v →
      ∃ j b c : ℕ, j ≡ y [MOD D] ∧ 0 < b ∧ b ≤ 2*D ∧ 0 < c ∧ c ≤ 2*D*b ∧
        n = j*(2*j-1)+D*(b*c)) (l : 2*D*D ≤ n)
    (kb : k < B) (en : n = k*(2*k-1) + B*(2*t+1)) (tu : t < 2*k+B) :
    ∃ D s : ℕ, (∃ a : ℕ, D = 2^a) ∧ B = D*s ∧ 0 < s ∧ 2*s^2 ≤ D ∧
      ¬ (∀ j : ℕ, j < 2*B → j ≡ k [MOD D] → j*(2*j-1) < n →
        ∃ c p : ℕ, 0 < c ∧ c < 2*s ∧ p.Prime ∧
          2*D*c < p ∧ n = j*(2*j-1)+D*c*p) := by
  refine ⟨D,s,hd,hb,hs,sd,?_⟩
  intro all
  have dp : 0 < D := by obtain ⟨a,rfl⟩ := hd; positivity
  have kn : k*(2*k-1) ≡ n [MOD D] := by
    rw [en, hb]
    have dvd : D ∣ D*s*(2*t+1) := dvd_mul_of_dvd_left (dvd_mul_right D s) _
    simpa using (Nat.ModEq.refl (k*(2*k-1))).add (Nat.modEq_zero_iff_dvd.mpr dvd).symm
  let y := k%D
  have hk : y < D := Nat.mod_lt k dp
  have congr := (hex_congr (Nat.mod_modEq k D)).trans kn
  let a := y*(2*y-1)/D
  have ha : a ≤ 2*D := by
    apply Nat.div_le_of_le_mul
    exact Nat.mul_le_mul (show y ≤ D by omega) (show 2*y-1 ≤ 2*D by omega)

  have l' : 2*D ≤ n/D := (Nat.le_div_iff_mul_le dp).mpr l
  let v := n/D-a
  have nv : n = y*(2*y-1)+D*v := by
    change y*(2*y-1)%D = n%D at congr
    have hm := Nat.mod_add_div (y*(2*y-1)) D
    rw [congr] at hm
    have : D*(n/D) = D*a + D*v := by rw [← mul_add, Nat.add_sub_of_le (ha.trans l')]
    have h := Nat.mod_add_div n D
    rw [this] at h
    unfold a at h
    omega
  obtain ⟨j,b,c,jk,bp,bu,cp,cu,eq⟩ := cert y v hk nv
  have jn : j*(2*j-1) < n := by rw [eq]; exact Nat.lt_add_of_pos_right (by positivity)
  have top : n ≤ (k+B)*(2*(k+B)-1) := by
    rw [en, hex_add k B (by omega)]
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left B (by omega))
  have jb : j < 2*B := by
    by_contra! bad
    have ge : k+B ≤ j := by omega
    exact (jn.trans_le top).not_ge (Nat.mul_le_mul ge (by omega))
  obtain ⟨a,p,ap,-,pp,pu,ep⟩ := all j jb (jk.trans (Nat.mod_modEq k D)) jn
  apply no_large_prime bp bu cp cu ap pp pu
  apply Nat.mul_left_cancel dp
  rw [← mul_assoc D a p]
  exact Nat.add_left_cancel (eq.symm.trans ep)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a373443_R3_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4 e B n k t elo ehi hb lo hi kb en _pr _bt tu
  have rows (a D : ℕ) (ha : 12 ≤ a) (za : a ≤ 23) (hd : D = 2^a)
      (l : 1024*D^2 ≤ n) (u : n ≤ 4096*D^2)
      (first : a = 12 → 2048*D^2 ≤ n) (last : a = 23 → n ≤ 2048*D^2)
      (y v : ℕ) (hy : y < D) (eq : n = y*(2*y-1)+D*v) :
      ∃ j b c : ℕ, j ≡ y [MOD D] ∧ 0 < b ∧ b ≤ 2*D ∧ 0 < c ∧ c ≤ 2*D*b ∧
        n = j*(2*j-1)+D*(b*c) := by
    rw [eq] at l u first last ⊢
    by_cases f : a = 12
    · exact h1 D y v (by rwa [f] at hd) hy (first f) u
    by_cases z : a = 23
    · exact h4 D y v (by rwa [z] at hd) hy l (last z)
    by_cases m : a ≤ 16
    · exact h2 a D y v (by omega) m hd hy l u
    · exact h3 a D y v (by omega) (by omega) hd hy l u
  by_cases small : n ≤ 4*B^2
  · let D := 2^(e-5)
    have splitB : B = D*32 := by
      unfold D
      rw [hb, show (32:ℕ) = 2^5 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
    have sd : 2*32^2 ≤ D :=
      (show 2*32^2 ≤ (2:ℕ)^12 by decide).trans
        (Nat.pow_le_pow_right (by decide) (show 12 ≤ e-5 by omega))
    have l : 2048*D^2 ≤ n := le_trans (le_of_eq (show 2048*D^2 = 2*B^2 by rw [splitB]; ring)) lo
    have u : n ≤ 4096*D^2 := small.trans_eq (by rw [splitB]; ring)
    exact thin_band (D := D) (s := 32) ⟨e-5,rfl⟩ splitB (by decide) sd
      (rows (e-5) D (by omega) (by omega) rfl (by omega) u (fun _ => l) (by omega))
      (by rw [mul_assoc, ← sq]; omega) kb en tu
  · let D := 2^(e-4)
    have splitB : B = D*16 := by
      unfold D
      rw [hb, show (16:ℕ) = 2^4 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
    have sd : 2*16^2 ≤ D :=
      (show 2*16^2 ≤ (2:ℕ)^13 by decide).trans
        (Nat.pow_le_pow_right (by decide) (show 13 ≤ e-4 by omega))
    have l : 1024*D^2 ≤ n :=
      le_trans (le_of_eq (show 1024*D^2 = 4*B^2 by rw [splitB]; ring)) (lt_of_not_ge small).le
    have u : n ≤ 2048*D^2 := hi.le.trans_eq (by rw [splitB]; ring)
    exact thin_band (D := D) (s := 16) ⟨e-4,rfl⟩ splitB (by decide) sd
      (rows (e-4) D (by omega) (by omega) rfl l (by omega) (by omega) (fun _ => u))
      (by rw [mul_assoc, ← sq]; omega) kb en tu

end OMA.R_oeis_a373443_R3_H2_R1_H1_R1_H2_R1
