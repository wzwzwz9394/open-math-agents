import OMAReductions.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1_H3_R1

-- Credit: @ArneDeutsch
/-!
# Incompatibility of the integer counts

The inequalities use boundary estimates on three induced regions.
The proof cuts the count into four cases. Each contradiction is a sum
of scaled inequalities checked over the natural numbers.

Part of our proof of the cubic case of Conjecture 1.1 in
https://arxiv.org/abs/2504.12095. The local matching arguments use
adaptations of @bigdegenenergy's regular bipartite matching lemmas.
-/

-- Bounds9
namespace Alpine
open SimpleGraph Finset Classical
def slack9 (i : ℕ) := ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 3, 4, 4, 5, 5, 6, 7, 8, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21, 22, 24, 26, 27, 29, 32, 33, 35, 38, 40, 43, 46, 49, 52, 55, 58, 62, 66, 71, 77] : List ℕ)[i]?.getD 0
def room9 (m c : ℕ) := ∀ i ≤ 59, c ≤ i → m+2 ≤ c+slack9 i
end Alpine

-- TenLayout
namespace Alpine
structure RoomsTen (k p f r x m j z a u i e : ℕ) : Prop where
  aug : ∃ n b, n+r+x+i = u+4*p+2*k ∧ b+r ≤ 2*k+f+e ∧ room9 n b
  crop : ∃ n b, b+r ≤ p+f+e ∧ (k = 11 →
    b+x ≤ p+f+r+e ∧ b+x+2*p ≤ p+f+3*r+e+m ∧ b+2*p+r ≤ p+f+e+m+x) ∧
    b+u+3*p+2*r ≤ p+f+e+n+x+i ∧ room9 n b
  tail : ∃ n b, n+j+z = u+a ∧ b+4*p+j+z+a ≤ 2*m+f+e+x+3*i ∧
    (n = 0 ∨ room9 n b) ∧ (16 ≤ n ∨ n = 0 ∨ n+2 ≤ b)
structure LayoutTen (k p f r x m j z a w u i e : ℕ) : Prop where
  one : x ≤ p
  out : x+z ≤ e
  debit : 4*p+z ≤ f+x+m+3*i+e
  both : 2*j ≤ m
  few : j+2*i ≤ p
  ja : a ≤ j
  za : a ≤ z
  overlap : 2*j+z ≤ m+a
  four : 2*m ≤ 2*j+z+a+3*w
  fifth : 12*p+4*m+2*z+2*w ≤ 3*f+3*x+4*j+4*a+5*u+9*i+3*e
  single : 4*p+2*j+z+2*w ≤ f+x+2*a+2*u+3*i+e
  color : 4*p+2*z+6*w ≤ f+x+3*u+3*i+e
  space : m+w ≤ j+u
  high : 3*p+r+u ≤ 164+x+i
  first : f+1 ≤ p
  far : f+3 ≤ 2*k
  cap : 2*r ≤ p
  roots : p ≤ r+k
  cost : p+f+3 ≤ r+3*k
  strict : r+e+1 ≤ p+f
  active : e+4 ≤ r+2*k
  special : j ≤ a+w
  rooms : RoomsTen k p f r x m j z a u i e
end Alpine

-- TenSolve10Special
namespace Alpine
set_option maxHeartbeats 6000000 in
theorem solve10special {p f r x m j z a w u i e : ℕ}
    (h2 : 0 ≤ r)
    (h6 : 0 ≤ z)
    (h7 : 0 ≤ a)
    (h13 : f ≤ 17)
    (h15 : p ≤ r+10)
    (h19 : 4*p+z ≤ f+x+m+3*i+e)
    (h23 : j+2*i ≤ p)
    (h24 : a ≤ j)
    (h25 : a ≤ z)
    (h27 : 2*m ≤ 2*j+z+a+3*w)
    (h28 : 4*p+2*z+6*w ≤ f+x+3*u+3*i+e)
    (h30 : 4*p+z ≤ f+x+m+3*i+e)
    (h33 : r+e+1 ≤ p+f)
    (h34 : e ≤ r+16)
    (h35 : j ≤ a+w)
    (h36 : i ≤ 2)
    (h37 : f+3 ≤ p)
    (h38 : x ≤ 2)
    (d23 : r+19 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+18)
    (d26 : r+22 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+22)
    (d27 : r+23 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+24)
    (d28 : r+24 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+25)
    (d29 : r+25 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+27)
    (d30 : r+26 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+30)
    (d32 : r+28 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+33)
    (d35 : r+31 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+41)
    (d38 : r+34 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+50)
    (d63 : r+34 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+11)
    (d90 : a+u ≤ j+z ∨ j+z+16 ≤ a+u ∨ 4*p+2*a+u+2 ≤ f+x+2*m+3*i+e)
    : False := by
  rcases d63 with h39|h39
  · rcases d38 with h40|h40
    · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h40)); clear * - zz; omega
    · rcases d35 with h41|h41
      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 10 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 10 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 38 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 68 h37) (Nat.mul_le_mul_left 20 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h40) (Nat.mul_le_mul_left 38 h41))))); clear * - zz; omega
      · rcases d32 with h42|h42
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 10 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 8 h30) (Nat.mul_le_mul_left 10 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 38 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 68 h37) (Nat.mul_le_mul_left 20 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 9 h41) (Nat.mul_le_mul_left 38 h42))))); clear * - zz; omega
        · rcases d90 with h43|h43|h43
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h28) (Nat.add_le_add (Nat.mul_le_mul_left 16 h30) (Nat.mul_le_mul_left 11 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h34) (Nat.add_le_add (Nat.mul_le_mul_left 12 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 44 h37) (Nat.mul_le_mul_left 22 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h39) (Nat.mul_le_mul_left 18 h43))))); clear * - zz; omega
          · rcases d30 with h44|h44
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 42 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 7 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 24 h44))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 30 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 12 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 7 h44))))); clear * - zz; omega
          · rcases d30 with h44|h44
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 40 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 5 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 22 h44))))); clear * - zz; omega
            · rcases d29 with h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 40 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 4 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h44) (Nat.mul_le_mul_left 22 h45))))); clear * - zz; omega
              · rcases d28 with h46|h46
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 40 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 4 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h45) (Nat.mul_le_mul_left 22 h46))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 17 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 29 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 11 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h46))))); clear * - zz; omega
  · rcases d90 with h40|h40|h40
    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h2) (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 11 h23))) (Nat.add_le_add h25 (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 11 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 22 h37) (Nat.add_le_add (Nat.mul_le_mul_left 11 h38) (Nat.mul_le_mul_left 9 h40))))); clear * - zz; omega
    · rcases d29 with h41|h41
      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 2 h15) (Nat.mul_le_mul_left 4 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 36 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 7 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h40) (Nat.mul_le_mul_left 24 h41))))); clear * - zz; omega
      · rcases d26 with h42|h42
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h2) (Nat.mul_le_mul_left 3 h6)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h24) (Nat.add_le_add (Nat.mul_le_mul_left 4 h33) (Nat.mul_le_mul_left 3 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 3 h38)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h40) (Nat.add_le_add (Nat.mul_le_mul_left 3 h41) h42)))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.mul_le_mul_left 2 h6)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h24) (Nat.add_le_add (Nat.mul_le_mul_left 2 h33) (Nat.mul_le_mul_left 2 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 2 h38)) (Nat.add_le_add h39 (Nat.add_le_add (Nat.mul_le_mul_left 2 h40) h42)))); clear * - zz; omega
    · rcases d29 with h41|h41
      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add h33 (Nat.mul_le_mul_left 33 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 35 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 5 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h40) (Nat.mul_le_mul_left 22 h41))))); clear * - zz; omega
      · rcases d26 with h42|h42
        · rcases d28 with h43|h43
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 40 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 4 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 22 h43))))); clear * - zz; omega
          · rcases d27 with h44|h44
            · rcases (show z ≤ 2 ∨ 3 ≤ z by clear * - z; omega) with h45|h45
              · rcases (show m ≤ 13 ∨ 14 ≤ m by clear * - m; omega) with h46|h46
                · rcases (show z ≤ 1 ∨ 2 ≤ z by clear * - z; omega) with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h2) (Nat.add_le_add (Nat.mul_le_mul_left 18 h25) (Nat.mul_le_mul_left 18 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h28) (Nat.add_le_add (Nat.mul_le_mul_left 80 h33) (Nat.mul_le_mul_left 36 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 126 h36) (Nat.add_le_add (Nat.mul_le_mul_left 160 h37) (Nat.mul_le_mul_left 60 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h40) (Nat.mul_le_mul_left 27 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 20 h44) (Nat.mul_le_mul_left 6 h47))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h2) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 15 h28))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h33) (Nat.add_le_add (Nat.mul_le_mul_left 36 h35) (Nat.mul_le_mul_left 144 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 160 h37) (Nat.add_le_add (Nat.mul_le_mul_left 60 h38) (Nat.mul_le_mul_left 27 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h43) (Nat.mul_le_mul_left 20 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h46) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h2) (Nat.add_le_add (Nat.mul_le_mul_left 45 h23) (Nat.mul_le_mul_left 36 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h27) (Nat.add_le_add (Nat.mul_le_mul_left 15 h28) (Nat.mul_le_mul_left 65 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h35) (Nat.add_le_add (Nat.mul_le_mul_left 130 h37) (Nat.mul_le_mul_left 60 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h43) (Nat.mul_le_mul_left 5 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h45) (Nat.mul_le_mul_left 54 h46))))); clear * - zz; omega
              · rcases (show w ≤ 3 ∨ 4 ≤ w by clear * - w; omega) with h46|h46
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 14 h33) (Nat.mul_le_mul_left 6 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h36) (Nat.add_le_add (Nat.mul_le_mul_left 28 h37) (Nat.mul_le_mul_left 12 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h40) (Nat.mul_le_mul_left 3 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h44) (Nat.mul_le_mul_left 6 h46))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h2) (Nat.mul_le_mul_left 3 h28)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 18 h36) (Nat.mul_le_mul_left 32 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h38) (Nat.mul_le_mul_left 9 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h44) (Nat.add_le_add (Nat.mul_le_mul_left 6 h45) (Nat.mul_le_mul_left 18 h46))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 9 h28) (Nat.mul_le_mul_left 46 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 66 h36) (Nat.mul_le_mul_left 92 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 12 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h42) (Nat.mul_le_mul_left 15 h44))))); clear * - zz; omega
        · rcases d23 with h43|h43
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 9 h28) (Nat.mul_le_mul_left 46 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 66 h36) (Nat.mul_le_mul_left 92 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 12 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h42) (Nat.mul_le_mul_left 10 h43))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.mul_le_mul_left 2 h7)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h33) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.mul_le_mul_left 8 h37))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h38) (Nat.add_le_add (Nat.mul_le_mul_left 2 h40) h43)))); clear * - zz; omega
end Alpine

-- TenBridge10Special
namespace Alpine
set_option maxHeartbeats 3200000 in
theorem close10Special {p f r x m j z a w u i e : ℕ} (h : LayoutTen 10 p f r x m j z a w u i e)
    (h36 : i ≤ 2)
    (h37 : f+3 ≤ p)
    (h38 : x ≤ 2)
    : False := by
  obtain ⟨ox,ex,db,bo,fe,ja,za,ov,fo,fi,si,co,sp,hi,fr,fa,ca,ro,ct,st,ac,spec,au,cr,ta⟩ := h
  apply solve10special (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (i:=i) (e:=e)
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
    by_cases small : b ≤ 38
    · have h := rho 38 (by decide) small
      rw [show slack9 38 = 20 by decide] at h
      omega
    omega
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
    by_cases small : b ≤ 47
    · have h := rho 47 (by decide) small
      rw [show slack9 47 = 35 by decide] at h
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
    by_cases small : b ≤ 53
    · have h := rho 53 (by decide) small
      rw [show slack9 53 = 52 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 33
    · have h := rho 33 (by decide) small
      rw [show slack9 33 = 13 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    omega
end Alpine

-- TenSolve10Flank
namespace Alpine
set_option maxHeartbeats 6000000 in
theorem solve10flank {p f r x m j z a w u i e : ℕ}
    (h2 : 0 ≤ r)
    (h6 : 0 ≤ z)
    (h12 : f+1 ≤ p)
    (h13 : f ≤ 17)
    (h15 : p ≤ r+10)
    (h19 : 4*p+z ≤ f+x+m+3*i+e)
    (h22 : 2*j ≤ m)
    (h23 : j+2*i ≤ p)
    (h24 : a ≤ j)
    (h25 : a ≤ z)
    (h27 : 2*m ≤ 2*j+z+a+3*w)
    (h28 : 4*p+2*z+6*w ≤ f+x+3*u+3*i+e)
    (h29 : m+w ≤ j+u)
    (h30 : 4*p+z ≤ f+x+m+3*i+e)
    (h33 : r+e+1 ≤ p+f)
    (h34 : e ≤ r+16)
    (h35 : j ≤ a+w)
    (h36 : i ≤ 0)
    (h37 : x ≤ 6)
    (h38 : x ≤ r+3)
    (d0 : f+2 ≤ p ∨ x ≤ 0)
    (d1 : f+3 ≤ p ∨ x ≤ 2)
    (d2 : f+3 ≤ p ∨ x ≤ r+1)
    (d29 : r+22 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+22)
    (d30 : r+23 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+24)
    (d31 : r+24 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+25)
    (d32 : r+25 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+27)
    (d33 : r+26 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+30)
    (d34 : r+27 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+31)
    (d35 : r+28 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+33)
    (d36 : r+29 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+36)
    (d37 : r+30 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+38)
    (d38 : r+31 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+41)
    (d39 : r+32 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+44)
    (d40 : r+33 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+47)
    (d41 : r+34 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+50)
    (d42 : r+35 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+53)
    (d43 : r+36 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+56)
    (d44 : r+37 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+60)
    (d45 : r+38 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+64)
    (d48 : r+16 ≤ p+f+e ∨ 2*p+2*r+u+2 ≤ f+x+i+e)
    (d52 : r+20 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e)
    (d55 : r+23 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+2)
    (d57 : r+25 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+3)
    (d61 : r+29 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+6)
    (d67 : r+35 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+12)
    (d70 : r+38 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+16)
    (d72 : r+40 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+19)
    (d76 : r+44 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+25)
    (d93 : a+u ≤ j+z ∨ j+z+16 ≤ a+u ∨ 4*p+2*a+u+2 ≤ f+x+2*m+3*i+e)
    : False := by
  rcases d48 with h39|h39
  · rcases d55 with h40|h40
    · rcases d61 with h41|h41
      · rcases d67 with h42|h42
        · rcases d93 with h43|h43|h43
          · rcases d2 with h44|h44
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 11 h23)) (Nat.add_le_add h25 (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 11 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h43) (Nat.mul_le_mul_left 22 h44))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h12) (Nat.mul_le_mul_left 8 h19)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add h25 (Nat.mul_le_mul_left 4 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.mul_le_mul_left 6 h35))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h36) (Nat.add_le_add (Nat.mul_le_mul_left 9 h43) (Nat.mul_le_mul_left 11 h44))))); clear * - zz; omega
          · rcases d76 with h44|h44
            · rcases d38 with h45|h45
              · rcases d43 with h46|h46
                · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h46)); clear * - zz; omega
                · rcases d42 with h47|h47
                  · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h47)); clear * - zz; omega
                  · rcases d41 with h48|h48
                    · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h48)); clear * - zz; omega
                    · rcases d40 with h49|h49
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 77 h12) (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 11 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 44 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h37) (Nat.mul_le_mul_left 2 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h48) (Nat.mul_le_mul_left 44 h49))))); clear * - zz; omega
                      · rcases d1 with h50|h50
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.mul_le_mul_left 55 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 44 h36) (Nat.mul_le_mul_left 22 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h43) (Nat.mul_le_mul_left 44 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h49) (Nat.mul_le_mul_left 77 h50))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 77 h12) (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 11 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 44 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h43) (Nat.mul_le_mul_left 44 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h49) (Nat.mul_le_mul_left 22 h50))))); clear * - zz; omega
              · rcases d1 with h46|h46
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add h28 (Nat.add_le_add (Nat.mul_le_mul_left 4 h30) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h45) (Nat.mul_le_mul_left 30 h46))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h12) (Nat.mul_le_mul_left 4 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h45) (Nat.mul_le_mul_left 12 h46))))); clear * - zz; omega
            · rcases d72 with h45|h45
              · rcases d36 with h46|h46
                · rcases d1 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 2 h15) (Nat.mul_le_mul_left 4 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 7 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h46) (Nat.mul_le_mul_left 36 h47))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 36 h12) (Nat.mul_le_mul_left 2 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)))) (Nat.add_le_add (Nat.add_le_add h28 (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 7 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h46) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
                · rcases d1 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add h28 (Nat.add_le_add (Nat.mul_le_mul_left 4 h30) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 12 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h46) (Nat.mul_le_mul_left 30 h47))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h12) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 4 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 12 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h46) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
              · rcases d70 with h46|h46
                · rcases d1 with h47|h47
                  · rcases d35 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 2 h15) (Nat.mul_le_mul_left 4 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 7 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h47) (Nat.mul_le_mul_left 24 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 12 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 6 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h47) (Nat.mul_le_mul_left 7 h48))))); clear * - zz; omega
                  · rcases d36 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 36 h12) (Nat.mul_le_mul_left 2 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)))) (Nat.add_le_add (Nat.add_le_add h28 (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 7 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 24 h48))))); clear * - zz; omega
                    · rcases d35 with h49|h49
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 42 h12) (Nat.mul_le_mul_left 4 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.add_le_add (Nat.mul_le_mul_left 30 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 12 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h48) (Nat.mul_le_mul_left 24 h49))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h12) (Nat.mul_le_mul_left 4 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 7 h49))))); clear * - zz; omega
                · rcases d1 with h47|h47
                  · rcases d34 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 34 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 2 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 7 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 34 h47) (Nat.mul_le_mul_left 22 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 12 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 4 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 30 h47) (Nat.mul_le_mul_left 7 h48))))); clear * - zz; omega
                  · rcases d34 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 36 h12) (Nat.mul_le_mul_left 2 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)))) (Nat.add_le_add (Nat.add_le_add h28 (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 7 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 24 h48))))); clear * - zz; omega
                    · rcases d0 with h49|h49
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 12 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h48) (Nat.mul_le_mul_left 30 h49))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 30 h12) (Nat.mul_le_mul_left 4 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 4 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h48) (Nat.mul_le_mul_left 12 h49))))); clear * - zz; omega
          · rcases d72 with h44|h44
            · rcases d37 with h45|h45
              · rcases d40 with h46|h46
                · rcases d1 with h47|h47
                  · rcases d45 with h48|h48
                    · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h48)); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 22 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 40 h47) (Nat.mul_le_mul_left 5 h48))))); clear * - zz; omega
                  · rcases d44 with h48|h48
                    · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h48)); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 22 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h47) (Nat.mul_le_mul_left 5 h48))))); clear * - zz; omega
                · rcases d39 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h37) (Nat.mul_le_mul_left 4 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h46) (Nat.mul_le_mul_left 22 h47))))); clear * - zz; omega
                  · rcases d1 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 22 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h47) (Nat.mul_le_mul_left 40 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 22 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
              · rcases d36 with h46|h46
                · rcases d1 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h46) (Nat.mul_le_mul_left 40 h47))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h46) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
                · rcases d35 with h47|h47
                  · rcases d1 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h47) (Nat.mul_le_mul_left 40 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                  · rcases d1 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 17 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 11 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h47) (Nat.mul_le_mul_left 29 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 11 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
            · rcases d70 with h45|h45
              · rcases d36 with h46|h46
                · rcases d1 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add h33 (Nat.mul_le_mul_left 33 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h46) (Nat.mul_le_mul_left 35 h47))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h46) (Nat.mul_le_mul_left 12 h47))))); clear * - zz; omega
                · rcases d35 with h47|h47
                  · rcases d1 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h47) (Nat.mul_le_mul_left 40 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                  · rcases d34 with h48|h48
                    · rcases d1 with h49|h49
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h48) (Nat.mul_le_mul_left 40 h49))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h48) (Nat.mul_le_mul_left 12 h49))))); clear * - zz; omega
                    · rcases d2 with h49|h49
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h33) (Nat.mul_le_mul_left 5 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h48) (Nat.mul_le_mul_left 29 h49))))); clear * - zz; omega
                      · rcases d1 with h50|h50
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h33) (Nat.mul_le_mul_left 5 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 4 h43))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h45) (Nat.mul_le_mul_left 5 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h49) (Nat.mul_le_mul_left 29 h50))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 11 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h48) (Nat.mul_le_mul_left 12 h50))))); clear * - zz; omega
              · rcases d1 with h46|h46
                · rcases d34 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add h33 (Nat.mul_le_mul_left 33 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 35 h46) (Nat.mul_le_mul_left 22 h47))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 12 h33) (Nat.mul_le_mul_left 5 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h42) (Nat.mul_le_mul_left 4 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 29 h46) (Nat.mul_le_mul_left 5 h47))))); clear * - zz; omega
                · rcases d34 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h46) (Nat.mul_le_mul_left 22 h47))))); clear * - zz; omega
                  · rcases d33 with h48|h48
                    · rcases d0 with h49|h49
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 4 h43))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h46) (Nat.mul_le_mul_left 5 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h48) (Nat.mul_le_mul_left 40 h49))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 5 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h48) (Nat.mul_le_mul_left 12 h49))))); clear * - zz; omega
                    · rcases d0 with h49|h49
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 17 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 11 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h48) (Nat.mul_le_mul_left 29 h49))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h42) (Nat.mul_le_mul_left 4 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h48) (Nat.mul_le_mul_left 12 h49))))); clear * - zz; omega
        · rcases d31 with h43|h43
          · rcases d1 with h44|h44
            · rcases d93 with h45|h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 11 h23)) (Nat.add_le_add h25 (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 11 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h44) (Nat.mul_le_mul_left 9 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 5 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 19 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 h42) (Nat.mul_le_mul_left 12 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 29 h44) (Nat.mul_le_mul_left 4 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.mul_le_mul_left 15 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h42) (Nat.mul_le_mul_left 10 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 29 h44) (Nat.mul_le_mul_left 4 h45))))); clear * - zz; omega
            · rcases d93 with h45|h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h2) (Nat.add_le_add (Nat.mul_le_mul_left 22 h12) (Nat.mul_le_mul_left 8 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add h25 (Nat.mul_le_mul_left 4 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.mul_le_mul_left 6 h35))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h36) (Nat.add_le_add (Nat.mul_le_mul_left 11 h44) (Nat.mul_le_mul_left 9 h45))))); clear * - zz; omega
              · rcases d33 with h46|h46
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 36 h12) (Nat.mul_le_mul_left 2 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h30) (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 7 h42) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) (Nat.mul_le_mul_left 24 h46))))); clear * - zz; omega
                · rcases d32 with h47|h47
                  · rcases d0 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h44))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) (Nat.mul_le_mul_left 7 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h47) (Nat.mul_le_mul_left 42 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 36 h12) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 4 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) h46) (Nat.add_le_add (Nat.mul_le_mul_left 24 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                  · rcases d0 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.add_le_add (Nat.mul_le_mul_left 4 h19) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 6 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 30 h34) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 24 h43))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 4 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h47) (Nat.mul_le_mul_left 42 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h2) (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.mul_le_mul_left 32 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h30) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.mul_le_mul_left 4 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 7 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
              · rcases d33 with h46|h46
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h42) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) (Nat.mul_le_mul_left 22 h46))))); clear * - zz; omega
                · rcases d32 with h47|h47
                  · rcases d0 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h44))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) (Nat.mul_le_mul_left 5 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h47) (Nat.mul_le_mul_left 40 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 35 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h34) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h42) (Nat.mul_le_mul_left 4 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h47) (Nat.mul_le_mul_left 12 h48))))); clear * - zz; omega
                  · rcases d0 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.mul_le_mul_left 28 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 22 h43))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 4 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h47) (Nat.mul_le_mul_left 40 h48))))); clear * - zz; omega
                    · rcases (show a ≤ 5 ∨ 6 ≤ a by clear * - a; omega) with h49|h49
                      · rcases (show m ≤ 19 ∨ 20 ≤ m by clear * - m; omega) with h50|h50
                        · rcases (show z ≤ 4 ∨ 5 ≤ z by clear * - z; omega) with h51|h51
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h2) (Nat.add_le_add (Nat.mul_le_mul_left 160 h12) (Nat.mul_le_mul_left 18 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.add_le_add (Nat.mul_le_mul_left 15 h28) (Nat.mul_le_mul_left 80 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h35) (Nat.add_le_add (Nat.mul_le_mul_left 126 h36) (Nat.mul_le_mul_left 20 h43))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h45) (Nat.mul_le_mul_left 27 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h48) (Nat.mul_le_mul_left 6 h51))))); clear * - zz; omega
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h2) (Nat.add_le_add (Nat.mul_le_mul_left 160 h12) (Nat.mul_le_mul_left 18 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h28) (Nat.add_le_add (Nat.mul_le_mul_left 80 h33) (Nat.mul_le_mul_left 36 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 144 h36) (Nat.add_le_add (Nat.mul_le_mul_left 20 h43) (Nat.mul_le_mul_left 27 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h47) (Nat.mul_le_mul_left 60 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h50) (Nat.mul_le_mul_left 12 h51))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h2) (Nat.add_le_add (Nat.mul_le_mul_left 130 h12) (Nat.mul_le_mul_left 45 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h25) (Nat.add_le_add (Nat.mul_le_mul_left 27 h27) (Nat.mul_le_mul_left 15 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 65 h33) (Nat.add_le_add (Nat.mul_le_mul_left 9 h35) (Nat.mul_le_mul_left 5 h43))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h47) (Nat.mul_le_mul_left 60 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h49) (Nat.mul_le_mul_left 54 h50))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.mul_le_mul_left 8 h12)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h33) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.mul_le_mul_left 2 h45))) (Nat.add_le_add h47 (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 2 h49))))); clear * - zz; omega
          · rcases d93 with h44|h44|h44
            · rcases d1 with h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 11 h23)) (Nat.add_le_add h25 (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 11 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h44) (Nat.mul_le_mul_left 22 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h2) (Nat.add_le_add (Nat.mul_le_mul_left 22 h12) (Nat.mul_le_mul_left 8 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add h25 (Nat.mul_le_mul_left 4 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.mul_le_mul_left 6 h35))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h36) (Nat.add_le_add (Nat.mul_le_mul_left 9 h44) (Nat.mul_le_mul_left 11 h45))))); clear * - zz; omega
            · rcases d2 with h45|h45
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h2) (Nat.add_le_add (Nat.mul_le_mul_left 2 h6) (Nat.mul_le_mul_left 4 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) h28))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h33) (Nat.add_le_add (Nat.mul_le_mul_left 22 h36) (Nat.mul_le_mul_left 12 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h41) (Nat.mul_le_mul_left 7 h43)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h44) (Nat.mul_le_mul_left 30 h45))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h2) (Nat.mul_le_mul_left 4 h6)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h24) (Nat.mul_le_mul_left 5 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h36) h41) (Nat.add_le_add (Nat.mul_le_mul_left 4 h43) (Nat.add_le_add (Nat.mul_le_mul_left 4 h44) (Nat.mul_le_mul_left 4 h45))))); clear * - zz; omega
            · rcases d29 with h45|h45
              · rcases d30 with h46|h46
                · rcases d2 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 9 h28) (Nat.mul_le_mul_left 46 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 66 h36) (Nat.mul_le_mul_left 36 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h43) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h46) (Nat.mul_le_mul_left 92 h47))))); clear * - zz; omega
                  · rcases d0 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 9 h28) (Nat.mul_le_mul_left 46 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 66 h36) (Nat.mul_le_mul_left 15 h43))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 10 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h47) (Nat.mul_le_mul_left 92 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 h2) (Nat.add_le_add (Nat.mul_le_mul_left 92 h12) (Nat.mul_le_mul_left 6 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 9 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 h33) (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.mul_le_mul_left 66 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h43) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h46) (Nat.mul_le_mul_left 36 h48))))); clear * - zz; omega
                · rcases d2 with h47|h47
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 9 h28) (Nat.mul_le_mul_left 46 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 66 h36) (Nat.mul_le_mul_left 36 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 10 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h46) (Nat.mul_le_mul_left 92 h47))))); clear * - zz; omega
                  · rcases d0 with h48|h48
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h23) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 9 h28) (Nat.mul_le_mul_left 46 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 66 h36) (Nat.mul_le_mul_left 12 h44))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h45) (Nat.mul_le_mul_left 15 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h47) (Nat.mul_le_mul_left 92 h48))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 56 h2) (Nat.add_le_add (Nat.mul_le_mul_left 92 h12) (Nat.mul_le_mul_left 6 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 9 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 46 h33) (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.mul_le_mul_left 66 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h44) (Nat.mul_le_mul_left 10 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 15 h46) (Nat.mul_le_mul_left 36 h48))))); clear * - zz; omega
              · rcases d2 with h46|h46
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h2) (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.mul_le_mul_left 4 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h27) (Nat.add_le_add (Nat.mul_le_mul_left 6 h28) (Nat.mul_le_mul_left 29 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h35) (Nat.add_le_add (Nat.mul_le_mul_left 44 h36) (Nat.mul_le_mul_left 24 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 8 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h45) (Nat.mul_le_mul_left 58 h46))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h2) (Nat.add_le_add (Nat.mul_le_mul_left 58 h12) (Nat.mul_le_mul_left 4 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 8 h27) (Nat.mul_le_mul_left 6 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 29 h33) (Nat.add_le_add (Nat.mul_le_mul_left 12 h35) (Nat.mul_le_mul_left 44 h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 8 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h45) (Nat.mul_le_mul_left 24 h46))))); clear * - zz; omega
      · rcases d57 with h42|h42
        · rcases d2 with h43|h43
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 10 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 8 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 38 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h41) (Nat.mul_le_mul_left 40 h43))))); clear * - zz; omega
          · rcases d93 with h44|h44|h44
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h12) (Nat.mul_le_mul_left 8 h19)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add h25 (Nat.mul_le_mul_left 4 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.mul_le_mul_left 6 h35))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h36) (Nat.add_le_add (Nat.mul_le_mul_left 11 h43) (Nat.mul_le_mul_left 9 h44))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h2) (Nat.mul_le_mul_left 2 h6)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h24) h33))) (Nat.add_le_add (Nat.add_le_add h34 (Nat.mul_le_mul_left 2 h36)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h41) (Nat.add_le_add (Nat.mul_le_mul_left 2 h43) (Nat.mul_le_mul_left 2 h44))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h2) (Nat.add_le_add (Nat.mul_le_mul_left 24 h12) (Nat.mul_le_mul_left 2 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 22 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.add_le_add (Nat.mul_le_mul_left 12 h43) (Nat.mul_le_mul_left 4 h44))))); clear * - zz; omega
        · rcases d1 with h43|h43
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.mul_le_mul_left 10 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.mul_le_mul_left 8 h30)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 38 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h42) (Nat.mul_le_mul_left 40 h43))))); clear * - zz; omega
          · rcases d93 with h44|h44|h44
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h2) (Nat.add_le_add (Nat.mul_le_mul_left 22 h12) (Nat.mul_le_mul_left 8 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h23) (Nat.add_le_add h25 (Nat.mul_le_mul_left 4 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.mul_le_mul_left 6 h35))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h36) (Nat.add_le_add (Nat.mul_le_mul_left 11 h43) (Nat.mul_le_mul_left 9 h44))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.mul_le_mul_left 2 h6)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h24) h33))) (Nat.add_le_add (Nat.add_le_add h34 (Nat.mul_le_mul_left 2 h36)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h42) (Nat.add_le_add (Nat.mul_le_mul_left 2 h43) (Nat.mul_le_mul_left 2 h44))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.mul_le_mul_left 4 h12)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h29) (Nat.mul_le_mul_left 2 h33))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h35) (Nat.mul_le_mul_left 4 h36)) (Nat.add_le_add h42 (Nat.add_le_add (Nat.mul_le_mul_left 2 h43) h44)))); clear * - zz; omega
    · rcases d52 with h41|h41
      · rcases d2 with h42|h42
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 2 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h25) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 38 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h40) (Nat.mul_le_mul_left 40 h42))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.mul_le_mul_left 8 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 10 h25) (Nat.mul_le_mul_left 4 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 20 h33) (Nat.mul_le_mul_left 6 h35))) (Nat.add_le_add (Nat.mul_le_mul_left 38 h36) (Nat.add_le_add (Nat.mul_le_mul_left 9 h40) (Nat.mul_le_mul_left 20 h42))))); clear * - zz; omega
      · rcases d2 with h42|h42
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 2 h23))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h25) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.mul_le_mul_left 3 h28)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h33) (Nat.add_le_add (Nat.mul_le_mul_left 6 h35) (Nat.mul_le_mul_left 38 h36))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h41) (Nat.mul_le_mul_left 40 h42))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.add_le_add (Nat.mul_le_mul_left 40 h12) (Nat.mul_le_mul_left 8 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h23) (Nat.add_le_add (Nat.mul_le_mul_left 10 h25) (Nat.mul_le_mul_left 4 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h28) (Nat.add_le_add (Nat.mul_le_mul_left 20 h33) (Nat.mul_le_mul_left 6 h35))) (Nat.add_le_add (Nat.mul_le_mul_left 38 h36) (Nat.add_le_add (Nat.mul_le_mul_left 9 h41) (Nat.mul_le_mul_left 20 h42))))); clear * - zz; omega
  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h2) (Nat.mul_le_mul_left 12 h12)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h19) (Nat.add_le_add (Nat.mul_le_mul_left 2 h22) (Nat.mul_le_mul_left 2 h25)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add h28 (Nat.mul_le_mul_left 6 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h36) (Nat.add_le_add (Nat.mul_le_mul_left 6 h38) (Nat.mul_le_mul_left 3 h39))))); clear * - zz; omega
end Alpine

-- TenBridge10Flank
namespace Alpine
set_option maxHeartbeats 3200000 in
theorem close10Flank {p f r x m j z a w u i e : ℕ} (h : LayoutTen 10 p f r x m j z a w u i e)
    (h36 : i ≤ 0)
    (h37 : x ≤ 6)
    (h38 : x ≤ r+3)
    (d0 : f+2 ≤ p ∨ x ≤ 0)
    (d1 : f+3 ≤ p ∨ x ≤ 2)
    (d2 : f+3 ≤ p ∨ x ≤ r+1)
    : False := by
  obtain ⟨ox,ex,db,bo,fe,ja,za,ov,fo,fi,si,co,sp,hi,fr,fa,ca,ro,ct,st,ac,spec,au,cr,ta⟩ := h
  apply solve10flank (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (i:=i) (e:=e)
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
  · exact d0
  · exact d1
  · exact d2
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
    by_cases small : b ≤ 53
    · have h := rho 53 (by decide) small
      rw [show slack9 53 = 52 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 55
    · have h := rho 55 (by decide) small
      rw [show slack9 55 = 58 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 56
    · have h := rho 56 (by decide) small
      rw [show slack9 56 = 62 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 57
    · have h := rho 57 (by decide) small
      rw [show slack9 57 = 66 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 22
    · have h := rho 22 (by decide) small
      rw [show slack9 22 = 4 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 24
    · have h := rho 24 (by decide) small
      rw [show slack9 24 = 5 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 28
    · have h := rho 28 (by decide) small
      rw [show slack9 28 = 8 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 34
    · have h := rho 34 (by decide) small
      rw [show slack9 34 = 14 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 37
    · have h := rho 37 (by decide) small
      rw [show slack9 37 = 18 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 39
    · have h := rho 39 (by decide) small
      rw [show slack9 39 = 21 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    by_cases small : b ≤ 43
    · have h := rho 43 (by decide) small
      rw [show slack9 43 = 27 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    omega
end Alpine

-- TenSolve11Normal
namespace Alpine
set_option maxHeartbeats 6000000 in
theorem solve11normal {p f r x m j z a w u i e : ℕ}
    (h2 : 0 ≤ r)
    (h13 : f ≤ 19)
    (h16 : p+f ≤ r+30)
    (h19 : 4*p+z ≤ f+x+m+3*i+e)
    (h23 : j+2*i ≤ p)
    (h25 : a ≤ z)
    (h26 : 2*j+z ≤ m+a)
    (h27 : 2*m ≤ 2*j+z+a+3*w)
    (h30 : 4*p+z ≤ f+x+m+3*i+e)
    (h33 : r+e+1 ≤ p+f)
    (h34 : e ≤ r+18)
    (h36 : 12*p+4*m+2*z+2*w ≤ 3*f+3*x+4*j+4*a+5*u+9*i+3*e)
    (h37 : 4*p+2*j+z+2*w ≤ f+x+2*a+2*u+3*i+e)
    (h38 : i ≤ 0)
    (h39 : f+3 ≤ p)
    (h40 : x ≤ 4)
    (h41 : x ≤ r+2)
    (d34 : r+28 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+38)
    (d35 : r+29 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+41)
    (d36 : r+30 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+44)
    (d37 : r+31 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+47)
    (d38 : r+32 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+50)
    (d40 : r+34 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+56)
    (d41 : r+35 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+60)
    (d42 : r+36 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+64)
    (d43 : r+37 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+69)
    (d44 : r+38 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+75)
    (d55 : r+26 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+4)
    (d77 : r+48 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+33)
    (d82 : r+53 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+47)
    (d89 : r+60 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+75)
    (d110 : x+36 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+13)
    (d111 : x+37 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+15)
    (d112 : x+38 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+16)
    (d113 : x+39 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+18)
    (d115 : x+41 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+20)
    (d119 : x+45 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+27)
    (d200 : p+x+36 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+13)
    (d202 : p+x+38 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+16)
    (d205 : p+x+41 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+20)
    (d225 : 4*p+j+z+a+16 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u+2 ≤ f+x+2*m+3*i+e ∨ a+u ≤ j+z)
    (d229 : 4*p+j+z+a+20 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e ∨ a+u ≤ j+z)
    (d230 : 4*p+j+z+a+21 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+1 ∨ a+u ≤ j+z)
    (d234 : 4*p+j+z+a+25 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+3 ∨ a+u ≤ j+z)
    (d240 : 4*p+j+z+a+31 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+8 ∨ a+u ≤ j+z)
    : False := by
  rcases d55 with h42|h42
  · rcases d89 with h43|h43
    · have zz := (Nat.add_le_add (Nat.mul_le_mul_left 2 h16) (Nat.add_le_add h33 h43)); clear * - zz; omega
    · rcases d82 with h44|h44
      · rcases d240 with h45|h45|h45
        · rcases d44 with h46|h46
          · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h46)); clear * - zz; omega
          · rcases d43 with h47|h47
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.mul_le_mul_left 36 h47))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h44) (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) (Nat.mul_le_mul_left 9 h47))))); clear * - zz; omega
        · rcases d44 with h46|h46
          · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h46)); clear * - zz; omega
          · rcases d229 with h47|h47|h47
            · rcases d234 with h48|h48|h48
              · rcases d43 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h44) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 9 h49))))); clear * - zz; omega
              · rcases d43 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
                · rcases d42 with h50|h50
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.mul_le_mul_left 36 h50))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h44) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 14 h34) (Nat.mul_le_mul_left 3 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h38) (Nat.add_le_add (Nat.mul_le_mul_left 28 h39) (Nat.mul_le_mul_left 14 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h44) (Nat.add_le_add (Nat.mul_le_mul_left 5 h47) (Nat.mul_le_mul_left 15 h48))))); clear * - zz; omega
            · rcases d43 with h48|h48
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 31 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 45 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 5 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 24 h48))))); clear * - zz; omega
              · rcases d42 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 31 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 45 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 4 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h48) (Nat.mul_le_mul_left 24 h49))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 19 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 33 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 12 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 5 h49))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h30) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 26 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 26 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h39) (Nat.mul_le_mul_left 26 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h44) (Nat.mul_le_mul_left 18 h47))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h30) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 26 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 26 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h39) (Nat.mul_le_mul_left 26 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h44) (Nat.mul_le_mul_left 18 h45))))); clear * - zz; omega
      · rcases d119 with h45|h45
        · rcases d77 with h46|h46
          · rcases d229 with h47|h47|h47
            · rcases d234 with h48|h48|h48
              · rcases d42 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 54 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h44) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
                · rcases d41 with h50|h50
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.mul_le_mul_left 36 h50))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h46) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
              · rcases d41 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 54 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h44) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
                · rcases d40 with h50|h50
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.mul_le_mul_left 36 h50))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h46) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h26) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 14 h34) (Nat.mul_le_mul_left 3 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h38) (Nat.add_le_add (Nat.mul_le_mul_left 28 h39) (Nat.mul_le_mul_left 14 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h46) (Nat.add_le_add (Nat.mul_le_mul_left 5 h47) (Nat.mul_le_mul_left 15 h48))))); clear * - zz; omega
            · rcases d41 with h48|h48
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h33) (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 40 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 5 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 24 h48))))); clear * - zz; omega
              · rcases d40 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 31 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 45 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 4 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h48) (Nat.mul_le_mul_left 24 h49))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 19 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 33 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 12 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 5 h49))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h19) (Nat.add_le_add (Nat.mul_le_mul_left 26 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 26 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 26 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h39) (Nat.mul_le_mul_left 26 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h46) (Nat.mul_le_mul_left 18 h47))))); clear * - zz; omega
          · rcases d225 with h47|h47|h47
            · rcases d230 with h48|h48|h48
              · rcases d38 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 54 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
                · rcases d37 with h50|h50
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.mul_le_mul_left 36 h50))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 9 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h45) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
              · rcases d38 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 54 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
                · rcases d37 with h50|h50
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.mul_le_mul_left 36 h50))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 9 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h45) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h23) (Nat.add_le_add (Nat.mul_le_mul_left 12 h26) (Nat.mul_le_mul_left 4 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h33) (Nat.add_le_add (Nat.mul_le_mul_left 14 h34) (Nat.mul_le_mul_left 6 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 28 h38) (Nat.add_le_add (Nat.mul_le_mul_left 56 h39) (Nat.mul_le_mul_left 21 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h45) (Nat.add_le_add (Nat.mul_le_mul_left 10 h47) (Nat.mul_le_mul_left 30 h48))))); clear * - zz; omega
            · rcases d38 with h48|h48
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h33) (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 40 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 5 h46)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 24 h48))))); clear * - zz; omega
              · rcases d37 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 31 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 45 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 4 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h48) (Nat.mul_le_mul_left 24 h49))))); clear * - zz; omega
                · rcases d36 with h50|h50
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 31 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 45 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 4 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h49) (Nat.mul_le_mul_left 24 h50))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.add_le_add (Nat.mul_le_mul_left 7 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 33 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h40) (Nat.mul_le_mul_left 6 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 5 h50))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h23) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h30) (Nat.add_le_add (Nat.mul_le_mul_left 39 h33) (Nat.mul_le_mul_left 26 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h36) (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 52 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 104 h39) (Nat.mul_le_mul_left 39 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h45) (Nat.mul_le_mul_left 36 h47))))); clear * - zz; omega
        · rcases d200 with h46|h46
          · rcases d113 with h47|h47
            · rcases d225 with h48|h48|h48
              · rcases d36 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 54 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h45) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
                · rcases d229 with h50|h50|h50
                  · rcases d115 with h51|h51
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 21 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.add_le_add (Nat.mul_le_mul_left 4 h50) (Nat.mul_le_mul_left 6 h51))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 12 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 36 h39) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h47) (Nat.add_le_add (Nat.mul_le_mul_left 4 h50) (Nat.mul_le_mul_left 9 h51))))); clear * - zz; omega
                  · rcases d205 with h51|h51
                    · rcases d35 with h52|h52
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 63 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.mul_le_mul_left 36 h52))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 21 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h47) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 9 h52))))); clear * - zz; omega
                    · rcases d35 with h52|h52
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 54 h39) (Nat.mul_le_mul_left 18 h40))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.mul_le_mul_left 36 h52))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 21 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 45 h39) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h47) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 9 h52))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h23) (Nat.mul_le_mul_left 6 h26)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 14 h33) (Nat.mul_le_mul_left 3 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h38) (Nat.mul_le_mul_left 28 h39)) (Nat.add_le_add (Nat.mul_le_mul_left 14 h41) (Nat.add_le_add (Nat.mul_le_mul_left 5 h48) (Nat.mul_le_mul_left 15 h50))))); clear * - zz; omega
              · rcases d36 with h49|h49
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h33) (Nat.add_le_add (Nat.mul_le_mul_left 36 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 40 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 5 h45)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 24 h49))))); clear * - zz; omega
                · rcases d35 with h50|h50
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 7 h33) (Nat.add_le_add (Nat.mul_le_mul_left 31 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 45 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h40) (Nat.mul_le_mul_left 4 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h49) (Nat.mul_le_mul_left 24 h50))))); clear * - zz; omega
                  · rcases d34 with h51|h51
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 14 h33) (Nat.add_le_add (Nat.mul_le_mul_left 10 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 38 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h41) (Nat.mul_le_mul_left 4 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h50) (Nat.mul_le_mul_left 10 h51))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 47 h33) (Nat.add_le_add (Nat.mul_le_mul_left 5 h34) (Nat.mul_le_mul_left 3 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h37) (Nat.add_le_add (Nat.mul_le_mul_left 72 h38) (Nat.mul_le_mul_left 99 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h41) (Nat.mul_le_mul_left 10 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h48) (Nat.mul_le_mul_left 15 h51))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h23) h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h30) (Nat.mul_le_mul_left 13 h33)))) (Nat.add_le_add (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.mul_le_mul_left 13 h38))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h39) (Nat.add_le_add (Nat.mul_le_mul_left 13 h41) (Nat.mul_le_mul_left 9 h48))))); clear * - zz; omega
            · rcases d225 with h48|h48|h48
              · rcases d110 with h49|h49
                · rcases d202 with h50|h50
                  · rcases d112 with h51|h51
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 12 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 36 h39) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h47) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 6 h51))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 12 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 36 h39) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.add_le_add (Nat.mul_le_mul_left 6 h49) (Nat.mul_le_mul_left 9 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 12 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 36 h39) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.add_le_add (Nat.mul_le_mul_left 6 h49) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 18 h33) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 36 h39))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h41) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 9 h49))))); clear * - zz; omega
              · rcases d111 with h49|h49
                · rcases d34 with h50|h50
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 15 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 33 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 14 h41) (Nat.mul_le_mul_left 5 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 10 h50))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h23) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 47 h33) (Nat.add_le_add (Nat.mul_le_mul_left 5 h34) (Nat.mul_le_mul_left 3 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h37) (Nat.add_le_add (Nat.mul_le_mul_left 72 h38) (Nat.mul_le_mul_left 99 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h41) (Nat.mul_le_mul_left 12 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h49) (Nat.mul_le_mul_left 15 h50))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h2) (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 14 h33) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 28 h39))) (Nat.add_le_add (Nat.mul_le_mul_left 14 h41) (Nat.add_le_add (Nat.mul_le_mul_left 4 h48) (Nat.mul_le_mul_left 5 h49))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.mul_le_mul_left 13 h23)) (Nat.add_le_add h25 (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 13 h33)))) (Nat.add_le_add (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.mul_le_mul_left 13 h38))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h39) (Nat.add_le_add (Nat.mul_le_mul_left 13 h41) (Nat.mul_le_mul_left 9 h48))))); clear * - zz; omega
          · rcases d225 with h47|h47|h47
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 18 h33) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 36 h39))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h41) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.mul_le_mul_left 4 h47))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h2) (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.mul_le_mul_left 2 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 14 h33) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 24 h38) (Nat.mul_le_mul_left 28 h39))) (Nat.add_le_add (Nat.mul_le_mul_left 14 h41) (Nat.add_le_add (Nat.mul_le_mul_left 5 h46) (Nat.mul_le_mul_left 4 h47))))); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h23) h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h30) (Nat.mul_le_mul_left 13 h33)))) (Nat.add_le_add (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.mul_le_mul_left 13 h38))) (Nat.add_le_add (Nat.mul_le_mul_left 26 h39) (Nat.add_le_add (Nat.mul_le_mul_left 13 h41) (Nat.mul_le_mul_left 9 h47))))); clear * - zz; omega
  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h2) (Nat.add_le_add (Nat.mul_le_mul_left 4 h23) (Nat.mul_le_mul_left 10 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h30) (Nat.mul_le_mul_left 22 h33)))) (Nat.add_le_add (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.mul_le_mul_left 40 h38))) (Nat.add_le_add (Nat.mul_le_mul_left 44 h39) (Nat.add_le_add (Nat.mul_le_mul_left 22 h41) (Nat.mul_le_mul_left 9 h42))))); clear * - zz; omega
end Alpine

-- TenBridge11Normal
namespace Alpine
set_option maxHeartbeats 3200000 in
theorem close11Normal {p f r x m j z a w u i e : ℕ} (h : LayoutTen 11 p f r x m j z a w u i e)
    (h38 : i ≤ 0)
    (h39 : f+3 ≤ p)
    (h40 : x ≤ 4)
    (h41 : x ≤ r+2)
    : False := by
  obtain ⟨ox,ex,db,bo,fe,ja,za,ov,fo,fi,si,co,sp,hi,fr,fa,ca,ro,ct,st,ac,spec,au,cr,ta⟩ := h
  apply solve11normal (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (i:=i) (e:=e)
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
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 49
    · have h := rho 49 (by decide) small
      rw [show slack9 49 = 40 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 50
    · have h := rho 50 (by decide) small
      rw [show slack9 50 = 43 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 51
    · have h := rho 51 (by decide) small
      rw [show slack9 51 = 46 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 53
    · have h := rho 53 (by decide) small
      rw [show slack9 53 = 52 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 55
    · have h := rho 55 (by decide) small
      rw [show slack9 55 = 58 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 56
    · have h := rho 56 (by decide) small
      rw [show slack9 56 = 62 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 57
    · have h := rho 57 (by decide) small
      rw [show slack9 57 = 66 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 58
    · have h := rho 58 (by decide) small
      rw [show slack9 58 = 71 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 59
    · have h := rho 59 (by decide) small
      rw [show slack9 59 = 77 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 25
    · have h := rho 25 (by decide) small
      rw [show slack9 25 = 6 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 47
    · have h := rho 47 (by decide) small
      rw [show slack9 47 = 35 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 59
    · have h := rho 59 (by decide) small
      rw [show slack9 59 = 77 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 35
    · have h := rho 35 (by decide) small
      rw [show slack9 35 = 15 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 36
    · have h := rho 36 (by decide) small
      rw [show slack9 36 = 17 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 37
    · have h := rho 37 (by decide) small
      rw [show slack9 37 = 18 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 38
    · have h := rho 38 (by decide) small
      rw [show slack9 38 = 20 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 40
    · have h := rho 40 (by decide) small
      rw [show slack9 40 = 22 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 44
    · have h := rho 44 (by decide) small
      rw [show slack9 44 = 29 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 35
    · have h := rho 35 (by decide) small
      rw [show slack9 35 = 15 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 37
    · have h := rho 37 (by decide) small
      rw [show slack9 37 = 18 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 40
    · have h := rho 40 (by decide) small
      rw [show slack9 40 = 22 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 20
    · have h := rho 20 (by decide) small
      rw [show slack9 20 = 3 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 24
    · have h := rho 24 (by decide) small
      rw [show slack9 24 = 5 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 30
    · have h := rho 30 (by decide) small
      rw [show slack9 30 = 10 by decide] at h
      omega
    omega
end Alpine

-- TenSolve11Flank
namespace Alpine
set_option maxHeartbeats 6000000 in
theorem solve11flank {p f r x m j z a w u i e : ℕ}
    (h2 : 0 ≤ r)
    (h6 : 0 ≤ z)
    (h7 : 0 ≤ a)
    (h12 : f+1 ≤ p)
    (h13 : f ≤ 19)
    (h14 : 2*r ≤ p)
    (h15 : p ≤ r+11)
    (h16 : p+f ≤ r+30)
    (h17 : x ≤ p)
    (h19 : 4*p+z ≤ f+x+m+3*i+e)
    (h20 : x+z ≤ e)
    (h23 : j+2*i ≤ p)
    (h25 : a ≤ z)
    (h26 : 2*j+z ≤ m+a)
    (h27 : 2*m ≤ 2*j+z+a+3*w)
    (h29 : m+w ≤ j+u)
    (h30 : 4*p+z ≤ f+x+m+3*i+e)
    (h33 : r+e+1 ≤ p+f)
    (h34 : e ≤ r+18)
    (h35 : j ≤ a+w)
    (h36 : 12*p+4*m+2*z+2*w ≤ 3*f+3*x+4*j+4*a+5*u+9*i+3*e)
    (h37 : 4*p+2*j+z+2*w ≤ f+x+2*a+2*u+3*i+e)
    (h38 : i ≤ 0)
    (h39 : x ≤ 6)
    (h40 : x ≤ r+3)
    (h41 : 4*p ≤ f+2*r+2*x+m+3*i+8)
    (h42 : a ≤ 1)
    (d0 : f+2 ≤ p ∨ x ≤ 0)
    (d1 : f+3 ≤ p ∨ x ≤ 2)
    (d2 : f+3 ≤ p ∨ x ≤ r+1)
    (d36 : r+27 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+36)
    (d37 : r+28 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+38)
    (d38 : r+29 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+41)
    (d39 : r+30 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+44)
    (d40 : r+31 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+47)
    (d41 : r+32 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+50)
    (d42 : r+33 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+53)
    (d43 : r+34 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+56)
    (d44 : r+35 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+60)
    (d45 : r+36 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+64)
    (d46 : r+37 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+69)
    (d47 : r+38 ≤ f+e ∨ 4*p+u ≤ f+x+i+e+75)
    (d70 : r+38 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+16)
    (d72 : r+40 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+19)
    (d73 : r+41 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+20)
    (d74 : r+42 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+22)
    (d76 : r+44 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+25)
    (d77 : r+45 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+27)
    (d79 : r+47 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+31)
    (d84 : r+52 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+44)
    (d86 : r+54 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+50)
    (d88 : r+56 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+56)
    (d89 : r+57 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+60)
    (d90 : r+58 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+64)
    (d91 : r+59 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+69)
    (d92 : r+60 ≤ p+f+e ∨ 2*p+2*r+u ≤ f+x+i+e+75)
    (d98 : x+21 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+1)
    (d112 : x+35 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+12)
    (d113 : x+36 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+13)
    (d114 : x+37 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+15)
    (d115 : x+38 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+16)
    (d116 : x+39 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+18)
    (d117 : x+40 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+19)
    (d118 : x+41 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+20)
    (d119 : x+42 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+22)
    (d120 : x+43 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+24)
    (d121 : x+44 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+25)
    (d122 : x+45 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+27)
    (d124 : x+47 ≤ p+f+r+e ∨ 2*p+2*r+u ≤ f+x+i+e+31)
    (d160 : p+r+38 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+16)
    (d161 : p+r+39 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+18)
    (d162 : p+r+40 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+19)
    (d163 : p+r+41 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+20)
    (d164 : p+r+42 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+22)
    (d165 : p+r+43 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+24)
    (d166 : p+r+44 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+25)
    (d167 : p+r+45 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+27)
    (d168 : p+r+46 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+30)
    (d169 : p+r+47 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+31)
    (d170 : p+r+48 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+33)
    (d172 : p+r+50 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+38)
    (d176 : p+r+54 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+50)
    (d177 : p+r+55 ≤ f+x+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+53)
    (d183 : p+x+16 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u+2 ≤ f+x+i+e)
    (d188 : p+x+21 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+1)
    (d192 : p+x+25 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+3)
    (d196 : p+x+29 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+6)
    (d198 : p+x+31 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+8)
    (d201 : p+x+34 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+11)
    (d203 : p+x+36 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+13)
    (d204 : p+x+37 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+15)
    (d205 : p+x+38 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+16)
    (d206 : p+x+39 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+18)
    (d207 : p+x+40 ≤ f+3*r+m+2*i+e ∨ 2*p+2*r+u ≤ f+x+i+e+19)
    (d228 : 4*p+j+z+a+16 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u+2 ≤ f+x+2*m+3*i+e ∨ a+u ≤ j+z)
    (d232 : 4*p+j+z+a+20 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e ∨ a+u ≤ j+z)
    (d233 : 4*p+j+z+a+21 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+1 ∨ a+u ≤ j+z)
    (d235 : 4*p+j+z+a+23 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+2 ∨ a+u ≤ j+z)
    (d237 : 4*p+j+z+a+25 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+3 ∨ a+u ≤ j+z)
    (d238 : 4*p+j+z+a+26 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+4 ∨ a+u ≤ j+z)
    (d243 : 4*p+j+z+a+31 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+8 ∨ a+u ≤ j+z)
    (d258 : 4*p+j+z+a+46 ≤ f+x+2*m+3*i+e ∨ 4*p+2*a+u ≤ f+x+2*m+3*i+e+30 ∨ a+u ≤ j+z)
    : False := by
  rcases d92 with h43|h43
  · have zz := (Nat.add_le_add (Nat.mul_le_mul_left 2 h16) (Nat.add_le_add h33 h43)); clear * - zz; omega
  · rcases d258 with h44|h44|h44
    · rcases d84 with h45|h45
      · rcases d91 with h46|h46
        · rcases d47 with h47|h47
          · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h47)); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 297 h13) (Nat.mul_le_mul_left 33 h14))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 16 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 297 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h39) (Nat.mul_le_mul_left 20 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 231 h46) (Nat.mul_le_mul_left 36 h47))))); clear * - zz; omega
        · rcases d90 with h47|h47
          · rcases d1 with h48|h48
            · rcases d47 with h49|h49
              · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h49)); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 33 h33) (Nat.mul_le_mul_left 99 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 66 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h44) (Nat.mul_le_mul_left 66 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 165 h48) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
            · rcases d47 with h49|h49
              · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h49)); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 165 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h44) (Nat.mul_le_mul_left 66 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h48) (Nat.mul_le_mul_left 36 h49))))); clear * - zz; omega
          · rcases d88 with h48|h48
            · rcases d1 with h49|h49
              · rcases d47 with h50|h50
                · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h50)); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 33 h33) (Nat.mul_le_mul_left 99 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 66 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h44) (Nat.mul_le_mul_left 66 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 165 h49) (Nat.mul_le_mul_left 36 h50))))); clear * - zz; omega
              · rcases d47 with h50|h50
                · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h50)); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 165 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h44) (Nat.mul_le_mul_left 66 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h49) (Nat.mul_le_mul_left 36 h50))))); clear * - zz; omega
            · rcases d47 with h49|h49
              · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h49)); clear * - zz; omega
              · rcases d46 with h50|h50
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 231 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 165 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h39) (Nat.mul_le_mul_left 20 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h49) (Nat.mul_le_mul_left 132 h50))))); clear * - zz; omega
                · rcases d45 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 231 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 165 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h39) (Nat.mul_le_mul_left 20 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 132 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 165 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h39) (Nat.mul_le_mul_left 20 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h45) (Nat.mul_le_mul_left 36 h51))))); clear * - zz; omega
      · rcases d122 with h46|h46
        · rcases d44 with h47|h47
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.add_le_add (Nat.mul_le_mul_left 99 h12) (Nat.mul_le_mul_left 3 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 8 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h34) (Nat.add_le_add (Nat.mul_le_mul_left 5 h37) (Nat.mul_le_mul_left 63 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h39) (Nat.mul_le_mul_left 10 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 18 h45) (Nat.mul_le_mul_left 66 h47))))); clear * - zz; omega
          · rcases d43 with h48|h48
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 231 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 165 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h39) (Nat.mul_le_mul_left 20 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h47) (Nat.mul_le_mul_left 132 h48))))); clear * - zz; omega
            · rcases d79 with h49|h49
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 6 h7) (Nat.mul_le_mul_left 50 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 10 h23) (Nat.add_le_add (Nat.mul_le_mul_left 4 h27) (Nat.mul_le_mul_left 12 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 28 h34) (Nat.mul_le_mul_left 22 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h39) (Nat.mul_le_mul_left 10 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 12 h48) (Nat.mul_le_mul_left 17 h49))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h7) (Nat.mul_le_mul_left 76 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h23) (Nat.add_le_add (Nat.mul_le_mul_left 8 h27) (Nat.mul_le_mul_left 24 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 15 h33) (Nat.add_le_add (Nat.mul_le_mul_left 46 h34) (Nat.mul_le_mul_left 44 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 27 h39) (Nat.mul_le_mul_left 20 h44)) (Nat.add_le_add (Nat.mul_le_mul_left 17 h46) (Nat.mul_le_mul_left 24 h49))))); clear * - zz; omega
        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h2) (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.mul_le_mul_left 3 h7))) (Nat.add_le_add (Nat.mul_le_mul_left 19 h12) (Nat.add_le_add (Nat.mul_le_mul_left 5 h23) (Nat.mul_le_mul_left 2 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 8 h33) (Nat.mul_le_mul_left 3 h34))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h38) (Nat.mul_le_mul_left 11 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h44) (Nat.mul_le_mul_left 6 h46))))); clear * - zz; omega
    · rcases d243 with h45|h45|h45
      · rcases d86 with h46|h46
        · rcases d91 with h47|h47
          · rcases d47 with h48|h48
            · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h48)); clear * - zz; omega
            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 81 h13) (Nat.add_le_add (Nat.mul_le_mul_left 9 h14) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 81 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 18 h39))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h45) (Nat.add_le_add (Nat.mul_le_mul_left 63 h47) (Nat.mul_le_mul_left 9 h48))))); clear * - zz; omega
          · rcases d90 with h48|h48
            · rcases d1 with h49|h49
              · rcases d47 with h50|h50
                · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h50)); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h48) (Nat.add_le_add (Nat.mul_le_mul_left 45 h49) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
              · rcases d47 with h50|h50
                · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h50)); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 81 h13) (Nat.add_le_add (Nat.mul_le_mul_left 9 h14) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 81 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 63 h48) (Nat.add_le_add (Nat.mul_le_mul_left 18 h49) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
            · rcases d89 with h49|h49
              · rcases d1 with h50|h50
                · rcases d47 with h51|h51
                  · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h51)); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h49) (Nat.add_le_add (Nat.mul_le_mul_left 45 h50) (Nat.mul_le_mul_left 9 h51))))); clear * - zz; omega
                · rcases d47 with h51|h51
                  · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h51)); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h49) (Nat.add_le_add (Nat.mul_le_mul_left 18 h50) (Nat.mul_le_mul_left 9 h51))))); clear * - zz; omega
              · rcases d47 with h50|h50
                · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h50)); clear * - zz; omega
                · rcases d46 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 63 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 18 h52))))); clear * - zz; omega
                  · rcases d45 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 18 h53))))); clear * - zz; omega
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h46) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 45 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h46) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 18 h53))))); clear * - zz; omega
        · rcases d121 with h47|h47
          · rcases d44 with h48|h48
            · rcases d46 with h49|h49
              · rcases d1 with h50|h50
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.add_le_add (Nat.mul_le_mul_left 36 h49) (Nat.mul_le_mul_left 54 h50))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.add_le_add (Nat.mul_le_mul_left 36 h49) (Nat.mul_le_mul_left 18 h50))))); clear * - zz; omega
              · rcases d1 with h50|h50
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h48) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.mul_le_mul_left 63 h50))))); clear * - zz; omega
                · rcases d45 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.add_le_add (Nat.mul_le_mul_left 18 h50) (Nat.mul_le_mul_left 36 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h48) (Nat.add_le_add (Nat.mul_le_mul_left 18 h50) (Nat.mul_le_mul_left 9 h51))))); clear * - zz; omega
            · rcases d42 with h49|h49
              · rcases d43 with h50|h50
                · rcases d1 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 63 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 18 h51))))); clear * - zz; omega
                · rcases d1 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h49) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.mul_le_mul_left 63 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h45))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h49) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.mul_le_mul_left 18 h51))))); clear * - zz; omega
              · rcases d77 with h50|h50
                · rcases d41 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 33 h33) (Nat.mul_le_mul_left 165 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 66 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 36 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 132 h51) (Nat.mul_le_mul_left 231 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 231 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 165 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 36 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 132 h51) (Nat.mul_le_mul_left 66 h52))))); clear * - zz; omega
                  · rcases d2 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 33 h33) (Nat.mul_le_mul_left 99 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 66 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 66 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 165 h52))))); clear * - zz; omega
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 66 h33) (Nat.mul_le_mul_left 33 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h50) (Nat.mul_le_mul_left 36 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h52) (Nat.mul_le_mul_left 165 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 165 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 66 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 66 h53))))); clear * - zz; omega
                · rcases d40 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.add_le_add (Nat.mul_le_mul_left 3 h15) (Nat.mul_le_mul_left 6 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.mul_le_mul_left 99 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h37) (Nat.add_le_add (Nat.mul_le_mul_left 63 h38) (Nat.mul_le_mul_left 33 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h45) (Nat.mul_le_mul_left 18 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h51) (Nat.mul_le_mul_left 99 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.add_le_add (Nat.mul_le_mul_left 99 h12) (Nat.mul_le_mul_left 3 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 8 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h34) (Nat.add_le_add (Nat.mul_le_mul_left 5 h37) (Nat.mul_le_mul_left 63 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h45) (Nat.mul_le_mul_left 18 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h51) (Nat.mul_le_mul_left 33 h52))))); clear * - zz; omega
                  · rcases d2 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 66 h33) (Nat.mul_le_mul_left 33 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 33 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 33 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 165 h52))))); clear * - zz; omega
                    · rcases d76 with h53|h53
                      · rcases d1 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 66 h33) (Nat.mul_le_mul_left 33 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 66 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h53) (Nat.mul_le_mul_left 165 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 132 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 132 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h50) (Nat.mul_le_mul_left 3 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h53) (Nat.mul_le_mul_left 66 h54))))); clear * - zz; omega
                      · rcases d1 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h47) (Nat.mul_le_mul_left 44 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 129 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 30 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 33 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 33 h54))))); clear * - zz; omega
          · rcases d116 with h48|h48
            · rcases d119 with h49|h49
              · rcases d120 with h50|h50
                · rcases d2 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 36 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h50) (Nat.mul_le_mul_left 129 h51))))); clear * - zz; omega
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h47) (Nat.mul_le_mul_left 22 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h51) (Nat.mul_le_mul_left 129 h52))))); clear * - zz; omega
                    · rcases d39 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.add_le_add (Nat.mul_le_mul_left 99 h12) (Nat.mul_le_mul_left 3 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 8 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h34) (Nat.add_le_add (Nat.mul_le_mul_left 5 h37) (Nat.mul_le_mul_left 63 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h45) (Nat.mul_le_mul_left 18 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h52) (Nat.mul_le_mul_left 66 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 165 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 66 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 33 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h52) (Nat.mul_le_mul_left 36 h53))))); clear * - zz; omega
                · rcases d2 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 129 h51))))); clear * - zz; omega
                  · rcases d74 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 30 h33) (Nat.mul_le_mul_left 69 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h45))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 66 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h52) (Nat.mul_le_mul_left 129 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.add_le_add (Nat.mul_le_mul_left 66 h12) (Nat.mul_le_mul_left 3 h15))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 8 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h34) (Nat.add_le_add (Nat.mul_le_mul_left 5 h37) (Nat.mul_le_mul_left 63 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h45) (Nat.mul_le_mul_left 18 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h52) (Nat.mul_le_mul_left 33 h53))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 41 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 47 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h51) (Nat.mul_le_mul_left 36 h52))))); clear * - zz; omega
              · rcases d118 with h50|h50
                · rcases d2 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 36 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h50) (Nat.mul_le_mul_left 129 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 41 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 47 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 36 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h50) (Nat.mul_le_mul_left 44 h51))))); clear * - zz; omega
                · rcases d2 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 22 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 129 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 41 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 47 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 22 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 44 h51))))); clear * - zz; omega
            · rcases d114 with h49|h49
              · rcases d2 with h50|h50
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h45) (Nat.mul_le_mul_left 36 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h49) (Nat.mul_le_mul_left 129 h50))))); clear * - zz; omega
                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.add_le_add (Nat.mul_le_mul_left 3 h7) (Nat.mul_le_mul_left 19 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h23) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 6 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h33) (Nat.add_le_add (Nat.mul_le_mul_left 7 h34) (Nat.mul_le_mul_left 11 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h45) (Nat.mul_le_mul_left 6 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h49) (Nat.mul_le_mul_left 9 h50))))); clear * - zz; omega
              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h2) (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.mul_le_mul_left 3 h7))) (Nat.add_le_add (Nat.mul_le_mul_left 19 h12) (Nat.add_le_add (Nat.mul_le_mul_left 5 h23) (Nat.mul_le_mul_left 2 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h29) (Nat.add_le_add (Nat.mul_le_mul_left 8 h33) (Nat.mul_le_mul_left 3 h34))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h38) (Nat.mul_le_mul_left 11 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 5 h45) (Nat.mul_le_mul_left 6 h49))))); clear * - zz; omega
      · rcases d47 with h46|h46
        · have zz := (Nat.add_le_add h13 (Nat.add_le_add h34 h46)); clear * - zz; omega
        · rcases d238 with h47|h47|h47
          · rcases d124 with h48|h48
            · rcases d45 with h49|h49
              · rcases d176 with h50|h50
                · rcases d46 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 9 h46))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 63 h52))))); clear * - zz; omega
                    · rcases d177 with h53|h53
                      · rcases d0 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h46) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.add_le_add (Nat.mul_le_mul_left 18 h52) (Nat.mul_le_mul_left 63 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h46) (Nat.mul_le_mul_left 64 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h53) (Nat.mul_le_mul_left 48 h54))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.add_le_add (Nat.mul_le_mul_left 18 h52) (Nat.mul_le_mul_left 9 h53))))); clear * - zz; omega
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h49) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.mul_le_mul_left 63 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h49) (Nat.mul_le_mul_left 16 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h51) (Nat.mul_le_mul_left 48 h52))))); clear * - zz; omega
                · rcases d46 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 54 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 18 h52))))); clear * - zz; omega
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h49) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.mul_le_mul_left 63 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h49) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.mul_le_mul_left 18 h52))))); clear * - zz; omega
              · rcases d43 with h50|h50
                · rcases d44 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 63 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h49) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 18 h52))))); clear * - zz; omega
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.mul_le_mul_left 63 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.mul_le_mul_left 18 h52))))); clear * - zz; omega
                · rcases d41 with h51|h51
                  · rcases d42 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 18 h53))))); clear * - zz; omega
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 18 h53))))); clear * - zz; omega
                  · rcases d40 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · rcases d0 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 9 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.mul_le_mul_left 63 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 18 h54))))); clear * - zz; omega
                    · rcases d2 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 45 h53))))); clear * - zz; omega
                      · rcases d1 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 21 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 6 h48))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.add_le_add (Nat.mul_le_mul_left 12 h53) (Nat.mul_le_mul_left 45 h54))))); clear * - zz; omega
                        · rcases d76 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h54) (Nat.mul_le_mul_left 18 h55))))); clear * - zz; omega
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 30 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 33 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h54) (Nat.mul_le_mul_left 36 h55))))); clear * - zz; omega
            · rcases d115 with h49|h49
              · rcases d121 with h50|h50
                · rcases d41 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 54 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 18 h52))))); clear * - zz; omega
                  · rcases d40 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · rcases d0 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 9 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.mul_le_mul_left 63 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 18 h54))))); clear * - zz; omega
                    · rcases d39 with h53|h53
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 63 h54))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 9 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.add_le_add (Nat.mul_le_mul_left 18 h54) (Nat.mul_le_mul_left 54 h55))))); clear * - zz; omega
                          · rcases d76 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.mul_le_mul_left 18 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.mul_le_mul_left 9 h56))))); clear * - zz; omega
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 66 h33) (Nat.mul_le_mul_left 33 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 33 h39))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 33 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 165 h54))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 21 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 6 h50))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.add_le_add (Nat.mul_le_mul_left 12 h54) (Nat.mul_le_mul_left 45 h55))))); clear * - zz; omega
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 66 h33) (Nat.mul_le_mul_left 33 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h47))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h50) (Nat.mul_le_mul_left 36 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h55) (Nat.mul_le_mul_left 165 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 165 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 66 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 33 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 33 h56))))); clear * - zz; omega
                · rcases d118 with h51|h51
                  · rcases d39 with h52|h52
                    · rcases d2 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 54 h53))))); clear * - zz; omega
                      · rcases d1 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 9 h50))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.mul_le_mul_left 45 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 18 h54))))); clear * - zz; omega
                    · rcases d2 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 77 h33) (Nat.mul_le_mul_left 11 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 22 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 165 h53))))); clear * - zz; omega
                      · rcases d74 with h54|h54
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h47) (Nat.mul_le_mul_left 9 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.add_le_add (Nat.mul_le_mul_left 9 h54) (Nat.mul_le_mul_left 45 h55))))); clear * - zz; omega
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 33 h33) (Nat.mul_le_mul_left 99 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h47))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 66 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h55) (Nat.mul_le_mul_left 165 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 165 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 33 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 36 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h54) (Nat.mul_le_mul_left 66 h56))))); clear * - zz; omega
                        · rcases d38 with h55|h55
                          · rcases d1 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h6) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.add_le_add (Nat.mul_le_mul_left 15 h33) (Nat.mul_le_mul_left 51 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h37) (Nat.add_le_add (Nat.mul_le_mul_left 63 h38) (Nat.mul_le_mul_left 10 h47))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h53) (Nat.mul_le_mul_left 18 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h55) (Nat.mul_le_mul_left 81 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 198 h34) (Nat.mul_le_mul_left 10 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 3 h52))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h54) (Nat.mul_le_mul_left 132 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 66 h56) (Nat.mul_le_mul_left 198 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 150 h12) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 9 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h29) (Nat.add_le_add (Nat.mul_le_mul_left 147 h34) (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h38) (Nat.add_le_add (Nat.mul_le_mul_left 3 h41) (Nat.mul_le_mul_left 13 h47))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h54) (Nat.add_le_add (Nat.mul_le_mul_left 99 h55) (Nat.mul_le_mul_left 54 h57))))); clear * - zz; omega
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 77 h33) (Nat.mul_le_mul_left 11 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h47))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h51) (Nat.mul_le_mul_left 44 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h55) (Nat.mul_le_mul_left 165 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 165 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 66 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 33 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h55) (Nat.mul_le_mul_left 33 h56))))); clear * - zz; omega
                  · rcases d116 with h52|h52
                    · rcases d117 with h53|h53
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 36 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h53) (Nat.mul_le_mul_left 129 h54))))); clear * - zz; omega
                        · rcases d0 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h47))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 22 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h54) (Nat.mul_le_mul_left 129 h55))))); clear * - zz; omega
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 30 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 36 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 33 h53) (Nat.mul_le_mul_left 33 h55))))); clear * - zz; omega
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 22 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 129 h54))))); clear * - zz; omega
                        · rcases d0 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h47))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h52) (Nat.mul_le_mul_left 36 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h54) (Nat.mul_le_mul_left 129 h55))))); clear * - zz; omega
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 30 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 33 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 33 h55))))); clear * - zz; omega
                    · rcases d2 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 129 h53))))); clear * - zz; omega
                      · rcases d0 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h47))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h49) (Nat.mul_le_mul_left 36 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h53) (Nat.mul_le_mul_left 129 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 30 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 33 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 33 h54))))); clear * - zz; omega
              · rcases d113 with h50|h50
                · rcases d2 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.mul_le_mul_left 12 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.add_le_add (Nat.mul_le_mul_left 41 h33) (Nat.mul_le_mul_left 47 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 44 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 36 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h50) (Nat.mul_le_mul_left 129 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.add_le_add (Nat.mul_le_mul_left 129 h12) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 41 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 47 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h47) (Nat.mul_le_mul_left 36 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h50) (Nat.mul_le_mul_left 44 h51))))); clear * - zz; omega
                · rcases d2 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 12 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.add_le_add (Nat.mul_le_mul_left 16 h29) (Nat.mul_le_mul_left 63 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.mul_le_mul_left 126 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h40) (Nat.mul_le_mul_left 20 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 129 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 66 h2) (Nat.add_le_add (Nat.mul_le_mul_left 6 h6) (Nat.mul_le_mul_left 129 h12))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 16 h29)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h33) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.mul_le_mul_left 10 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 126 h38) (Nat.mul_le_mul_left 20 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 66 h51))))); clear * - zz; omega
          · rcases d122 with h48|h48
            · rcases d44 with h49|h49
              · rcases d46 with h50|h50
                · rcases d0 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h46) (Nat.mul_le_mul_left 8 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h50) (Nat.mul_le_mul_left 112 h52))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 13 h46))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h47) (Nat.mul_le_mul_left 64 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 112 h51) (Nat.mul_le_mul_left 32 h52))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 112 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h46) (Nat.mul_le_mul_left 8 h47)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h50) (Nat.mul_le_mul_left 32 h51))))); clear * - zz; omega
                · rcases d45 with h51|h51
                  · rcases d1 with h52|h52
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h47) (Nat.mul_le_mul_left 13 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h51) (Nat.mul_le_mul_left 112 h52))))); clear * - zz; omega
                    · rcases d237 with h53|h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 9 h50))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.add_le_add (Nat.mul_le_mul_left 18 h52) (Nat.mul_le_mul_left 4 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 112 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h50) (Nat.mul_le_mul_left 64 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h52) (Nat.mul_le_mul_left 8 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 77 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h19) (Nat.mul_le_mul_left 10 h26))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 55 h34) (Nat.mul_le_mul_left 16 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 66 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 44 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h52) (Nat.mul_le_mul_left 28 h53))))); clear * - zz; omega
                  · rcases d235 with h52|h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 36 h49))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.add_le_add (Nat.mul_le_mul_left 4 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 36 h49))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.add_le_add (Nat.mul_le_mul_left 4 h52) (Nat.mul_le_mul_left 18 h53))))); clear * - zz; omega
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h49) (Nat.mul_le_mul_left 13 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h52) (Nat.mul_le_mul_left 112 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 112 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h49) (Nat.mul_le_mul_left 13 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h52) (Nat.mul_le_mul_left 32 h53))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 77 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h26) (Nat.mul_le_mul_left 6 h30))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 55 h34) (Nat.mul_le_mul_left 16 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 66 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h39) (Nat.mul_le_mul_left 22 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h49) (Nat.mul_le_mul_left 28 h52))))); clear * - zz; omega
              · rcases d42 with h50|h50
                · rcases d235 with h51|h51|h51
                  · rcases d43 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 9 h49))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 9 h49))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 18 h53))))); clear * - zz; omega
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 36 h50))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h33) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 36 h50))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 18 h53))))); clear * - zz; omega
                  · rcases d43 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h49) (Nat.mul_le_mul_left 8 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h52) (Nat.mul_le_mul_left 112 h53))))); clear * - zz; omega
                      · rcases d172 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h49) (Nat.mul_le_mul_left 64 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h53) (Nat.mul_le_mul_left 16 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h33) (Nat.add_le_add (Nat.mul_le_mul_left 93 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 64 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h53) (Nat.mul_le_mul_left 13 h54))))); clear * - zz; omega
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h50) (Nat.mul_le_mul_left 8 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h52) (Nat.mul_le_mul_left 112 h53))))); clear * - zz; omega
                      · rcases d170 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h50) (Nat.mul_le_mul_left 21 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h53) (Nat.mul_le_mul_left 16 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h33) (Nat.add_le_add (Nat.mul_le_mul_left 93 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h50) (Nat.mul_le_mul_left 8 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h53) (Nat.mul_le_mul_left 13 h54))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 77 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h19) (Nat.mul_le_mul_left 10 h26))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 55 h34) (Nat.mul_le_mul_left 16 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 66 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h39) (Nat.mul_le_mul_left 22 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h50) (Nat.mul_le_mul_left 28 h51))))); clear * - zz; omega
                · rcases d40 with h51|h51
                  · rcases d233 with h52|h52|h52
                    · rcases d41 with h53|h53
                      · rcases d169 with h54|h54
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 9 h50))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h52) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 63 h55))))); clear * - zz; omega
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h53) (Nat.mul_le_mul_left 16 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h55) (Nat.mul_le_mul_left 128 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h50) (Nat.mul_le_mul_left 64 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h54) (Nat.mul_le_mul_left 48 h56))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 4 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.add_le_add (Nat.mul_le_mul_left 9 h54) (Nat.mul_le_mul_left 54 h55))))); clear * - zz; omega
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.add_le_add (Nat.mul_le_mul_left 9 h54) (Nat.mul_le_mul_left 18 h55))))); clear * - zz; omega
                      · rcases d1 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 36 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h52) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.mul_le_mul_left 63 h54))))); clear * - zz; omega
                        · rcases d0 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 4 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.add_le_add (Nat.mul_le_mul_left 18 h54) (Nat.mul_le_mul_left 63 h55))))); clear * - zz; omega
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 160 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h33) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 80 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h53) (Nat.mul_le_mul_left 64 h55))))); clear * - zz; omega
                    · rcases d41 with h53|h53
                      · rcases d1 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h50) (Nat.mul_le_mul_left 8 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h53) (Nat.mul_le_mul_left 112 h54))))); clear * - zz; omega
                        · rcases d169 with h55|h55
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h53) (Nat.mul_le_mul_left 48 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h55) (Nat.mul_le_mul_left 128 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h50) (Nat.mul_le_mul_left 64 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h55) (Nat.mul_le_mul_left 48 h56))))); clear * - zz; omega
                          · rcases d168 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 102 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 76 h38) (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.mul_le_mul_left 5 h52))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h53) (Nat.mul_le_mul_left 38 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h55) (Nat.mul_le_mul_left 6 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h33) (Nat.add_le_add (Nat.mul_le_mul_left 93 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h52) (Nat.mul_le_mul_left 64 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h54) (Nat.mul_le_mul_left 13 h56))))); clear * - zz; omega
                      · rcases d232 with h54|h54|h54
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 36 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.add_le_add (Nat.mul_le_mul_left 4 h54) (Nat.mul_le_mul_left 63 h55))))); clear * - zz; omega
                          · rcases d167 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 64 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h53) (Nat.mul_le_mul_left 48 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h56) (Nat.mul_le_mul_left 128 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h51) (Nat.mul_le_mul_left 21 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h56) (Nat.mul_le_mul_left 48 h57))))); clear * - zz; omega
                            · rcases d166 with h57|h57
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 36 h51) (Nat.mul_le_mul_left 4 h54))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.add_le_add (Nat.mul_le_mul_left 9 h56) (Nat.mul_le_mul_left 54 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 112 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 91 h38) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h51) (Nat.mul_le_mul_left 21 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h57) (Nat.mul_le_mul_left 53 h58))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 36 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h54) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.mul_le_mul_left 9 h57))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h51) (Nat.mul_le_mul_left 13 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 8 h54) (Nat.mul_le_mul_left 112 h55))))); clear * - zz; omega
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 64 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h53) (Nat.mul_le_mul_left 8 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h55) (Nat.mul_le_mul_left 112 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 160 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h33) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 80 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h53) (Nat.mul_le_mul_left 64 h56))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h19) (Nat.mul_le_mul_left 10 h26))) (Nat.add_le_add (Nat.mul_le_mul_left 22 h33) (Nat.add_le_add (Nat.mul_le_mul_left 11 h34) (Nat.mul_le_mul_left 16 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 66 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h39) (Nat.mul_le_mul_left 22 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h48) (Nat.mul_le_mul_left 28 h54))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h26) (Nat.mul_le_mul_left 6 h30))) (Nat.add_le_add (Nat.mul_le_mul_left 22 h33) (Nat.add_le_add (Nat.mul_le_mul_left 11 h34) (Nat.mul_le_mul_left 16 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 66 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h39) (Nat.mul_le_mul_left 22 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h48) (Nat.mul_le_mul_left 28 h52))))); clear * - zz; omega
                  · rcases d232 with h52|h52|h52
                    · rcases d39 with h53|h53
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 9 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h52) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.mul_le_mul_left 63 h54))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h51) (Nat.mul_le_mul_left 4 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.add_le_add (Nat.mul_le_mul_left 18 h54) (Nat.mul_le_mul_left 54 h55))))); clear * - zz; omega
                          · rcases d166 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h53) (Nat.mul_le_mul_left 48 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h56) (Nat.mul_le_mul_left 128 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h51) (Nat.mul_le_mul_left 64 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h56) (Nat.mul_le_mul_left 48 h57))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h52) (Nat.mul_le_mul_left 36 h53))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.add_le_add (Nat.mul_le_mul_left 9 h56) (Nat.mul_le_mul_left 54 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 139 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 80 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.mul_le_mul_left 64 h57))))); clear * - zz; omega
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h39) (Nat.mul_le_mul_left 9 h48))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h52) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.mul_le_mul_left 45 h54))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 21 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h48) (Nat.mul_le_mul_left 4 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.add_le_add (Nat.mul_le_mul_left 12 h54) (Nat.mul_le_mul_left 45 h55))))); clear * - zz; omega
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.mul_le_mul_left 4 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.add_le_add (Nat.mul_le_mul_left 9 h55) (Nat.mul_le_mul_left 45 h56))))); clear * - zz; omega
                            · rcases d164 with h57|h57
                              · rcases d74 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h33) (Nat.add_le_add (Nat.mul_le_mul_left 40 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h56) (Nat.mul_le_mul_left 40 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 75 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 53 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h48) (Nat.mul_le_mul_left 32 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h57) (Nat.mul_le_mul_left 21 h58))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 31 h33) (Nat.add_le_add (Nat.mul_le_mul_left 21 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 20 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h56) (Nat.mul_le_mul_left 21 h57))))); clear * - zz; omega
                    · rcases d39 with h53|h53
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h51) (Nat.mul_le_mul_left 8 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h53) (Nat.mul_le_mul_left 112 h54))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 32 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 13 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h52) (Nat.mul_le_mul_left 32 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h54) (Nat.mul_le_mul_left 96 h55))))); clear * - zz; omega
                          · rcases d166 with h56|h56
                            · rcases d76 with h57|h57
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 64 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h55) (Nat.mul_le_mul_left 16 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h57) (Nat.mul_le_mul_left 96 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 96 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h33) (Nat.add_le_add (Nat.mul_le_mul_left 64 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h51) (Nat.mul_le_mul_left 16 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h57) (Nat.mul_le_mul_left 48 h58))))); clear * - zz; omega
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 112 h34))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 86 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.add_le_add (Nat.mul_le_mul_left 5 h51) (Nat.mul_le_mul_left 64 h53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h55) (Nat.mul_le_mul_left 16 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h57) (Nat.mul_le_mul_left 112 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 112 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 91 h38) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h53) (Nat.mul_le_mul_left 11 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h57) (Nat.mul_le_mul_left 53 h58))))); clear * - zz; omega
                            · rcases d165 with h57|h57
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 102 h34))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 76 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.add_le_add (Nat.mul_le_mul_left 5 h52) (Nat.mul_le_mul_left 64 h53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 38 h55) (Nat.mul_le_mul_left 16 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h57) (Nat.mul_le_mul_left 102 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 112 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 91 h38) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h53) (Nat.mul_le_mul_left 21 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h57) (Nat.mul_le_mul_left 53 h58))))); clear * - zz; omega
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 3 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 93 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 8 h52))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h53) (Nat.mul_le_mul_left 32 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h57) (Nat.mul_le_mul_left 99 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 139 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 80 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h57) (Nat.mul_le_mul_left 64 h58))))); clear * - zz; omega
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 32 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h48) (Nat.mul_le_mul_left 8 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h53) (Nat.mul_le_mul_left 80 h54))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 112 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h34) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 24 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 210 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h42) (Nat.mul_le_mul_left 32 h48))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h52) (Nat.mul_le_mul_left 39 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h54) (Nat.mul_le_mul_left 240 h55))))); clear * - zz; omega
                          · rcases d164 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 32 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 16 h48))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h53) (Nat.mul_le_mul_left 32 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h56) (Nat.mul_le_mul_left 96 h57))))); clear * - zz; omega
                              · rcases d74 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h33) (Nat.add_le_add (Nat.mul_le_mul_left 40 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h57) (Nat.mul_le_mul_left 40 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 75 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 53 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 16 h48) (Nat.mul_le_mul_left 16 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h57) (Nat.mul_le_mul_left 21 h58))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 31 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h48) (Nat.mul_le_mul_left 44 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.mul_le_mul_left 99 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 99 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 31 h33) (Nat.add_le_add (Nat.mul_le_mul_left 21 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 20 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.mul_le_mul_left 44 h57))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h12) (Nat.add_le_add (Nat.mul_le_mul_left 6 h19) (Nat.mul_le_mul_left 10 h26))) (Nat.add_le_add (Nat.mul_le_mul_left 22 h33) (Nat.add_le_add (Nat.mul_le_mul_left 11 h34) (Nat.mul_le_mul_left 16 h35)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h36) (Nat.add_le_add (Nat.mul_le_mul_left 4 h37) (Nat.mul_le_mul_left 66 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h39) (Nat.mul_le_mul_left 22 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h48) (Nat.mul_le_mul_left 28 h52))))); clear * - zz; omega
            · rcases d114 with h49|h49
              · rcases d39 with h50|h50
                · rcases d232 with h51|h51|h51
                  · rcases d40 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 9 h48))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.mul_le_mul_left 54 h53))))); clear * - zz; omega
                      · rcases d166 with h54|h54
                        · rcases d0 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h48) (Nat.mul_le_mul_left 4 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.mul_le_mul_left 54 h55))))); clear * - zz; omega
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 112 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 91 h38) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h48) (Nat.mul_le_mul_left 69 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h54) (Nat.mul_le_mul_left 53 h55))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.mul_le_mul_left 6 h25)) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h37) (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.mul_le_mul_left 4 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.mul_le_mul_left 9 h54))))); clear * - zz; omega
                    · rcases d2 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h39) (Nat.mul_le_mul_left 36 h50))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 63 h53))))); clear * - zz; omega
                      · rcases d1 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h50) (Nat.mul_le_mul_left 4 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.mul_le_mul_left 54 h54))))); clear * - zz; omega
                        · rcases d0 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 36 h50) (Nat.mul_le_mul_left 4 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h54) (Nat.mul_le_mul_left 63 h55))))); clear * - zz; omega
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 139 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 80 h50) (Nat.mul_le_mul_left 64 h55))))); clear * - zz; omega
                  · rcases d40 with h52|h52
                    · rcases d1 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 3 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 93 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h48) (Nat.mul_le_mul_left 8 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h52) (Nat.mul_le_mul_left 99 h53))))); clear * - zz; omega
                      · rcases d0 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 3 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 93 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 13 h48))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 64 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h53) (Nat.mul_le_mul_left 99 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 139 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h48)) (Nat.add_le_add (Nat.mul_le_mul_left 80 h52) (Nat.mul_le_mul_left 64 h54))))); clear * - zz; omega
                    · rcases d2 with h53|h53
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 80 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h39) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h50) (Nat.mul_le_mul_left 8 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h52) (Nat.mul_le_mul_left 112 h53))))); clear * - zz; omega
                      · rcases d1 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 32 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 32 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 13 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h53) (Nat.mul_le_mul_left 96 h54))))); clear * - zz; omega
                        · rcases d166 with h55|h55
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 96 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 64 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h52) (Nat.mul_le_mul_left 48 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h55) (Nat.mul_le_mul_left 128 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 112 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 112 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 16 h48))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h50) (Nat.mul_le_mul_left 5 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h55) (Nat.mul_le_mul_left 48 h56))))); clear * - zz; omega
                          · rcases d165 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 102 h34))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 76 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h42) (Nat.add_le_add (Nat.mul_le_mul_left 64 h50) (Nat.mul_le_mul_left 5 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 38 h54) (Nat.mul_le_mul_left 16 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h56) (Nat.mul_le_mul_left 102 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 112 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 91 h38) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h50) (Nat.mul_le_mul_left 21 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 11 h56) (Nat.mul_le_mul_left 53 h57))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 3 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 93 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 64 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 32 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 13 h56) (Nat.mul_le_mul_left 99 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 139 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 80 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.mul_le_mul_left 64 h57))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 45 h12) (Nat.add_le_add (Nat.mul_le_mul_left 13 h26) (Nat.mul_le_mul_left 19 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h34) (Nat.add_le_add (Nat.mul_le_mul_left 10 h35) (Nat.mul_le_mul_left 4 h36)))) (Nat.add_le_add (Nat.add_le_add h37 (Nat.add_le_add (Nat.mul_le_mul_left 48 h38) (Nat.mul_le_mul_left 19 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 3 h41) (Nat.mul_le_mul_left 19 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 10 h50) (Nat.mul_le_mul_left 22 h51))))); clear * - zz; omega
                · rcases d232 with h51|h51|h51
                  · rcases d117 with h52|h52
                    · rcases d38 with h53|h53
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h40) (Nat.mul_le_mul_left 9 h50))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.mul_le_mul_left 54 h54))))); clear * - zz; omega
                        · rcases d1 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 18 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.mul_le_mul_left 4 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h53) (Nat.add_le_add (Nat.mul_le_mul_left 18 h54) (Nat.mul_le_mul_left 54 h55))))); clear * - zz; omega
                          · rcases d164 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 9 h50) (Nat.mul_le_mul_left 4 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h53) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.mul_le_mul_left 63 h57))))); clear * - zz; omega
                              · rcases d74 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h33) (Nat.add_le_add (Nat.mul_le_mul_left 40 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h57) (Nat.mul_le_mul_left 40 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 112 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 91 h38) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h53) (Nat.mul_le_mul_left 11 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 53 h57) (Nat.mul_le_mul_left 21 h58))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.mul_le_mul_left 36 h53))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.add_le_add (Nat.mul_le_mul_left 9 h56) (Nat.mul_le_mul_left 54 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 139 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 80 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.mul_le_mul_left 64 h57))))); clear * - zz; omega
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 21 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 12 h40) (Nat.mul_le_mul_left 4 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 6 h52) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.mul_le_mul_left 45 h54))))); clear * - zz; omega
                        · rcases d72 with h55|h55
                          · rcases d1 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 21 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.mul_le_mul_left 6 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.add_le_add (Nat.mul_le_mul_left 12 h54) (Nat.mul_le_mul_left 45 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.mul_le_mul_left 9 h53))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.add_le_add (Nat.mul_le_mul_left 18 h56) (Nat.mul_le_mul_left 45 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 135 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 37 h33) (Nat.mul_le_mul_left 41 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h55) (Nat.mul_le_mul_left 74 h57))))); clear * - zz; omega
                          · rcases d1 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 12 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.mul_le_mul_left 6 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h54) (Nat.add_le_add (Nat.mul_le_mul_left 9 h55) (Nat.mul_le_mul_left 36 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.mul_le_mul_left 9 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h55) (Nat.add_le_add (Nat.mul_le_mul_left 9 h56) (Nat.mul_le_mul_left 36 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h55) (Nat.mul_le_mul_left 52 h57))))); clear * - zz; omega
                    · rcases d205 with h53|h53
                      · rcases d37 with h54|h54
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 18 h40) (Nat.mul_le_mul_left 4 h51))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.add_le_add (Nat.mul_le_mul_left 18 h54) (Nat.mul_le_mul_left 45 h55))))); clear * - zz; omega
                          · rcases d1 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 27 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.mul_le_mul_left 9 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 18 h54) (Nat.add_le_add (Nat.mul_le_mul_left 18 h55) (Nat.mul_le_mul_left 45 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.mul_le_mul_left 2 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 54 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.mul_le_mul_left 9 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h54) (Nat.add_le_add (Nat.mul_le_mul_left 18 h56) (Nat.mul_le_mul_left 54 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 155 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 109 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 88 h54) (Nat.mul_le_mul_left 74 h57))))); clear * - zz; omega
                        · rcases d36 with h55|h55
                          · rcases d2 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 228 h25) (Nat.add_le_add (Nat.mul_le_mul_left 118 h27) (Nat.mul_le_mul_left 1152 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 41 h36) (Nat.add_le_add (Nat.mul_le_mul_left 136 h37) (Nat.mul_le_mul_left 1926 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 576 h40) (Nat.add_le_add (Nat.mul_le_mul_left 198 h42) (Nat.mul_le_mul_left 144 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h51) (Nat.mul_le_mul_left 144 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 477 h54) (Nat.mul_le_mul_left 2304 h56))))); clear * - zz; omega
                            · rcases d115 with h57|h57
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 564 h25) (Nat.add_le_add (Nat.mul_le_mul_left 230 h27) (Nat.mul_le_mul_left 2448 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 97 h36) (Nat.add_le_add (Nat.mul_le_mul_left 248 h37) (Nat.mul_le_mul_left 4086 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 144 h41) (Nat.add_le_add (Nat.mul_le_mul_left 198 h42) (Nat.mul_le_mul_left 352 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 981 h54) (Nat.mul_le_mul_left 1584 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 576 h57) (Nat.mul_le_mul_left 5040 h58))))); clear * - zz; omega
                                · rcases d70 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 135 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 37 h33) (Nat.mul_le_mul_left 41 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 74 h58) (Nat.mul_le_mul_left 44 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 52 h58) (Nat.mul_le_mul_left 24 h59))))); clear * - zz; omega
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 21 h27) (Nat.mul_le_mul_left 11 h29))) (Nat.add_le_add (Nat.mul_le_mul_left 129 h33) (Nat.add_le_add (Nat.mul_le_mul_left 26 h37) (Nat.mul_le_mul_left 297 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 51 h41) (Nat.add_le_add (Nat.mul_le_mul_left 66 h42) h51)) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 39 h55) (Nat.mul_le_mul_left 192 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 63 h57) (Nat.mul_le_mul_left 309 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h57) (Nat.mul_le_mul_left 52 h58))))); clear * - zz; omega
                          · rcases d2 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h25) (Nat.add_le_add (Nat.mul_le_mul_left 39 h27) (Nat.mul_le_mul_left 41 h29))) (Nat.add_le_add (Nat.mul_le_mul_left 264 h33) (Nat.add_le_add (Nat.mul_le_mul_left 38 h37) (Nat.mul_le_mul_left 426 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 132 h40) (Nat.add_le_add (Nat.mul_le_mul_left 30 h42) (Nat.mul_le_mul_left 33 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 43 h51) (Nat.mul_le_mul_left 33 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 117 h55) (Nat.mul_le_mul_left 528 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 105 h25) (Nat.add_le_add (Nat.mul_le_mul_left 81 h27) (Nat.mul_le_mul_left 97 h29))) (Nat.add_le_add (Nat.mul_le_mul_left 561 h33) (Nat.add_le_add (Nat.mul_le_mul_left 73 h37) (Nat.mul_le_mul_left 900 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 33 h41) (Nat.add_le_add (Nat.mul_le_mul_left 9 h42) (Nat.mul_le_mul_left 132 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 113 h51) (Nat.mul_le_mul_left 243 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 363 h56) (Nat.mul_le_mul_left 1155 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 330 h12) (Nat.add_le_add (Nat.mul_le_mul_left 8 h25) (Nat.mul_le_mul_left 20 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h29) (Nat.add_le_add (Nat.mul_le_mul_left 143 h33) (Nat.mul_le_mul_left 24 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 276 h38) (Nat.add_le_add (Nat.mul_le_mul_left 44 h41) (Nat.mul_le_mul_left 56 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h49) (Nat.mul_le_mul_left 4 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h55) (Nat.mul_le_mul_left 121 h57))))); clear * - zz; omega
                      · rcases d204 with h54|h54
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 12 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 12 h40) (Nat.mul_le_mul_left 6 h49))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 9 h53) (Nat.mul_le_mul_left 36 h55))))); clear * - zz; omega
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 51 h25) (Nat.add_le_add (Nat.mul_le_mul_left 81 h27) (Nat.mul_le_mul_left 61 h29))) (Nat.add_le_add (Nat.mul_le_mul_left 453 h33) (Nat.add_le_add (Nat.mul_le_mul_left 91 h37) (Nat.mul_le_mul_left 1062 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 141 h41) (Nat.add_le_add (Nat.mul_le_mul_left 171 h42) (Nat.mul_le_mul_left 78 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41 h51) (Nat.mul_le_mul_left 243 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 579 h55) (Nat.mul_le_mul_left 1047 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h53) (Nat.mul_le_mul_left 52 h56))))); clear * - zz; omega
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 12 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 12 h40) (Nat.mul_le_mul_left 6 h49))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h51) (Nat.add_le_add (Nat.mul_le_mul_left 9 h54) (Nat.mul_le_mul_left 36 h55))))); clear * - zz; omega
                          · rcases d0 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 51 h25) (Nat.add_le_add (Nat.mul_le_mul_left 81 h27) (Nat.mul_le_mul_left 61 h29))) (Nat.add_le_add (Nat.mul_le_mul_left 453 h33) (Nat.add_le_add (Nat.mul_le_mul_left 91 h37) (Nat.mul_le_mul_left 1062 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 141 h41) (Nat.add_le_add (Nat.mul_le_mul_left 171 h42) (Nat.mul_le_mul_left 78 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 41 h51) (Nat.mul_le_mul_left 243 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 579 h55) (Nat.mul_le_mul_left 1047 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h54) (Nat.mul_le_mul_left 52 h56))))); clear * - zz; omega
                  · rcases d207 with h52|h52
                    · rcases d118 with h53|h53
                      · rcases d38 with h54|h54
                        · rcases d2 with h55|h55
                          · rcases (show j ≤ 8 ∨ 9 ≤ j by clear * - j; omega) with h56|h56
                            · rcases (show m ≤ 22 ∨ 23 ≤ m by clear * - m; omega) with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 32 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 76 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h40) (Nat.mul_le_mul_left 10 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h51) (Nat.mul_le_mul_left 32 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 96 h55) (Nat.mul_le_mul_left 6 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 24 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 24 h34) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 52 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h40) (Nat.add_le_add (Nat.mul_le_mul_left 10 h50) (Nat.mul_le_mul_left 5 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h54) (Nat.mul_le_mul_left 72 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h56) (Nat.mul_le_mul_left 6 h57))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h25 (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 9 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 9 h34) (Nat.add_le_add (Nat.mul_le_mul_left 3 h37) (Nat.mul_le_mul_left 19 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h40) (Nat.add_le_add (Nat.mul_le_mul_left 3 h42) (Nat.mul_le_mul_left 4 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h51) (Nat.mul_le_mul_left 9 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 27 h55) (Nat.mul_le_mul_left 2 h56))))); clear * - zz; omega
                          · rcases d1 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 32 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 13 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 32 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h55) (Nat.mul_le_mul_left 96 h56))))); clear * - zz; omega
                            · rcases d164 with h57|h57
                              · rcases d74 with h58|h58
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 16 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 64 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h50))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h56) (Nat.mul_le_mul_left 16 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h58) (Nat.mul_le_mul_left 96 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h33) (Nat.add_le_add (Nat.mul_le_mul_left 40 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h50)) (Nat.add_le_add (Nat.mul_le_mul_left 40 h58) (Nat.mul_le_mul_left 64 h59))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 112 h34))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 91 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 69 h54))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 53 h56) (Nat.mul_le_mul_left 11 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h58) (Nat.mul_le_mul_left 117 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 117 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 112 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 91 h38) (Nat.add_le_add (Nat.mul_le_mul_left 5 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 69 h54) (Nat.mul_le_mul_left 11 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h58) (Nat.mul_le_mul_left 53 h59))))); clear * - zz; omega
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 11 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h54) (Nat.mul_le_mul_left 64 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h57) (Nat.mul_le_mul_left 139 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 139 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 80 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h57) (Nat.mul_le_mul_left 64 h58))))); clear * - zz; omega
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 112 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h34) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 24 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 210 h38) (Nat.add_le_add (Nat.mul_le_mul_left 64 h40) (Nat.mul_le_mul_left 18 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 24 h51) (Nat.mul_le_mul_left 32 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 39 h54) (Nat.mul_le_mul_left 240 h55))))); clear * - zz; omega
                          · rcases d1 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h25) (Nat.add_le_add (Nat.mul_le_mul_left 78 h27) (Nat.mul_le_mul_left 544 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h36) (Nat.add_le_add (Nat.mul_le_mul_left 104 h37) (Nat.mul_le_mul_left 974 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h41) (Nat.add_le_add (Nat.mul_le_mul_left 110 h42) (Nat.mul_le_mul_left 88 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 128 h53) (Nat.mul_le_mul_left 185 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 352 h55) (Nat.mul_le_mul_left 1120 h56))))); clear * - zz; omega
                            · rcases d162 with h57|h57
                              · rcases d163 with h58|h58
                                · rcases d72 with h59|h59
                                  · rcases d73 with h60|h60
                                    · rcases d0 with h61|h61
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 32 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 40 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h54) (Nat.mul_le_mul_left 64 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 40 h60) (Nat.mul_le_mul_left 120 h61))))); clear * - zz; omega
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 120 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h33) (Nat.add_le_add (Nat.mul_le_mul_left 40 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 40 h60) (Nat.mul_le_mul_left 64 h61))))); clear * - zz; omega
                                    · rcases d0 with h61|h61
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 11 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 53 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 16 h53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h56) (Nat.mul_le_mul_left 16 h58)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h60) (Nat.mul_le_mul_left 75 h61))))); clear * - zz; omega
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 65 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 44 h59)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h60) (Nat.mul_le_mul_left 74 h61))))); clear * - zz; omega
                                  · rcases d0 with h60|h60
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 11 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 53 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 16 h53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h56) (Nat.mul_le_mul_left 16 h58)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h59) (Nat.mul_le_mul_left 75 h60))))); clear * - zz; omega
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 81 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 10 h33) (Nat.mul_le_mul_left 61 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 94 h38) (Nat.mul_le_mul_left 26 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 17 h53) (Nat.mul_le_mul_left 20 h58)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h59) (Nat.mul_le_mul_left 37 h60))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 31 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h53) (Nat.mul_le_mul_left 44 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h58) (Nat.mul_le_mul_left 99 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h58) (Nat.mul_le_mul_left 52 h59))))); clear * - zz; omega
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 31 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h53) (Nat.mul_le_mul_left 44 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h57) (Nat.mul_le_mul_left 99 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h57) (Nat.mul_le_mul_left 52 h58))))); clear * - zz; omega
                      · rcases d38 with h54|h54
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 19 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h40) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 13 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h54) (Nat.mul_le_mul_left 83 h55))))); clear * - zz; omega
                          · rcases d1 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 19 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 8 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 13 h53) (Nat.mul_le_mul_left 32 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h55) (Nat.mul_le_mul_left 83 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 11 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h53) (Nat.mul_le_mul_left 80 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h56) (Nat.mul_le_mul_left 139 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 139 h12) (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 11 h33) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) h36))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 16 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 21 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 80 h54) (Nat.mul_le_mul_left 64 h57))))); clear * - zz; omega
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 128 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 24 h37) (Nat.mul_le_mul_left 242 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h40) (Nat.add_le_add (Nat.mul_le_mul_left 50 h42) (Nat.mul_le_mul_left 8 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h52) (Nat.mul_le_mul_left 16 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 39 h54) (Nat.mul_le_mul_left 256 h55))))); clear * - zz; omega
                          · rcases d37 with h56|h56
                            · rcases d1 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 160 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 24 h37) (Nat.mul_le_mul_left 274 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h41) (Nat.add_le_add (Nat.mul_le_mul_left 50 h42) (Nat.mul_le_mul_left 8 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h54) (Nat.mul_le_mul_left 160 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h56) (Nat.mul_le_mul_left 352 h57))))); clear * - zz; omega
                              · rcases d72 with h58|h58
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 11 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 61 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h53) (Nat.mul_le_mul_left 64 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 40 h58) (Nat.mul_le_mul_left 99 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 65 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h58) (Nat.mul_le_mul_left 74 h59))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 11 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 101 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h56) (Nat.mul_le_mul_left 64 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h58) (Nat.mul_le_mul_left 139 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 155 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 109 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 88 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h58) (Nat.mul_le_mul_left 74 h59))))); clear * - zz; omega
                            · rcases d161 with h57|h57
                              · rcases d36 with h58|h58
                                · rcases d1 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 48 h33))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 86 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.add_le_add (Nat.mul_le_mul_left 8 h52) (Nat.mul_le_mul_left 32 h55))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.add_le_add (Nat.mul_le_mul_left 8 h57) (Nat.mul_le_mul_left 96 h59))))); clear * - zz; omega
                                  · rcases d0 with h60|h60
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h33) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 16 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.add_le_add (Nat.mul_le_mul_left 16 h59) (Nat.mul_le_mul_left 96 h60))))); clear * - zz; omega
                                    · rcases d70 with h61|h61
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 135 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 37 h33) (Nat.mul_le_mul_left 41 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 74 h60) (Nat.mul_le_mul_left 44 h61))))); clear * - zz; omega
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 423 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h25) (Nat.mul_le_mul_left 40 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h29) (Nat.add_le_add (Nat.mul_le_mul_left 153 h33) (Nat.mul_le_mul_left 105 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 h37) (Nat.add_le_add (Nat.mul_le_mul_left 482 h38) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 130 h42) (Nat.mul_le_mul_left 88 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 106 h60) (Nat.mul_le_mul_left 120 h61))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 48 h33))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 86 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.add_le_add (Nat.mul_le_mul_left 8 h52) (Nat.mul_le_mul_left 32 h55))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h57) (Nat.add_le_add (Nat.mul_le_mul_left 21 h58) (Nat.mul_le_mul_left 96 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1068 h12) (Nat.add_le_add (Nat.mul_le_mul_left 20 h25) (Nat.mul_le_mul_left 80 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 40 h29) (Nat.add_le_add (Nat.mul_le_mul_left 528 h33) (Nat.mul_le_mul_left 100 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 952 h38) (Nat.add_le_add (Nat.mul_le_mul_left 12 h41) (Nat.mul_le_mul_left 260 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 173 h52) (Nat.mul_le_mul_left 15 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 240 h58) (Nat.mul_le_mul_left 206 h59))))); clear * - zz; omega
                              · rcases d70 with h58|h58
                                · rcases d1 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 128 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 24 h37) (Nat.mul_le_mul_left 242 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 h42) (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 32 h52))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h55) (Nat.mul_le_mul_left 39 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h57) (Nat.mul_le_mul_left 256 h59))))); clear * - zz; omega
                                  · rcases d0 with h60|h60
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h33) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 16 h52))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.add_le_add (Nat.mul_le_mul_left 16 h59) (Nat.mul_le_mul_left 96 h60))))); clear * - zz; omega
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 65 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h58) (Nat.mul_le_mul_left 74 h60))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 39 h33))) (Nat.add_le_add h34 (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 94 h38) (Nat.add_le_add (Nat.mul_le_mul_left 8 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h52) (Nat.mul_le_mul_left 40 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h58) (Nat.mul_le_mul_left 87 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 423 h12) (Nat.add_le_add (Nat.mul_le_mul_left 10 h25) (Nat.mul_le_mul_left 40 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h29) (Nat.add_le_add (Nat.mul_le_mul_left 153 h33) (Nat.mul_le_mul_left 105 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 h37) (Nat.add_le_add (Nat.mul_le_mul_left 482 h38) (Nat.mul_le_mul_left 12 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 130 h42) (Nat.mul_le_mul_left 88 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 120 h58) (Nat.mul_le_mul_left 106 h59))))); clear * - zz; omega
                    · rcases d205 with h53|h53
                      · rcases d206 with h54|h54
                        · rcases d2 with h55|h55
                          · rcases d37 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 19 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 45 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 70 h38) (Nat.add_le_add (Nat.mul_le_mul_left 32 h40) (Nat.mul_le_mul_left 6 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 13 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 83 h55) (Nat.mul_le_mul_left 32 h56))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h33) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h39) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h54) (Nat.add_le_add (Nat.mul_le_mul_left 96 h55) (Nat.mul_le_mul_left 21 h56))))); clear * - zz; omega
                          · rcases d37 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 43 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h52) (Nat.mul_le_mul_left 64 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h56) (Nat.mul_le_mul_left 107 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 155 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 109 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 88 h56) (Nat.mul_le_mul_left 74 h57))))); clear * - zz; omega
                            · rcases d36 with h57|h57
                              · rcases d1 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 160 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 24 h37) (Nat.mul_le_mul_left 274 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h41) (Nat.add_le_add (Nat.mul_le_mul_left 50 h42) (Nat.mul_le_mul_left 8 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 160 h55) (Nat.mul_le_mul_left 55 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 64 h57) (Nat.mul_le_mul_left 352 h58))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 176 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 24 h37) (Nat.mul_le_mul_left 306 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h41) (Nat.add_le_add (Nat.mul_le_mul_left 66 h42) (Nat.mul_le_mul_left 160 h55))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h56) (Nat.mul_le_mul_left 80 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h58) (Nat.mul_le_mul_left 400 h59))))); clear * - zz; omega
                                  · rcases d115 with h60|h60
                                    · rcases d70 with h61|h61
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 135 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 37 h33) (Nat.mul_le_mul_left 41 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 74 h59) (Nat.mul_le_mul_left 44 h61))))); clear * - zz; omega
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 52 h59)) (Nat.add_le_add (Nat.mul_le_mul_left 22 h60) (Nat.mul_le_mul_left 24 h61))))); clear * - zz; omega
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 52 h59) (Nat.mul_le_mul_left 24 h60))))); clear * - zz; omega
                              · rcases d70 with h58|h58
                                · rcases d160 with h59|h59
                                  · rcases d1 with h60|h60
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 48 h33))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 86 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.add_le_add (Nat.mul_le_mul_left 8 h54) (Nat.mul_le_mul_left 32 h55))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h57) (Nat.add_le_add (Nat.mul_le_mul_left 8 h59) (Nat.mul_le_mul_left 96 h60))))); clear * - zz; omega
                                    · rcases d0 with h61|h61
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.mul_le_mul_left 6 h27)) (Nat.add_le_add (Nat.mul_le_mul_left 48 h33) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 86 h38) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 16 h54))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h57) (Nat.add_le_add (Nat.mul_le_mul_left 16 h60) (Nat.mul_le_mul_left 96 h61))))); clear * - zz; omega
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 135 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 37 h33) (Nat.mul_le_mul_left 41 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h58) (Nat.mul_le_mul_left 74 h61))))); clear * - zz; omega
                                  · rcases d0 with h60|h60
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 40 h33))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 94 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h41) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 8 h54))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h55) h57) (Nat.add_le_add (Nat.mul_le_mul_left 20 h59) (Nat.mul_le_mul_left 88 h60))))); clear * - zz; omega
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 65 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 44 h58)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h59) (Nat.mul_le_mul_left 74 h60))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 40 h33))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 94 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h41) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 8 h54))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h55) h57) (Nat.add_le_add (Nat.mul_le_mul_left 20 h58) (Nat.mul_le_mul_left 88 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h58) (Nat.mul_le_mul_left 52 h59))))); clear * - zz; omega
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 89 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 39 h34) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 24 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 242 h38) (Nat.add_le_add (Nat.mul_le_mul_left 64 h40) (Nat.mul_le_mul_left 50 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h51) (Nat.mul_le_mul_left 32 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 55 h54) (Nat.mul_le_mul_left 217 h55))))); clear * - zz; omega
                          · rcases d36 with h56|h56
                            · rcases d37 with h57|h57
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 43 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 5 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.add_le_add (Nat.mul_le_mul_left 16 h41) (Nat.mul_le_mul_left 22 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h54) (Nat.mul_le_mul_left 64 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h57) (Nat.mul_le_mul_left 107 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 155 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 109 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 88 h57) (Nat.mul_le_mul_left 74 h58))))); clear * - zz; omega
                              · rcases d115 with h58|h58
                                · rcases d1 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 160 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 24 h37) (Nat.mul_le_mul_left 274 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h41) (Nat.add_le_add (Nat.mul_le_mul_left 50 h42) (Nat.mul_le_mul_left 8 h51))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 160 h55) (Nat.mul_le_mul_left 64 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 55 h57) (Nat.mul_le_mul_left 352 h59))))); clear * - zz; omega
                                  · rcases d0 with h60|h60
                                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 176 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.add_le_add (Nat.mul_le_mul_left 24 h37) (Nat.mul_le_mul_left 306 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h41) (Nat.add_le_add (Nat.mul_le_mul_left 66 h42) (Nat.mul_le_mul_left 160 h55))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 80 h56) (Nat.mul_le_mul_left 63 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h59) (Nat.mul_le_mul_left 400 h60))))); clear * - zz; omega
                                    · rcases d70 with h61|h61
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 13 h33) (Nat.mul_le_mul_left 65 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 24 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 74 h60) (Nat.mul_le_mul_left 44 h61))))); clear * - zz; omega
                                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h58)) (Nat.add_le_add (Nat.mul_le_mul_left 52 h60) (Nat.mul_le_mul_left 24 h61))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 9 h25) (Nat.add_le_add (Nat.mul_le_mul_left 26 h27) (Nat.mul_le_mul_left 10 h29))) (Nat.add_le_add (Nat.mul_le_mul_left 168 h33) (Nat.add_le_add h36 (Nat.mul_le_mul_left 33 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 387 h38) (Nat.add_le_add (Nat.mul_le_mul_left 66 h41) (Nat.mul_le_mul_left 87 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 249 h55) (Nat.mul_le_mul_left 51 h56)) (Nat.add_le_add (Nat.mul_le_mul_left 81 h58) (Nat.mul_le_mul_left 402 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h58) (Nat.mul_le_mul_left 52 h59))))); clear * - zz; omega
                            · rcases d160 with h57|h57
                              · rcases d115 with h58|h58
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 60 h25) (Nat.add_le_add (Nat.mul_le_mul_left 90 h27) (Nat.mul_le_mul_left 736 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 15 h36) (Nat.add_le_add (Nat.mul_le_mul_left 120 h37) (Nat.mul_le_mul_left 1354 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 64 h41) (Nat.add_le_add (Nat.mul_le_mul_left 330 h42) (Nat.mul_le_mul_left 704 h55))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 315 h56) (Nat.mul_le_mul_left 176 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 80 h58) (Nat.mul_le_mul_left 1536 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1062 h12) (Nat.add_le_add (Nat.mul_le_mul_left 16 h25) (Nat.mul_le_mul_left 64 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 32 h29) (Nat.add_le_add (Nat.mul_le_mul_left 457 h33) (Nat.mul_le_mul_left 80 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 900 h38) (Nat.add_le_add (Nat.mul_le_mul_left 148 h41) (Nat.mul_le_mul_left 208 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 192 h56) (Nat.mul_le_mul_left 12 h57)) (Nat.add_le_add (Nat.mul_le_mul_left 173 h58) (Nat.mul_le_mul_left 407 h59))))); clear * - zz; omega
                                · rcases d0 with h59|h59
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 48 h33))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 86 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.add_le_add (Nat.mul_le_mul_left 8 h53) (Nat.mul_le_mul_left 32 h55))) (Nat.add_le_add (Nat.mul_le_mul_left 21 h56) (Nat.add_le_add (Nat.mul_le_mul_left 8 h57) (Nat.mul_le_mul_left 96 h59))))); clear * - zz; omega
                                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h58) (Nat.mul_le_mul_left 52 h59))))); clear * - zz; omega
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 40 h33))) (Nat.add_le_add h36 (Nat.add_le_add (Nat.mul_le_mul_left 8 h37) (Nat.mul_le_mul_left 94 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h41) (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 8 h53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h55) h56) (Nat.add_le_add (Nat.mul_le_mul_left 20 h57) (Nat.mul_le_mul_left 88 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h57) (Nat.mul_le_mul_left 52 h58))))); clear * - zz; omega
                      · rcases d228 with h54|h54|h54
                        · rcases d204 with h55|h55
                          · rcases d2 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h25) (Nat.add_le_add (Nat.mul_le_mul_left 70 h27) (Nat.mul_le_mul_left 387 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 189 h34) (Nat.add_le_add (Nat.mul_le_mul_left 17 h36) (Nat.mul_le_mul_left 88 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1062 h38) (Nat.add_le_add (Nat.mul_le_mul_left 288 h40) (Nat.mul_le_mul_left 198 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 261 h53) (Nat.mul_le_mul_left 32 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 144 h55) (Nat.mul_le_mul_left 963 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 h25) (Nat.add_le_add (Nat.mul_le_mul_left 266 h27) (Nat.mul_le_mul_left 1944 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 61 h36) (Nat.add_le_add (Nat.mul_le_mul_left 338 h37) (Nat.mul_le_mul_left 4572 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 576 h41) (Nat.add_le_add (Nat.mul_le_mul_left 792 h42) (Nat.mul_le_mul_left 342 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 981 h53) (Nat.mul_le_mul_left 100 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 2412 h56) (Nat.mul_le_mul_left 4464 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h53) (Nat.mul_le_mul_left 52 h57))))); clear * - zz; omega
                          · rcases d203 with h56|h56
                            · rcases d2 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h25) (Nat.add_le_add (Nat.mul_le_mul_left 70 h27) (Nat.mul_le_mul_left 387 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 189 h34) (Nat.add_le_add (Nat.mul_le_mul_left 17 h36) (Nat.mul_le_mul_left 88 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1062 h38) (Nat.add_le_add (Nat.mul_le_mul_left 288 h40) (Nat.mul_le_mul_left 198 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h54) (Nat.mul_le_mul_left 261 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 144 h56) (Nat.mul_le_mul_left 963 h57))))); clear * - zz; omega
                              · rcases d0 with h58|h58
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 h25) (Nat.add_le_add (Nat.mul_le_mul_left 266 h27) (Nat.mul_le_mul_left 1944 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 61 h36) (Nat.add_le_add (Nat.mul_le_mul_left 338 h37) (Nat.mul_le_mul_left 4572 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 576 h41) (Nat.add_le_add (Nat.mul_le_mul_left 792 h42) (Nat.mul_le_mul_left 342 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h54) (Nat.mul_le_mul_left 981 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 2412 h57) (Nat.mul_le_mul_left 4464 h58))))); clear * - zz; omega
                                · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h55) (Nat.mul_le_mul_left 52 h58))))); clear * - zz; omega
                            · rcases d2 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h25) (Nat.add_le_add (Nat.mul_le_mul_left 2 h27) (Nat.mul_le_mul_left 12 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 12 h34) (Nat.add_le_add h36 (Nat.mul_le_mul_left 2 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 36 h38) (Nat.add_le_add (Nat.mul_le_mul_left 12 h40) (Nat.mul_le_mul_left 6 h49))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h54) (Nat.add_le_add (Nat.mul_le_mul_left 9 h56) (Nat.mul_le_mul_left 36 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4464 h12) (Nat.add_le_add (Nat.mul_le_mul_left 294 h25) (Nat.mul_le_mul_left 266 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 1944 h33) (Nat.add_le_add (Nat.mul_le_mul_left 61 h36) (Nat.mul_le_mul_left 338 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4572 h38) (Nat.add_le_add (Nat.mul_le_mul_left 576 h41) (Nat.mul_le_mul_left 792 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 342 h49) (Nat.mul_le_mul_left 100 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 981 h56) (Nat.mul_le_mul_left 2412 h57))))); clear * - zz; omega
                        · rcases d204 with h55|h55
                          · rcases d2 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 89 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 39 h34) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 24 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 242 h38) (Nat.add_le_add (Nat.mul_le_mul_left 64 h40) (Nat.mul_le_mul_left 50 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h53) (Nat.mul_le_mul_left 8 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h55) (Nat.mul_le_mul_left 217 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 78 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.add_le_add (Nat.mul_le_mul_left 16 h37) (Nat.mul_le_mul_left 184 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h41) (Nat.add_le_add (Nat.mul_le_mul_left 34 h42) (Nat.mul_le_mul_left 14 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 37 h53) (Nat.mul_le_mul_left 5 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 94 h56) (Nat.mul_le_mul_left 178 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h53) (Nat.mul_le_mul_left 52 h57))))); clear * - zz; omega
                          · rcases d2 with h56|h56
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 73 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 55 h34) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 24 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 210 h38) (Nat.add_le_add (Nat.mul_le_mul_left 64 h40) (Nat.mul_le_mul_left 18 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 32 h49) (Nat.mul_le_mul_left 24 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 39 h55) (Nat.mul_le_mul_left 201 h56))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 78 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.add_le_add (Nat.mul_le_mul_left 16 h37) (Nat.mul_le_mul_left 184 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h41) (Nat.add_le_add (Nat.mul_le_mul_left 34 h42) (Nat.mul_le_mul_left 14 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h54) (Nat.mul_le_mul_left 37 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 94 h56) (Nat.mul_le_mul_left 178 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 111 h12) (Nat.add_le_add (Nat.mul_le_mul_left 2 h25) (Nat.mul_le_mul_left 8 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 4 h29) (Nat.add_le_add (Nat.mul_le_mul_left 35 h33) (Nat.mul_le_mul_left 21 h34)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 10 h37) (Nat.add_le_add (Nat.mul_le_mul_left 114 h38) (Nat.mul_le_mul_left 20 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 26 h42) (Nat.mul_le_mul_left 22 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 24 h55) (Nat.mul_le_mul_left 52 h57))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 385 h12) (Nat.add_le_add (Nat.mul_le_mul_left 26 h19) (Nat.mul_le_mul_left 91 h26))) (Nat.add_le_add (Nat.mul_le_mul_left 187 h33) (Nat.add_le_add (Nat.mul_le_mul_left 106 h35) (Nat.mul_le_mul_left 32 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h37) (Nat.add_le_add (Nat.mul_le_mul_left 462 h38) (Nat.mul_le_mul_left 121 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h41) (Nat.mul_le_mul_left 165 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h49) (Nat.mul_le_mul_left 202 h54))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 385 h12) (Nat.add_le_add (Nat.mul_le_mul_left 91 h26) (Nat.mul_le_mul_left 26 h30))) (Nat.add_le_add (Nat.mul_le_mul_left 187 h33) (Nat.add_le_add (Nat.mul_le_mul_left 106 h35) (Nat.mul_le_mul_left 32 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h37) (Nat.add_le_add (Nat.mul_le_mul_left 462 h38) (Nat.mul_le_mul_left 121 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 11 h41) (Nat.mul_le_mul_left 165 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 44 h49) (Nat.mul_le_mul_left 202 h51))))); clear * - zz; omega
              · rcases d98 with h50|h50
                · rcases d196 with h51|h51
                  · rcases d201 with h52|h52
                    · rcases d228 with h53|h53|h53
                      · rcases d203 with h54|h54
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h25) (Nat.add_le_add (Nat.mul_le_mul_left 70 h27) (Nat.mul_le_mul_left 387 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 189 h34) (Nat.add_le_add (Nat.mul_le_mul_left 17 h36) (Nat.mul_le_mul_left 88 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1062 h38) (Nat.add_le_add (Nat.mul_le_mul_left 288 h40) (Nat.mul_le_mul_left 198 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 261 h49) (Nat.mul_le_mul_left 32 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 144 h54) (Nat.mul_le_mul_left 963 h55))))); clear * - zz; omega
                          · rcases d113 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 h25) (Nat.add_le_add (Nat.mul_le_mul_left 266 h27) (Nat.mul_le_mul_left 1944 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 61 h36) (Nat.add_le_add (Nat.mul_le_mul_left 338 h37) (Nat.mul_le_mul_left 4572 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 576 h41) (Nat.add_le_add (Nat.mul_le_mul_left 792 h42) (Nat.mul_le_mul_left 981 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 100 h53) (Nat.mul_le_mul_left 2412 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 342 h56) (Nat.mul_le_mul_left 4464 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h2) (Nat.add_le_add (Nat.mul_le_mul_left 222 h12) (Nat.mul_le_mul_left 4 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.mul_le_mul_left 91 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h37) (Nat.add_le_add (Nat.mul_le_mul_left 228 h38) (Nat.mul_le_mul_left 40 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h42) (Nat.mul_le_mul_left 48 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 23 h56) (Nat.mul_le_mul_left 125 h57))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h25) (Nat.add_le_add (Nat.mul_le_mul_left 82 h27) (Nat.mul_le_mul_left 8 h29))) (Nat.add_le_add (Nat.mul_le_mul_left 522 h33) (Nat.add_le_add (Nat.mul_le_mul_left 11 h36) (Nat.mul_le_mul_left 108 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1248 h38) (Nat.add_le_add (Nat.mul_le_mul_left 114 h41) (Nat.mul_le_mul_left 294 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h54) (Nat.mul_le_mul_left 546 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 279 h56) (Nat.mul_le_mul_left 1158 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 105 h2) (Nat.add_le_add (Nat.mul_le_mul_left 243 h12) (Nat.mul_le_mul_left 5 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h27) (Nat.add_le_add (Nat.mul_le_mul_left 10 h29) (Nat.mul_le_mul_left 108 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 25 h37) (Nat.add_le_add (Nat.mul_le_mul_left 262 h38) (Nat.mul_le_mul_left 27 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 65 h42) (Nat.mul_le_mul_left 23 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h56) (Nat.mul_le_mul_left 116 h57))))); clear * - zz; omega
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 39 h33))) (Nat.add_le_add h34 (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 94 h38) (Nat.add_le_add (Nat.mul_le_mul_left 40 h40) (Nat.mul_le_mul_left 8 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 8 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h54) (Nat.mul_le_mul_left 87 h55))))); clear * - zz; omega
                          · rcases d112 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 h25) (Nat.add_le_add (Nat.mul_le_mul_left 266 h27) (Nat.mul_le_mul_left 1944 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 61 h36) (Nat.add_le_add (Nat.mul_le_mul_left 338 h37) (Nat.mul_le_mul_left 4572 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 576 h41) (Nat.add_le_add (Nat.mul_le_mul_left 792 h42) (Nat.mul_le_mul_left 100 h53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 981 h54) (Nat.mul_le_mul_left 2412 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 342 h56) (Nat.mul_le_mul_left 4464 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h2) (Nat.add_le_add (Nat.mul_le_mul_left 222 h12) (Nat.mul_le_mul_left 4 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.mul_le_mul_left 91 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h37) (Nat.add_le_add (Nat.mul_le_mul_left 228 h38) (Nat.mul_le_mul_left 40 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h42) (Nat.mul_le_mul_left 48 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 23 h56) (Nat.mul_le_mul_left 125 h57))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 903 h12) (Nat.add_le_add (Nat.mul_le_mul_left 27 h25) (Nat.mul_le_mul_left 75 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 43 h29) (Nat.add_le_add (Nat.mul_le_mul_left 405 h33) (Nat.mul_le_mul_left 91 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 966 h38) (Nat.add_le_add (Nat.mul_le_mul_left 93 h41) (Nat.mul_le_mul_left 219 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 78 h52) (Nat.mul_le_mul_left 11 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 435 h55) (Nat.mul_le_mul_left 225 h56))))); clear * - zz; omega
                      · rcases d203 with h54|h54
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 h25) (Nat.add_le_add (Nat.mul_le_mul_left 18 h27) (Nat.mul_le_mul_left 89 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 39 h34) (Nat.add_le_add (Nat.mul_le_mul_left 3 h36) (Nat.mul_le_mul_left 24 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 242 h38) (Nat.add_le_add (Nat.mul_le_mul_left 64 h40) (Nat.mul_le_mul_left 50 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 55 h49) (Nat.mul_le_mul_left 8 h53)) (Nat.add_le_add (Nat.mul_le_mul_left 32 h54) (Nat.mul_le_mul_left 217 h55))))); clear * - zz; omega
                          · rcases d113 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 78 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.add_le_add (Nat.mul_le_mul_left 16 h37) (Nat.mul_le_mul_left 184 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h41) (Nat.add_le_add (Nat.mul_le_mul_left 34 h42) (Nat.mul_le_mul_left 37 h49))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 5 h53) (Nat.mul_le_mul_left 94 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 14 h56) (Nat.mul_le_mul_left 178 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h2) (Nat.add_le_add (Nat.mul_le_mul_left 222 h12) (Nat.mul_le_mul_left 4 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.mul_le_mul_left 91 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h37) (Nat.add_le_add (Nat.mul_le_mul_left 228 h38) (Nat.mul_le_mul_left 40 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h42) (Nat.mul_le_mul_left 48 h49)) (Nat.add_le_add (Nat.mul_le_mul_left 23 h56) (Nat.mul_le_mul_left 125 h57))))); clear * - zz; omega
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h25) (Nat.add_le_add (Nat.mul_le_mul_left 82 h27) (Nat.mul_le_mul_left 8 h29))) (Nat.add_le_add (Nat.mul_le_mul_left 522 h33) (Nat.add_le_add (Nat.mul_le_mul_left 11 h36) (Nat.mul_le_mul_left 108 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1248 h38) (Nat.add_le_add (Nat.mul_le_mul_left 114 h41) (Nat.mul_le_mul_left 294 h42))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h54) (Nat.mul_le_mul_left 546 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 279 h56) (Nat.mul_le_mul_left 1158 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 105 h2) (Nat.add_le_add (Nat.mul_le_mul_left 243 h12) (Nat.mul_le_mul_left 5 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 20 h27) (Nat.add_le_add (Nat.mul_le_mul_left 10 h29) (Nat.mul_le_mul_left 108 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 25 h37) (Nat.add_le_add (Nat.mul_le_mul_left 262 h38) (Nat.mul_le_mul_left 27 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 65 h42) (Nat.mul_le_mul_left 23 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 60 h56) (Nat.mul_le_mul_left 116 h57))))); clear * - zz; omega
                        · rcases d2 with h55|h55
                          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h25) (Nat.add_le_add (Nat.mul_le_mul_left 6 h27) (Nat.mul_le_mul_left 39 h33))) (Nat.add_le_add h34 (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 94 h38) (Nat.add_le_add (Nat.mul_le_mul_left 40 h40) (Nat.mul_le_mul_left 8 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h42) (Nat.mul_le_mul_left 8 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 21 h54) (Nat.mul_le_mul_left 87 h55))))); clear * - zz; omega
                          · rcases d112 with h56|h56
                            · rcases d0 with h57|h57
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 8 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 78 h33))) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.add_le_add (Nat.mul_le_mul_left 16 h37) (Nat.mul_le_mul_left 184 h38)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 22 h41) (Nat.add_le_add (Nat.mul_le_mul_left 34 h42) (Nat.mul_le_mul_left 5 h53))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 37 h54) (Nat.mul_le_mul_left 94 h55)) (Nat.add_le_add (Nat.mul_le_mul_left 14 h56) (Nat.mul_le_mul_left 178 h57))))); clear * - zz; omega
                              · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 84 h2) (Nat.add_le_add (Nat.mul_le_mul_left 222 h12) (Nat.mul_le_mul_left 4 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h27) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.mul_le_mul_left 91 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 20 h37) (Nat.add_le_add (Nat.mul_le_mul_left 228 h38) (Nat.mul_le_mul_left 40 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 52 h42) (Nat.mul_le_mul_left 48 h54)) (Nat.add_le_add (Nat.mul_le_mul_left 23 h56) (Nat.mul_le_mul_left 125 h57))))); clear * - zz; omega
                            · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1158 h12) (Nat.add_le_add (Nat.mul_le_mul_left 48 h25) (Nat.mul_le_mul_left 82 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.add_le_add (Nat.mul_le_mul_left 522 h33) (Nat.mul_le_mul_left 11 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 108 h37) (Nat.add_le_add (Nat.mul_le_mul_left 1248 h38) (Nat.mul_le_mul_left 114 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 h42) (Nat.mul_le_mul_left 102 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 546 h55) (Nat.mul_le_mul_left 279 h56))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 54 h12) (Nat.add_le_add (Nat.mul_le_mul_left 42 h26) (Nat.mul_le_mul_left 11 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 13 h29) (Nat.add_le_add (Nat.mul_le_mul_left 27 h33) (Nat.mul_le_mul_left 4 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 6 h37) (Nat.add_le_add (Nat.mul_le_mul_left 72 h38) (Nat.mul_le_mul_left 9 h39))) (Nat.add_le_add (Nat.mul_le_mul_left 36 h42) (Nat.add_le_add (Nat.mul_le_mul_left 9 h52) (Nat.mul_le_mul_left 45 h53))))); clear * - zz; omega
                    · rcases d198 with h53|h53
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.add_le_add (Nat.mul_le_mul_left 20 h25) (Nat.mul_le_mul_left 30 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 198 h33) (Nat.add_le_add (Nat.mul_le_mul_left 5 h36) (Nat.mul_le_mul_left 40 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 472 h38) (Nat.add_le_add (Nat.mul_le_mul_left 206 h40) (Nat.mul_le_mul_left 42 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 110 h42) (Nat.mul_le_mul_left 105 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 38 h53) (Nat.mul_le_mul_left 438 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1158 h12) (Nat.add_le_add (Nat.mul_le_mul_left 48 h25) (Nat.mul_le_mul_left 82 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.add_le_add (Nat.mul_le_mul_left 522 h33) (Nat.mul_le_mul_left 11 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 108 h37) (Nat.add_le_add (Nat.mul_le_mul_left 1248 h38) (Nat.mul_le_mul_left 114 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 h42) (Nat.mul_le_mul_left 279 h52)) (Nat.add_le_add (Nat.mul_le_mul_left 102 h53) (Nat.mul_le_mul_left 546 h54))))); clear * - zz; omega
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.add_le_add (Nat.mul_le_mul_left 20 h25) (Nat.mul_le_mul_left 30 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 198 h33) (Nat.add_le_add (Nat.mul_le_mul_left 5 h36) (Nat.mul_le_mul_left 40 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 472 h38) (Nat.add_le_add (Nat.mul_le_mul_left 206 h40) (Nat.mul_le_mul_left 42 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 110 h42) (Nat.mul_le_mul_left 38 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 105 h53) (Nat.mul_le_mul_left 438 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 1158 h12) (Nat.add_le_add (Nat.mul_le_mul_left 48 h25) (Nat.mul_le_mul_left 82 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h29) (Nat.add_le_add (Nat.mul_le_mul_left 522 h33) (Nat.mul_le_mul_left 11 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 108 h37) (Nat.add_le_add (Nat.mul_le_mul_left 1248 h38) (Nat.mul_le_mul_left 114 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 294 h42) (Nat.mul_le_mul_left 102 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 279 h53) (Nat.mul_le_mul_left 546 h54))))); clear * - zz; omega
                  · rcases d188 with h52|h52
                    · rcases d192 with h53|h53
                      · rcases d2 with h54|h54
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.add_le_add (Nat.mul_le_mul_left 20 h25) (Nat.mul_le_mul_left 30 h27))) (Nat.add_le_add (Nat.mul_le_mul_left 198 h33) (Nat.add_le_add (Nat.mul_le_mul_left 5 h36) (Nat.mul_le_mul_left 40 h37)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 472 h38) (Nat.add_le_add (Nat.mul_le_mul_left 206 h40) (Nat.mul_le_mul_left 42 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 110 h42) (Nat.mul_le_mul_left 105 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 38 h53) (Nat.mul_le_mul_left 438 h54))))); clear * - zz; omega
                        · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.add_le_add (Nat.mul_le_mul_left 438 h12) (Nat.mul_le_mul_left 20 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h27) (Nat.add_le_add (Nat.mul_le_mul_left 198 h33) (Nat.mul_le_mul_left 5 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h37) (Nat.add_le_add (Nat.mul_le_mul_left 472 h38) (Nat.mul_le_mul_left 42 h41))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 110 h42) (Nat.mul_le_mul_left 105 h51)) (Nat.add_le_add (Nat.mul_le_mul_left 38 h53) (Nat.mul_le_mul_left 206 h54))))); clear * - zz; omega
                      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.add_le_add (Nat.mul_le_mul_left 438 h12) (Nat.mul_le_mul_left 20 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h27) (Nat.add_le_add (Nat.mul_le_mul_left 198 h33) (Nat.mul_le_mul_left 5 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h37) (Nat.add_le_add (Nat.mul_le_mul_left 472 h38) (Nat.mul_le_mul_left 206 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h41) (Nat.mul_le_mul_left 110 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 38 h52) (Nat.mul_le_mul_left 105 h53))))); clear * - zz; omega
                    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 87 h2) (Nat.add_le_add (Nat.mul_le_mul_left 198 h12) (Nat.mul_le_mul_left 32 h19))) (Nat.add_le_add (Nat.mul_le_mul_left 40 h25) (Nat.add_le_add (Nat.mul_le_mul_left 12 h27) (Nat.mul_le_mul_left 99 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.add_le_add (Nat.mul_le_mul_left 16 h37) (Nat.mul_le_mul_left 204 h38))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 93 h40) (Nat.mul_le_mul_left 12 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 3 h50) (Nat.mul_le_mul_left 42 h52))))); clear * - zz; omega
                · rcases d183 with h51|h51
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 h2) (Nat.add_le_add (Nat.mul_le_mul_left 438 h12) (Nat.mul_le_mul_left 20 h25))) (Nat.add_le_add (Nat.mul_le_mul_left 30 h27) (Nat.add_le_add (Nat.mul_le_mul_left 198 h33) (Nat.mul_le_mul_left 5 h36)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 40 h37) (Nat.add_le_add (Nat.mul_le_mul_left 472 h38) (Nat.mul_le_mul_left 206 h40))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 42 h41) (Nat.mul_le_mul_left 110 h42)) (Nat.add_le_add (Nat.mul_le_mul_left 105 h50) (Nat.mul_le_mul_left 38 h51))))); clear * - zz; omega
                  · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h2) (Nat.add_le_add (Nat.mul_le_mul_left 96 h12) (Nat.mul_le_mul_left 6 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 16 h19) (Nat.add_le_add (Nat.mul_le_mul_left 20 h25) (Nat.mul_le_mul_left 6 h27)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 48 h33) (Nat.add_le_add h36 (Nat.mul_le_mul_left 8 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 102 h38) (Nat.mul_le_mul_left 42 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 6 h42) (Nat.mul_le_mul_left 21 h51))))); clear * - zz; omega
          · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h2) (Nat.add_le_add (Nat.mul_le_mul_left 47 h12) (Nat.mul_le_mul_left 11 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.add_le_add (Nat.mul_le_mul_left 5 h20) (Nat.mul_le_mul_left 26 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.mul_le_mul_left 7 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h38) (Nat.mul_le_mul_left 5 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h42) (Nat.mul_le_mul_left 24 h47))))); clear * - zz; omega
      · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h2) (Nat.add_le_add (Nat.mul_le_mul_left 47 h12) (Nat.mul_le_mul_left 11 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.add_le_add (Nat.mul_le_mul_left 5 h20) (Nat.mul_le_mul_left 26 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.mul_le_mul_left 7 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h38) (Nat.mul_le_mul_left 5 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h42) (Nat.mul_le_mul_left 24 h45))))); clear * - zz; omega
    · have zz := (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 21 h2) (Nat.add_le_add (Nat.mul_le_mul_left 47 h12) (Nat.mul_le_mul_left 11 h17))) (Nat.add_le_add (Nat.mul_le_mul_left 8 h19) (Nat.add_le_add (Nat.mul_le_mul_left 5 h20) (Nat.mul_le_mul_left 26 h33)))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 18 h35) (Nat.add_le_add (Nat.mul_le_mul_left 2 h36) (Nat.mul_le_mul_left 7 h37))) (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 63 h38) (Nat.mul_le_mul_left 5 h40)) (Nat.add_le_add (Nat.mul_le_mul_left 16 h42) (Nat.mul_le_mul_left 24 h44))))); clear * - zz; omega
end Alpine

-- TenBridge11Flank
namespace Alpine
set_option maxHeartbeats 3200000 in
theorem close11Flank {p f r x m j z a w u i e : ℕ} (h : LayoutTen 11 p f r x m j z a w u i e)
    (h38 : i ≤ 0)
    (h39 : x ≤ 6)
    (h40 : x ≤ r+3)
    (h41 : 4*p ≤ f+2*r+2*x+m+3*i+8)
    (h42 : a ≤ 1)
    (d0 : f+2 ≤ p ∨ x ≤ 0)
    (d1 : f+3 ≤ p ∨ x ≤ 2)
    (d2 : f+3 ≤ p ∨ x ≤ r+1)
    : False := by
  obtain ⟨ox,ex,db,bo,fe,ja,za,ov,fo,fi,si,co,sp,hi,fr,fa,ca,ro,ct,st,ac,spec,au,cr,ta⟩ := h
  apply solve11flank (p:=p) (f:=f) (r:=r) (x:=x) (m:=m) (j:=j) (z:=z) (a:=a) (w:=w) (u:=u) (i:=i) (e:=e)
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
  · omega
  · exact h38
  · exact h39
  · exact h40
  · exact h41
  · exact h42
  · exact d0
  · exact d1
  · exact d2
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 48
    · have h := rho 48 (by decide) small
      rw [show slack9 48 = 38 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 49
    · have h := rho 49 (by decide) small
      rw [show slack9 49 = 40 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 50
    · have h := rho 50 (by decide) small
      rw [show slack9 50 = 43 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 51
    · have h := rho 51 (by decide) small
      rw [show slack9 51 = 46 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 52
    · have h := rho 52 (by decide) small
      rw [show slack9 52 = 49 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 53
    · have h := rho 53 (by decide) small
      rw [show slack9 53 = 52 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 55
    · have h := rho 55 (by decide) small
      rw [show slack9 55 = 58 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 56
    · have h := rho 56 (by decide) small
      rw [show slack9 56 = 62 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 57
    · have h := rho 57 (by decide) small
      rw [show slack9 57 = 66 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 58
    · have h := rho 58 (by decide) small
      rw [show slack9 58 = 71 by decide] at h
      omega
    omega
  · clear * - au ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho⟩ := au
    by_cases small : b ≤ 59
    · have h := rho 59 (by decide) small
      rw [show slack9 59 = 77 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 37
    · have h := rho 37 (by decide) small
      rw [show slack9 37 = 18 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 39
    · have h := rho 39 (by decide) small
      rw [show slack9 39 = 21 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 40
    · have h := rho 40 (by decide) small
      rw [show slack9 40 = 22 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 41
    · have h := rho 41 (by decide) small
      rw [show slack9 41 = 24 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 43
    · have h := rho 43 (by decide) small
      rw [show slack9 43 = 27 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 44
    · have h := rho 44 (by decide) small
      rw [show slack9 44 = 29 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 51
    · have h := rho 51 (by decide) small
      rw [show slack9 51 = 46 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 53
    · have h := rho 53 (by decide) small
      rw [show slack9 53 = 52 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 55
    · have h := rho 55 (by decide) small
      rw [show slack9 55 = 58 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 56
    · have h := rho 56 (by decide) small
      rw [show slack9 56 = 62 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 57
    · have h := rho 57 (by decide) small
      rw [show slack9 57 = 66 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 58
    · have h := rho 58 (by decide) small
      rw [show slack9 58 = 71 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 59
    · have h := rho 59 (by decide) small
      rw [show slack9 59 = 77 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 20
    · have h := rho 20 (by decide) small
      rw [show slack9 20 = 3 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 34
    · have h := rho 34 (by decide) small
      rw [show slack9 34 = 14 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 35
    · have h := rho 35 (by decide) small
      rw [show slack9 35 = 15 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 36
    · have h := rho 36 (by decide) small
      rw [show slack9 36 = 17 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 37
    · have h := rho 37 (by decide) small
      rw [show slack9 37 = 18 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 38
    · have h := rho 38 (by decide) small
      rw [show slack9 38 = 20 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 39
    · have h := rho 39 (by decide) small
      rw [show slack9 39 = 21 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 40
    · have h := rho 40 (by decide) small
      rw [show slack9 40 = 22 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 41
    · have h := rho 41 (by decide) small
      rw [show slack9 41 = 24 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 42
    · have h := rho 42 (by decide) small
      rw [show slack9 42 = 26 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 43
    · have h := rho 43 (by decide) small
      rw [show slack9 43 = 27 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 44
    · have h := rho 44 (by decide) small
      rw [show slack9 44 = 29 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 37
    · have h := rho 37 (by decide) small
      rw [show slack9 37 = 18 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 38
    · have h := rho 38 (by decide) small
      rw [show slack9 38 = 20 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 39
    · have h := rho 39 (by decide) small
      rw [show slack9 39 = 21 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 40
    · have h := rho 40 (by decide) small
      rw [show slack9 40 = 22 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 41
    · have h := rho 41 (by decide) small
      rw [show slack9 41 = 24 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 42
    · have h := rho 42 (by decide) small
      rw [show slack9 42 = 26 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 43
    · have h := rho 43 (by decide) small
      rw [show slack9 43 = 27 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 44
    · have h := rho 44 (by decide) small
      rw [show slack9 44 = 29 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 45
    · have h := rho 45 (by decide) small
      rw [show slack9 45 = 32 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 46
    · have h := rho 46 (by decide) small
      rw [show slack9 46 = 33 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 47
    · have h := rho 47 (by decide) small
      rw [show slack9 47 = 35 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 49
    · have h := rho 49 (by decide) small
      rw [show slack9 49 = 40 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 53
    · have h := rho 53 (by decide) small
      rw [show slack9 53 = 52 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 54
    · have h := rho 54 (by decide) small
      rw [show slack9 54 = 55 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 20
    · have h := rho 20 (by decide) small
      rw [show slack9 20 = 3 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 24
    · have h := rho 24 (by decide) small
      rw [show slack9 24 = 5 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 28
    · have h := rho 28 (by decide) small
      rw [show slack9 28 = 8 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 30
    · have h := rho 30 (by decide) small
      rw [show slack9 30 = 10 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 33
    · have h := rho 33 (by decide) small
      rw [show slack9 33 = 13 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 35
    · have h := rho 35 (by decide) small
      rw [show slack9 35 = 15 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 36
    · have h := rho 36 (by decide) small
      rw [show slack9 36 = 17 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 37
    · have h := rho 37 (by decide) small
      rw [show slack9 37 = 18 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 38
    · have h := rho 38 (by decide) small
      rw [show slack9 38 = 20 by decide] at h
      omega
    omega
  · clear * - cr ox ro ca fr ja za sp h38
    obtain ⟨n,b,k1,crop,sz,rho⟩ := cr
    obtain ⟨k2,k3,k4⟩ := crop rfl
    by_cases small : b ≤ 39
    · have h := rho 39 (by decide) small
      rw [show slack9 39 = 21 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 15
    · have h := rho 15 (by decide) small
      rw [show slack9 15 = 0 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 19
    · have h := rho 19 (by decide) small
      rw [show slack9 19 = 2 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 20
    · have h := rho 20 (by decide) small
      rw [show slack9 20 = 3 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 22
    · have h := rho 22 (by decide) small
      rw [show slack9 22 = 4 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 24
    · have h := rho 24 (by decide) small
      rw [show slack9 24 = 5 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 25
    · have h := rho 25 (by decide) small
      rw [show slack9 25 = 6 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 30
    · have h := rho 30 (by decide) small
      rw [show slack9 30 = 10 by decide] at h
      omega
    omega
  · clear * - ta ox ro ca fr ja za sp h38
    obtain ⟨n,b,sz,bd,rho,fore⟩ := ta
    rcases rho with z0|rho
    · omega
    by_cases small : b ≤ 45
    · have h := rho 45 (by decide) small
      rw [show slack9 45 = 32 by decide] at h
      omega
    omega
end Alpine

-- TenClose
namespace Alpine
variable {k p f r x y m j z a w u i e : ℕ}
def ProfileTen (k p f r i x y a : ℕ) : Prop :=
  (k=10 ∧ i≤2 ∧ f+3 ≤ p ∧ x≤2) ∨
  (i=0 ∧ f+3 ≤ p ∧ x≤4 ∧ x ≤ r+2) ∨
  (i=0 ∧ x≤6 ∧ x ≤ r+3 ∧ (f+2 ≤ p ∨ x=0) ∧ (f+3 ≤ p ∨ x≤2 ∧ x ≤ r+1) ∧
    (k=11 → y ≤ f+2*r+8 ∧ a≤1))
theorem closeTen (lo : 10 ≤ k) (hi : k ≤ 11)
    (h : LayoutTen k p f r x m j z a w u i e)
    (mode : ProfileTen k p f r i x y a) (count : 4*p = 2*x+3*i+y+m) : False := by
  rcases mode with ⟨rfl,d,l,b⟩|⟨d,l,b,hx⟩|⟨d,b,hx,fl,fx,more⟩
  · exact close10Special h d l b
  · rcases (show k=10 ∨ k=11 by omega) with rfl|rfl
    · exact close10Flank h d.le (by omega) (by omega) (.inl (by omega)) (.inl l) (.inl l)
    exact close11Normal h d.le l b hx
  rcases (show k=10 ∨ k=11 by omega) with rfl|rfl
  · exact close10Flank h d.le b hx (by omega) (by omega) (by omega)
  obtain ⟨q,v⟩ := more rfl
  exact close11Flank h d.le b hx (by omega) v (by omega) (by omega) (by omega)
end Alpine

theorem OMA.solution : OMA.R_arxiv_2504_12095_R1_H2_R2_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
  intro k p f r x y m j z a w u i e lo hi
  intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21
  intro aug crop tail mode count
  exact Alpine.closeTen (m:=m) (j:=j) (z:=z) (w:=w) (u:=u) (e:=e) lo hi
    ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19,a20,a21,⟨aug,crop,tail⟩⟩ mode count
