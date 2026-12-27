import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private def entry (i : ℕ) := (0x3290e5204441d000b153de5640868a2ac2f0856407b3160e632027bc6c8059003de2e106f785ef07082ab0356038406cc1d9813694d12ae06b2cd17126d21a24d951170e6d19a238b85368a2e0c5c09b406881701d963e0c6b80acb12e015c01658383068e0ca0bb294b1139e32c425881cf10e2673c2e783651dd42ca057506ea06500d941c1078206121c240a80c711e8c754043889500aa001c41c08781070021445c0078000a208380088831086200441a3124d0c9a0d8d1a30daf164e76bc2d783460e8c0d901651d300a600a2d67826ab16c66aac35582e93b5b4d8919392ca2bdc5d0db938f6325944c9c58417270e4e07b87b18aca16c61d8c16501ee031e2ba46c7858f06101c2017486e906c26d144681f450e8a0 >>> (15*i)) &&& 32767

private def verify : ℕ → Bool
  | 0 => true
  | i+1 =>
    let w := entry i
    let t := w%32
    let j := w/32%32
    let k := w/1024
    (t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 == 1101+i) && verify i

private theorem checked : verify 150 = true := by decide +kernel

private theorem lookup (i len : ℕ) (hi : i < len) (h : verify len = true) :
    let w := entry i
    let t := w%32
    let j := w/32%32
    let k := w/1024
    t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1101+i := by
  induction len with
  | zero => omega
  | succ n ih =>
    rw [verify, Bool.and_eq_true] at h
    by_cases he : i=n
    · subst i; exact beq_iff_eq.mp h.1
    · exact ih (by omega) h.2

theorem OMA.solution : OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  let i : Fin 150 := ⟨n-1101,by omega⟩
  have h := lookup i.val 150 i.isLt checked
  dsimp only at h
  rw [show 1101+i.val=n by dsimp [i]; omega] at h
  exact ⟨_,_,_,h⟩
