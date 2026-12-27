import OMAReductions.R_wp_first_move_advantage_in_chess_R2

-- Reduction wp-first-move-advantage-in-chess.R2.H1.R1 of step wp-first-move-advantage-in-chess.R2.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_wp_first_move_advantage_in_chess_R2_H1_R1

open OMA.S_wp_first_move_advantage_in_chess

/-- One-square pawn replies, from a6 through h6. -/
def H1 : Prop :=
  ∀ i : Fin 8,
    let q := play (play initial.pos ⟨(4,1),(4,3),none⟩) ⟨(i,6),(i,5),none⟩
    ∃ T : Position → Fin 102, (T q).val ≤ 0 ∧
      ∀ p : Position, p.turn = .white → (T p).val ≤ 100 →
        ¬ Checkmate p ∧
        ((T p).val < 100 → ¬ Dead p → (∃ m, Legal p m) →
          ∃ w, Legal p w ∧
            let a := (Game.mk p (T p).val []).next w
            a.clock < 100 → ¬ Dead a.pos →
            ∀ b, Legal a.pos b → (T (a.next b).pos).val ≤ (a.next b).clock)

/-- The central double pushes c5, d5 and e5. -/
def H2 : Prop :=
  ∀ i : Fin 8, (i = 2 ∨ i = 3 ∨ i = 4) →
    let q := play (play initial.pos ⟨(4,1),(4,3),none⟩) ⟨(i,6),(i,4),none⟩
    ∃ T : Position → Fin 102, (T q).val ≤ 0 ∧
      ∀ p : Position, p.turn = .white → (T p).val ≤ 100 →
        ¬ Checkmate p ∧
        ((T p).val < 100 → ¬ Dead p → (∃ m, Legal p m) →
          ∃ w, Legal p w ∧
            let a := (Game.mk p (T p).val []).next w
            a.clock < 100 → ¬ Dead a.pos →
            ∀ b, Legal a.pos b → (T (a.next b).pos).val ≤ (a.next b).clock)

/-- The five other double pushes. -/
def H3 : Prop :=
  ∀ i : Fin 8, i ≠ 2 → i ≠ 3 → i ≠ 4 →
    let q := play (play initial.pos ⟨(4,1),(4,3),none⟩) ⟨(i,6),(i,4),none⟩
    ∃ T : Position → Fin 102, (T q).val ≤ 0 ∧
      ∀ p : Position, p.turn = .white → (T p).val ≤ 100 →
        ¬ Checkmate p ∧
        ((T p).val < 100 → ¬ Dead p → (∃ m, Legal p m) →
          ∃ w, Legal p w ∧
            let a := (Game.mk p (T p).val []).next w
            a.clock < 100 → ¬ Dead a.pos →
            ∀ b, Legal a.pos b → (T (a.next b).pos).val ≤ (a.next b).clock)

/-- The four knight replies. These start with one half-move on the clock. -/
def H4 : Prop :=
  ∀ b : Move, (b = ⟨(1,7),(0,5),none⟩ ∨ b = ⟨(1,7),(2,5),none⟩ ∨
    b = ⟨(6,7),(5,5),none⟩ ∨ b = ⟨(6,7),(7,5),none⟩) →
    let q := play (play initial.pos ⟨(4,1),(4,3),none⟩) b
    ∃ T : Position → Fin 102, (T q).val ≤ 1 ∧
      ∀ p : Position, p.turn = .white → (T p).val ≤ 100 →
        ¬ Checkmate p ∧
        ((T p).val < 100 → ¬ Dead p → (∃ m, Legal p m) →
          ∃ w, Legal p w ∧
            let a := (Game.mk p (T p).val []).next w
            a.clock < 100 → ¬ Dead a.pos →
            ∀ b, Legal a.pos b → (T (a.next b).pos).val ≤ (a.next b).clock)

/-- The pawn screen on rank seven blocks every long line from rank eight. -/
lemma screen {b : Board} (full : ∀ i, b (i,6) ≠ none)
    (i k j : Fin 8) (hj : j.val ≤ 5)
    (line : RookLine (i,7) (k,j) ∨ BishopLine (i,7) (k,j)) :
    ¬ Clear b (i,7) (k,j) := by
  intro clear
  simp only [RookLine, BishopLine, fileDist, rankDist, fileOf, rankOf] at line
  have seven : (7 : Fin 8).val = 7 := rfl
  have six : (6 : Fin 8).val = 6 := rfl
  have gap : k.val = i.val ∨
      (k.val : ℤ) - i.val = 7 - (j.val : ℤ) ∨
      (i.val : ℤ) - k.val = 7 - (j.val : ℤ) := by
    rcases line with ⟨_,h⟩ | ⟨_,h⟩ <;> omega
  rcases gap with vert | plus | minus
  · apply full i
    apply clear
    refine ⟨0,-1,1,7-(j.val:ℤ),by decide,by decide,by decide,?_,?_,?_,?_,?_⟩ <;>
      first | omega | (simp only [fileOf, rankOf, mul_zero, mul_neg_one]; omega)
  · let a : Fin 8 := ⟨i.val + 1, by omega⟩
    apply full a
    apply clear
    refine ⟨1,-1,1,7-(j.val:ℤ),by decide,by decide,by decide,?_,?_,?_,?_,?_⟩ <;>
      first | omega | (simp only [fileOf, rankOf, a, mul_one, mul_neg_one]; omega)
  · let a : Fin 8 := ⟨i.val - 1, by omega⟩
    apply full a
    apply clear
    refine ⟨-1,-1,1,7-(j.val:ℤ),by decide,by decide,by decide,?_,?_,?_,?_,?_⟩ <;>
      first | omega | (simp only [fileOf, rankOf, a, mul_neg_one]; omega)

lemma after_e4 (s : Square) :
    (play initial.pos ⟨(4,1),(4,3),none⟩).board s =
    if s = (4,3) then some ⟨.white,.pawn⟩
    else if s = (4,1) then none else initialBoard s := by
  simp [play, initial, Function.update_apply, show initialBoard (4,1) = some ⟨.white,.pawn⟩ from rfl]

lemma black_origin {i j : Fin 8} {pc : Piece}
    (h : (play initial.pos ⟨(4,1),(4,3),none⟩).board (i,j) = some pc)
    (c : pc.color = .black) :
    (j = 6 ∧ pc = ⟨.black,.pawn⟩) ∨ (j = 7 ∧ pc = ⟨.black,backRank i⟩) := by
  rw [after_e4] at h
  simp only [initialBoard] at h
  split_ifs at h <;> simp_all <;> subst pc <;> contradiction

lemma black_rows (i : Fin 8) :
    (play initial.pos ⟨(4,1),(4,3),none⟩).board (i,6) = some ⟨.black,.pawn⟩ ∧
    (play initial.pos ⟨(4,1),(4,3),none⟩).board (i,7) = some ⟨.black,backRank i⟩ ∧
    (play initial.pos ⟨(4,1),(4,3),none⟩).board (i,5) = none := by
  simp [after_e4, initialBoard]

lemma king_rank {k j : Fin 8}
    (h : (play initial.pos ⟨(4,1),(4,3),none⟩).board (k,j) = some ⟨.white,.king⟩) :
    j = 0 := by
  rw [after_e4] at h
  simp only [initialBoard] at h
  split_ifs at h <;> simp_all

lemma legal_e4 : Legal initial.pos ⟨(4,1),(4,3),none⟩ := by
  constructor
  · refine ⟨⟨.white,.pawn⟩,rfl,rfl,?_,?_⟩
    · intro q h
      change (none : Option Piece) = some q at h
      contradiction
    · rw [if_pos rfl]
      refine ⟨Or.inr (Or.inl ⟨rfl,rfl,?_,rfl,rfl⟩),?_⟩ <;> decide
  · rintro ⟨⟨k,j⟩,king,⟨i,r⟩,pc,h,c,attack⟩
    obtain rfl := king_rank king
    rcases black_origin h c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (by norm_num [rankOf, rankDist, forward] : ¬ rankOf (k,0) = rankOf (i,6) + forward .black) attack.2
    · have block := screen (b := (play initial.pos ⟨(4,1),(4,3),none⟩).board) (fun i => by rw [(black_rows i).1]; simp) i k 0 (by decide)
      simp only [Reaches] at attack
      cases t : backRank i <;> rw [t] at attack
      · exact (by norm_num [rankOf, rankDist, forward] : ¬ rankDist (i,7) (k,0) ≤ 1) attack.2.2
      · exact block attack.1 attack.2
      · exact block (.inl attack.1) attack.2
      · exact block (.inr attack.1) attack.2
      · rcases attack with a | a
        · exact (by norm_num [rankOf, rankDist, forward] : ¬ rankDist (i,7) (k,0) = 2) a.2
        · exact (by norm_num [rankOf, rankDist, forward] : ¬ rankDist (i,7) (k,0) = 1) a.2
      · exact (by norm_num [rankOf, rankDist, forward] : ¬ rankOf (k,0) = rankOf (i,7) + forward .black) attack.2

/-- At the first Black turn every back-rank move reaching ranks one through
six is a knight jump. Castling stays on the back rank. -/
lemma rear_reply (i k j : Fin 8) (hj : j.val ≤ 5) (prom : Option Kind)
    (legal : PseudoLegal (play initial.pos ⟨(4,1),(4,3),none⟩) ⟨(i,7),(k,j),prom⟩) :
    prom = none ∧ j = 5 ∧
      ((i = 1 ∧ k = 0) ∨ (i = 1 ∧ k = 2) ∨ (i = 6 ∧ k = 5) ∨ (i = 6 ∧ k = 7)) := by
  obtain ⟨pc,src,_,_,rule⟩ := legal
  rw [(black_rows i).2.1] at src
  cases Option.some.inj src
  have np : backRank i ≠ .pawn := by fin_cases i <;> decide
  rw [if_neg np] at rule
  refine ⟨rule.1,?_⟩
  have seven : (7 : Fin 8).val = 7 := rfl
  rcases rule.2 with reach | ⟨_,castle | castle⟩
  · have block := screen (b := (play initial.pos ⟨(4,1),(4,3),none⟩).board)
      (fun x => by rw [(black_rows x).1]; simp) i k j hj
    simp only [Reaches] at reach
    cases t : backRank i <;> rw [t] at reach
    · have near := reach.2.2
      simp only [rankDist, rankOf] at near
      omega
    · exact (block reach.1 reach.2).elim
    · exact (block (.inl reach.1) reach.2).elim
    · exact (block (.inr reach.1) reach.2).elim
    · have knight : i = 1 ∨ i = 6 := by
        fin_cases i <;> first | decide | contradiction
      simp only [KnightJump, fileDist, rankDist, fileOf, rankOf] at reach
      omega
    · contradiction
  · have bad : j = 7 := congrArg Prod.snd castle.2.1
    omega
  · have bad : j = 7 := congrArg Prod.snd castle.2.1
    omega

/-- Exhaustive list of possible replies. The empty sixth rank excludes
a pawn capture, including en passant. -/
lemma replies (m : Move) (legal : Legal (play initial.pos ⟨(4,1),(4,3),none⟩) m) :
    (∃ i : Fin 8, m = ⟨(i,6),(i,5),none⟩) ∨
    (∃ i : Fin 8, m = ⟨(i,6),(i,4),none⟩) ∨
    m = ⟨(1,7),(0,5),none⟩ ∨ m = ⟨(1,7),(2,5),none⟩ ∨
    m = ⟨(6,7),(5,5),none⟩ ∨ m = ⟨(6,7),(7,5),none⟩ := by
  rcases m with ⟨⟨i,r⟩,⟨k,j⟩,prom⟩
  obtain ⟨pc,src,col,dst,rule⟩ := legal.1
  have hj : j.val ≤ 5 := by
    by_contra! large
    have top : j = 6 ∨ j = 7 := by omega
    rcases top with rfl | rfl
    · exact dst _ (black_rows k).1 rfl
    · exact dst _ (black_rows k).2.1 rfl
  rcases black_origin src col with ⟨rfl,rfl⟩ | ⟨rfl,_⟩
  · rw [if_pos rfl] at rule
    rcases rule with ⟨mov,pr⟩
    change (if j = 0 then _ else prom = none) at pr
    change (fileOf (k,j) = fileOf (i,6) ∧ rankOf (k,j) = rankOf (i,6) + forward .black ∧ _) ∨
      (fileOf (k,j) = fileOf (i,6) ∧ _ ∧ rankOf (k,j) = rankOf (i,6) + 2 * forward .black ∧ _) ∨
      (PawnDiagonal .black (i,6) (k,j) ∧ _) at mov
    rcases mov with ⟨f,t,_⟩ | ⟨f,_,t,_⟩ | ⟨⟨_,t⟩,cap⟩
    · norm_num [fileOf, rankOf, forward] at f t
      have fk : k = i := by omega
      have jj : j = 5 := by omega
      subst k j
      rw [if_neg (by decide)] at pr
      exact .inl ⟨i,by rw [pr]⟩
    · norm_num [fileOf, rankOf, forward] at f t
      have fk : k = i := by omega
      have jj : j = 4 := by omega
      subst k j
      rw [if_neg (by decide)] at pr
      exact .inr (.inl ⟨i,by rw [pr]⟩)
    · norm_num [rankOf, forward] at t
      have jj : j = 5 := by omega
      subst j
      rcases cap with ⟨q,h,_⟩ | ep
      · rw [(black_rows k).2.2] at h
        contradiction
      · change some ((4,2) : Square) = some (k,5) at ep
        simp at ep
  · obtain ⟨rfl,rfl,c⟩ := rear_reply i k j hj prom legal.1
    right; right
    rcases c with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> tauto

/-- Clock order is preserved by a common move on the same position,
including the case when the move resets the clock. -/
lemma clock_mono (g h : Game) (e : g.pos = h.pos) (le : g.clock ≤ h.clock) (w : Move) :
    (g.next w).clock ≤ (h.next w).clock := by
  simp only [Game.next, e]
  split
  · exact le_rfl
  · exact Nat.succ_le_succ le

lemma clock_step (g : Game) (m : Move) :
    (g.next m).clock ≤ g.clock + 1 := by
  simp only [Game.next]
  split <;> omega

lemma live_not_dead {g : Game} (live : ∀ o, ¬ Ended g o) : ¬ Dead g.pos := by
  intro dead
  by_cases mate : Checkmate g.pos
  · exact live _ (.inl ⟨mate,rfl⟩)
  · exact live .draw (.inr ⟨mate,rfl,.inr (.inl dead)⟩)

lemma live_has_move {g : Game} (live : ∀ o, ¬ Ended g o) : ∃ m, Legal g.pos m := by
  by_contra stuck
  by_cases check : InCheck g.pos.board g.pos.turn
  · exact live _ (.inl ⟨⟨check,stuck⟩,rfl⟩)
  · exact live .draw (.inr ⟨fun h => check h.1,rfl,.inl ⟨check,stuck⟩⟩)

/-- A threshold is a sufficient half-move clock for safety. The sentinel
101 leaves a position outside the certificate. The two-ply inequality
is checked at the threshold only, with an empty history. -/
lemma assemble (C : (Position → Fin 102) → Prop)
    (spec : ∀ T, C T → ∀ p : Position, p.turn = .white → (T p).val ≤ 100 →
      ¬ Checkmate p ∧
      ((T p).val < 100 → ¬ Dead p → (∃ m, Legal p m) →
        ∃ w, Legal p w ∧
          let a := (Game.mk p (T p).val []).next w
          a.clock < 100 → ¬ Dead a.pos →
          ∀ b, Legal a.pos b → (T (a.next b).pos).val ≤ (a.next b).clock))
    (start : ∀ b, Legal (play initial.pos ⟨(4,1),(4,3),none⟩) b →
      let g := (initial.next ⟨(4,1),(4,3),none⟩).next b
      ∃ T, C T ∧ (T g.pos).val ≤ g.clock ∧ (T g.pos).val ≤ 100) :
    OMA.R_wp_first_move_advantage_in_chess_R2.H1 := by
  let A : Game → Prop := fun g =>
    ∃ T, C T ∧ (T g.pos).val ≤ g.clock ∧ (T g.pos).val ≤ 100
  let B : Game → Prop := fun g =>
    ¬ Dead g.pos → ∀ b, Legal g.pos b → A (g.next b)
  refine ⟨fun _ g => g = initial ∨
    (g.pos.turn = .white ∧ A g) ∨ (g.pos.turn = .black ∧ B g), .inl rfl, ?_⟩
  intro n g h
  rcases h with rfl | ⟨turn,T,cert,clock,bound⟩ | ⟨turn,black⟩
  · refine ⟨fun mate => (mate.2 ⟨_,legal_e4⟩).elim, ?_⟩
    intro _
    rw [if_pos (show initial.pos.turn = .white from rfl)]
    exact .inr ⟨_,legal_e4,.inr (.inr ⟨rfl,fun _ => start⟩)⟩
  · obtain ⟨safe,go⟩ := spec T cert g.pos turn bound
    refine ⟨fun mate => (safe mate).elim, ?_⟩
    intro live
    rw [if_pos turn]
    by_cases claim : 100 ≤ g.clock
    · exact .inl (.inr (.inl claim))
    obtain ⟨w,legal,reply⟩ := go (by omega) (live_not_dead live) (live_has_move live)
    let base := Game.mk g.pos (T g.pos).val []
    have le : (base.next w).clock ≤ (g.next w).clock := clock_mono base g rfl clock w
    by_cases soon : 100 ≤ (g.next w).clock
    · exact .inl (.inr (.inr ⟨w,legal,.inr soon⟩))
    have turn' : (g.next w).pos.turn = .black := by
      change g.pos.turn.other = .black
      rw [turn]; rfl
    refine .inr ⟨w,legal,.inr (.inr ⟨turn',?_⟩)⟩
    intro alive b lb
    have lo : (base.next w).clock < 100 := by omega
    have t : (T ((g.next w).next b).pos).val ≤ ((base.next w).next b).clock :=
      reply lo alive b lb
    have up := clock_step (base.next w) b
    exact ⟨T,cert,t.trans (clock_mono (base.next w) (g.next w) rfl le b),t.trans (by omega)⟩
  · have notw : g.pos.turn ≠ .white := by rw [turn]; decide
    refine ⟨fun _ => notw, ?_⟩
    intro live
    rw [if_neg notw]
    intro b lb
    have turn' : (g.next b).pos.turn = .white := by
      change g.pos.turn.other = .white
      rw [turn]; rfl
    exact .inr (.inl ⟨turn',black (live_not_dead live) b lb⟩)

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_first_move_advantage_in_chess_R2.H1 := by
  intro single centre other knights
  let C := fun T : Position → Fin 102 =>
    ∀ p : Position, p.turn = .white → (T p).val ≤ 100 →
      ¬ Checkmate p ∧
      ((T p).val < 100 → ¬ Dead p → (∃ m, Legal p m) →
        ∃ w, Legal p w ∧
          let a := (Game.mk p (T p).val []).next w
          a.clock < 100 → ¬ Dead a.pos →
          ∀ b, Legal a.pos b → (T (a.next b).pos).val ≤ (a.next b).clock)
  refine assemble C (fun _ h => h) ?_
  intro b legal
  rcases replies b legal with ⟨i,rfl⟩ | ⟨i,rfl⟩ | horse
  · obtain ⟨T,low,valid⟩ := single i
    exact ⟨T,valid,low.trans (Nat.zero_le _),low.trans (by decide)⟩
  · by_cases central : i = 2 ∨ i = 3 ∨ i = 4
    · obtain ⟨T,low,valid⟩ := centre i central
      exact ⟨T,valid,low.trans (Nat.zero_le _),low.trans (by decide)⟩
    · push Not at central
      obtain ⟨T,low,valid⟩ := other i central.1 central.2.1 central.2.2
      exact ⟨T,valid,low.trans (Nat.zero_le _),low.trans (by decide)⟩
  · obtain ⟨T,low,valid⟩ := knights b horse
    have tick : ((initial.next ⟨(4,1),(4,3),none⟩).next b).clock = 1 := by
      rcases horse with rfl | rfl | rfl | rfl <;> rfl
    exact ⟨T,valid,low.trans tick.ge,low.trans (by decide)⟩

end OMA.R_wp_first_move_advantage_in_chess_R2_H1_R1
