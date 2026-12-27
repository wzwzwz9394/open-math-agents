import OMAReductions.R_oeis_a381464_R2_H2_R1_H2_R1

open OMA.S_oeis_a381464 OMA.R_oeis_a381464_R2

namespace ForcedPrefix

-- These tables encode a proposed sequence prefix and the producer of each
-- occupied position. The certificate below checks both maps against the rule.
def val (k : ℕ) : ℕ := (54016210073547206423910556375942732568051706953721867743230394022438114204166178496963168898634581208635253939602587387557211864275308278399471416439577808517411391621457097235289970726810266051670544326011514531550866451379976332578270583070628264833520995742099951385957980231451583080202267708254903626130113434090434873721443826447249661441904970747583508919164685295320119812034711026125288369634430849364458625592809651846582290630807171699387718837669707827211066710946944882693511332776193275142400735661367134407094404765446729342885941475255973901767789452999006930829251512838584125896638800271396526421636718038254926248125348274829978507133322706473235311152226583098563404388296719988744482832903524488799072257189868474628359381835265899188190925952210058677109238663629035869261718043931317265633474102754930218202218962863229341459444053736571084653837987501667910925975842498054631397488289024119739613741039229541913382281911571008418781343010163476650766313256614744834250457564700668360990522708057337186529532993178719525346285439086403534904789055765188886474636815047125570854364753572715129822875654693060436261537716001134618340540827866248605338438877846145191933443018608161716423010350789920121766874390551030536456192219625009756484676820900695722613180220127627788624934388940691909145595998055545067074292076719639003448721413905124552473267619034260681125193868530610493644163096313815558514269194381943639123396170005057402878670425592600889232546081413209529334054440048666570051722637905839494176702464 >>> (17 * k)) % 131072
def prev (k : ℕ) : ℕ := (92764360313416371899245877036787040716906553789790092318636035102886634781311476020854672770295912172327239834972583369890637970935913499970682642247451868758251640774514771530872366991181292340839435720065962496272292174454776126233317120318934874496998307356732564585094410738933108397087019716184446503934308757548467182892148068618924142215531800677748165659694628529866124325209327677857768255421053906090859019907000746209516111197170289975723814850826316970466998818118840503326215227345839991131785526930168106763568004289833441870343659229393998898893398658013016573660433173592690139228204970704895591807242857432842023010389206295196419784516284447847136575030477990601115201784831044192220355289333999787058031255323183219895631225420051103915335790419072298058329124290878930619175376887014970716558721024 >>> (9 * k)) % 512

def slot (k x : ℕ) : ℕ :=
  if 2 ≤ prev x ∧ prev x < k then prev x * x else 0

def valid (k : ℕ) : Prop :=
  (prev k = 0 ∨ (2 ≤ prev k ∧ prev k < k ∧ val (prev k) = k)) ∧
  (val k ≤ 302 → prev (val k) = k) ∧
  ((slot k k ≠ 0 ∧ val k = slot k k) ∨
   (slot k k = 0 ∧ k < val k ∧ val k ≤ k+2 ∧ slot k (val k) = 0 ∧
     (val k = k+2 → slot k (k+1) ≠ 0)))

instance instValid (k : ℕ) : Decidable (valid k) := by unfold valid; infer_instance

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem cert : (List.range 301).all (fun k => decide (k < 2 ∨ valid k)) = true := by
  decide +kernel

lemma valid_at {k : ℕ} (hk : 2 ≤ k) (h : k ≤ 300) : valid k := by
  have h1 := List.all_eq_true.mp cert k (List.mem_range.mpr (by omega : k < 301))
  exact (of_decide_eq_true h1).resolve_left (by omega)

def key (k : ℕ) : ℕ := k^2 * val k^3

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem keys : (List.range 301).all (fun w =>
    decide (300 < val w) || (List.range w).all (fun l =>
      decide (l < 2 ∨ val l ≤ w ∨ key l ≠ key w))) = true := by
  decide +kernel

lemma choose_at {k : ℕ} (hk : 2 ≤ k) (hb : k ≤ 300)
    (state : ∀ x, k ≤ x → x ≤ 302 → st (k-2) x = slot k x) :
    a k = val k := by
  rw [← choice_eq_a hk]
  rcases (valid_at hk hb).2.2 with ⟨occupied, chosen⟩ | ⟨zero, lt, le, clear, first⟩
  · have forced : st (k-2) k ≠ 0 := by rw [state k le_rfl (by omega)]; exact occupied
    rw [show fill (st (k-2)) k = st (k-2) by simp [fill, forced], state k le_rfl (by omega), chosen]
  · have free : st (k-2) k = 0 := (state k le_rfl (by omega)).trans zero
    obtain ⟨s, hs, blank, pick, minimal⟩ := choice_free_spec free
    rw [pick]
    have clear' : st (k-2) (val k) = 0 := (state _ lt.le (by omega)).trans clear
    have le' : k+s ≤ val k := by
      by_contra! h
      have H := minimal (val k - k) (by omega) (by omega)
      rw [show k + (val k - k) = val k by omega] at H
      exact H clear'
    by_contra h
    have h1 : val k = k+2 := by omega
    have h2 : s = 1 := by omega
    subst s
    rw [state _ (by omega) (by omega)] at blank
    exact first h1 blank

lemma state_at (n : ℕ) (hn : n ≤ 298) :
    ∀ x, n+2 ≤ x → x ≤ 302 → st n x = slot (n+2) x := by
  induction n with
  | zero =>
    intro x hx _
    simp [st, slot, show x ≠ 1 by omega]
    omega
  | succ n ih =>
    have hstate := ih (by omega)
    let k := n+2
    have hk : 2 ≤ k := by omega
    have hb : k ≤ 300 := by omega
    have choice : a k = val k := choose_at hk hb (by simpa [k] using hstate)
    intro x hx hxb
    have eq : val k = x ↔ prev x = k := by
      constructor
      · intro h
        rw [← h]
        exact (valid_at hk hb).2.1 (by omega)
      · intro h
        have hc : x ≤ 300 := by
          by_cases h' : x ≤ 300
          · exact h'
          · have hm : x = 301 ∨ x = 302 := by omega
            rcases hm with rfl | rfl <;> norm_num [prev] at h <;> omega
        rcases (valid_at (by omega : 2 ≤ x) hc).1 with h0 | hh
        · omega
        · exact h ▸ hh.2.2
    rw [st_step]
    change Function.update (fill (st n) k) (fill (st (k-2)) k k)
      (k * fill (st (k-2)) k k) x = slot (k+1) x
    rw [choice_eq_a hk, choice]
    by_cases hs : val k = x
    · rw [hs, Function.update_self]
      simp [slot, eq.mp hs, hk]
    · rw [Function.update_of_ne (Ne.symm hs)]
      have hxk : x ≠ k := by omega
      have other : fill (st n) k x = st n x := by
        unfold fill
        split <;> simp [Function.update_of_ne hxk]
      rw [other, hstate x (by omega) hxb]
      change slot k x = slot (k+1) x
      have hprev : prev x ≠ k := mt eq.mpr hs
      unfold slot
      split_ifs <;> omega

lemma prefix_eq {k : ℕ} (hk : 2 ≤ k) (hb : k ≤ 300) : a k = val k := by
  apply choose_at hk hb
  have H := state_at (k-2) (by omega)
  rwa [show k-2+2 = k by omega] at H

end ForcedPrefix

open ForcedPrefix

theorem OMA.solution : OMA.R_oeis_a381464_R2_H2_R1_H2_R1.H1 := by
  intro v q r t d hvb hq hqr hrt hv hvt aq _ av _ ordered hd qeq _ fv fq veq
  obtain ⟨w, hw, hwv, aw, awv⟩ := forced_value hv fv
  obtain ⟨l, hl, hlq, al, alq⟩ := forced_value hq fq
  have tprod : t = w*v := av.symm.trans awv
  have rprod : r = l*q := aq.symm.trans alq
  have vq : v < q := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right r h
    have h2 := Nat.mul_lt_mul_of_pos_left hrt (by omega : 0 < v)
    omega
  have lw : l < w := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right v h
    have h2 := Nat.mul_lt_mul_of_pos_left vq (by omega : 0 < l)
    omega
  have hvalw : val w = v := (prefix_eq hw (by omega)).symm.trans aw
  have hvall : val l = q := (prefix_eq hl (by omega)).symm.trans al
  have hgood := List.all_eq_true.mp keys w (List.mem_range.mpr (by omega : w < 301))
  rw [Bool.or_eq_true, decide_eq_true_eq] at hgood
  have htest := List.all_eq_true.mp (hgood.resolve_left (by omega)) l (List.mem_range.mpr lw)
  have hne : key l ≠ key w := ((of_decide_eq_true htest).resolve_left (by omega)).resolve_left (by omega)
  have hr : (r / r.gcd t) * r.gcd t = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r t)
  have ht : (t / r.gcd t) * r.gcd t = t := Nat.div_mul_cancel (Nat.gcd_dvd_right r t)
  have he : q*r^2 = v*t^2 := by
    calc
      q*r^2 = d*(t/r.gcd t)^2 * ((r/r.gcd t)*r.gcd t)^2 := by rw [hr, ← qeq]
      _ = d*(r/r.gcd t)^2 * ((t/r.gcd t)*r.gcd t)^2 := by ring
      _ = v*t^2 := by rw [ht, ← veq]
  apply hne
  unfold key
  rw [hvall, hvalw]
  calc
    l^2*q^3 = q*(l*q)^2 := by ring
    _ = v*(w*v)^2 := by rw [← rprod, ← tprod, he]
    _ = w^2*v^3 := by ring
