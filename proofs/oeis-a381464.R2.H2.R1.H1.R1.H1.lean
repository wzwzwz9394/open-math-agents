import OMAReductions.R_oeis_a381464_R2_H2_R1_H1_R1

open OMA.S_oeis_a381464 OMA.R_oeis_a381464_R2

-- Credit: @MBimrose for the sequence history lemmas in R2.
-- A free q skips only products j*a(j). For the possible square ratios, a
-- residue check finds a skipped cell failing that condition at r-1 or r-2.
namespace FreePrefix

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

-- A set of residues modulo 1050 containing every product m*a(m) in the prefix.
-- Only the inclusion is used, so collisions in this bitset are harmless.
def marked (x : ℕ) : Bool := decide (((3016396826273176556763846870999124116918150546778553597599806504572543267196847030330084441325159120531931616460259921206107680960280780741435804289454285132174746193668584760119933703477371583935965736929892903123137312302211073034820519631814298484072702156900089376382396746756757195343887820089716734854603997253 : ℕ) >>> (x % 1050)) % 2 = 1)

set_option maxRecDepth 4000 in
theorem marks : (List.range 301).all (fun m => decide (m < 2) || marked (m * val m)) = true := by
  decide +kernel

def test (v R T : ℕ) : Bool :=
  let q := v / R^2 * T^2
  let r := val v / T * R
  decide (T ≤ R) || decide (val v % T ≠ 0) || decide (r ≤ q) ||
    (decide (q+2 < r) && (!marked (r-1) || !marked (r-2)))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 5000000 in
theorem arithmetic : (List.range 301).all (fun v =>
    decide (v < 2) || decide (val v < 2*v) || (List.range 18).all (fun R =>
      decide (R = 0) || decide (v % R^2 ≠ 0) ||
        (List.range (7*R)).all (fun T => test v R T))) = true := by
  decide +kernel

lemma intermediate {q r j : ℕ} (hq : 2 ≤ q) (free : st (q-2) q = 0) (aq : a q = r)
    (qj : q < j) (jr : j < r) (bound : j < 300^2) : marked j = true := by
  obtain ⟨s, _, _, pick, minimal⟩ := choice_free_spec free
  rw [choice_eq_a hq, aq] at pick
  have occupied := minimal (j-q) (by omega) (by omega)
  rw [show q+(j-q) = j by omega] at occupied
  obtain ⟨i, hi, hiq, ai, _⟩ := pre_history hq qj.le occupied
  obtain ⟨m, hm, hmi, am, ai'⟩ :=
    forced_value hi (distant_target_forced hi hiq qj free ai)
  have he : m*i = j := ai'.symm.trans ai
  have mb : m ≤ 300 := by
    by_contra! h
    have hs := Nat.mul_le_mul (by omega : 300 ≤ m) (by omega : 300 ≤ i)
    rw [pow_two] at bound
    omega
  have h := List.all_eq_true.mp marks m (List.mem_range.mpr (by omega : m < 301))
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  have h' := h.resolve_left (by omega)
  rwa [← prefix_eq hm mb, am, he] at h'

end FreePrefix

open FreePrefix

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a381464_R2_H2_R1_H1_R1.H1 := by
  intro v q r t d hvb hq hqr hrt hv _ aq _ av _ _ hd qeq _ fv fq veq
  obtain ⟨w, hw, hwv, _, awv⟩ := forced_value hv fv
  have tprod : t = w*v := av.symm.trans awv
  have vt : 2*v ≤ t := by rw [tprod]; exact Nat.mul_le_mul_right _ hw
  have tsq : t < v^2 := by rw [tprod, pow_two]; exact Nat.mul_lt_mul_of_pos_right hwv (by omega)
  have tb : t < 300^2 := lt_of_lt_of_le tsq (Nat.pow_le_pow_left hvb 2)
  let R := r / r.gcd t
  let T := t / r.gcd t
  have rg : R * r.gcd t = r := Nat.div_mul_cancel (Nat.gcd_dvd_left r t)
  have tg : T * r.gcd t = t := Nat.div_mul_cancel (Nat.gcd_dvd_right r t)
  change v = d * R^2 at veq
  change q = d * T^2 at qeq
  have hR : 0 < R := Nat.div_gcd_pos_of_pos_left t (by omega : 0 < r)
  have hT : 0 < T := Nat.div_gcd_pos_of_pos_right r (by omega : 0 < t)
  have Rb : R < 18 := by
    have hh : R^2 ≤ v := by rw [veq]; exact Nat.le_mul_of_pos_left _ hd
    by_contra! h
    have hbad := Nat.pow_le_pow_left h 2
    omega
  have hrt' : r*T = t*R := by
    calc
      r*T = (R*r.gcd t)*T := by rw [rg]
      _ = (T*r.gcd t)*R := by ring
      _ = t*R := by rw [tg]
  have RT : R < T := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left r h
    have h2 := Nat.mul_lt_mul_of_pos_right hrt hR
    omega
  have Tb : T < 7*R := by
    have hmul : d*T^3 < d*(300*R^3) := by
      calc
        d*T^3 = q*T := by rw [qeq]; ring
        _ < r*T := Nat.mul_lt_mul_of_pos_right hqr hT
        _ = t*R := hrt'
        _ < v^2 * R := Nat.mul_lt_mul_of_pos_right tsq hR
        _ = d*(v*R^3) := by rw [veq]; ring
        _ ≤ d*(300*R^3) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hvb)
    have hj := Nat.lt_of_mul_lt_mul_left hmul
    by_contra! h
    have hc := Nat.pow_le_pow_left h 3
    rw [mul_pow] at hc
    exact (not_lt_of_ge ((Nat.mul_le_mul_right (R^3) (by decide : 300 ≤ 7^3)).trans hc)) hj
  have dm : v % R^2 = 0 := Nat.mod_eq_zero_of_dvd (by rw [veq]; exact Nat.dvd_mul_left _ _)
  have tm : t % T = 0 := Nat.mod_eq_zero_of_dvd ⟨r.gcd t, tg.symm⟩
  have qn : v / R^2 * T^2 = q := by rw [veq, Nat.mul_div_cancel _ (by positivity : 0 < R^2), ← qeq]
  have rn : t / T * R = r := by
    rw [show t / T = r.gcd t from Nat.div_eq_of_eq_mul_right hT tg.symm, Nat.mul_comm, rg]
  have hvval : val v = t := (prefix_eq hv hvb).symm.trans av
  have hcert := List.all_eq_true.mp arithmetic v (List.mem_range.mpr (by omega : v < 301))
  simp only [Bool.or_eq_true, decide_eq_true_eq, hvval] at hcert
  have hr := List.all_eq_true.mp (hcert.resolve_left (by omega)) R (List.mem_range.mpr Rb)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hr
  have ht := List.all_eq_true.mp (hr.resolve_left (by omega)) T (List.mem_range.mpr Tb)
  simp only [test, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    hvval, rn, qn] at ht
  obtain ⟨gap, absent⟩ := ht.resolve_left (by omega)
  have m1 := intermediate hq fq aq (j:=r-1) (by omega) (by omega) (by omega)
  have m2 := intermediate hq fq aq (j:=r-2) (by omega) (by omega) (by omega)
  simp [m1, m2] at absent
