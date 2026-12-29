import Contact
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000

variable {n : ℕ} {v w : ℤ}

theorem strict_band {z : ℝ} {j : ℤ}
    (h1 : 4*(j:ℝ)+1+E n < z) (h2 : z < 4*(j:ℝ)+3-E n) : Y n < d (z/4) := by
  rw [show z/4 = z/4-j+(j:ℝ) by ring,d_shift]
  unfold Y;exact d_strict (by linarith) (by linarith)

theorem cover (p : Candidate n v w) {l r k : ℝ} (idx : ∃ j : ℤ, v-k=4*(j:ℝ)+3)
    (ll : 1/3 ≤ l) (rr : r ≤ H n) (lr : l < r)
    (vl : k+E n ≤ A n v*l) (vr : A n v*r ≤ k+2-E n) :
    ∃ m : ℤ, w-A n w*l ≤ 4*(m:ℝ)+1+E n ∧ 4*(m:ℝ)-1-E n ≤ w-A n w*r := by
  obtain ⟨j,hj⟩ := idx
  have hv := ap n p.hv
  have hw := ap n (p.hv.trans p.hw)
  have cap (z : ℝ) (zl : w-A n w*r < z) (zu : z < w-A n w*l) : d (z/4) ≤ Y n := by
    let x := (w-z) / A n w
    have he : A n w*x = w-z := mul_div_cancel₀ _ hw.ne'
    have xl : l < x := lt_of_mul_lt_mul_left (by linarith : A n w*l < A n w*x) hw.le
    have xu : x < r := lt_of_mul_lt_mul_left (by linarith : A n w*x < A n w*r) hw.le
    rw [show z=(w:ℝ)-A n w*x by linarith]
    apply p.cap _ (ll.trans_lt xl) (xu.trans_le rr)
    apply strict_band (j:=j)
    · linarith [mul_lt_mul_of_pos_left xu hv]
    · linarith [mul_lt_mul_of_pos_left xl hv]
  let z := ((w-A n w*r)+(w-A n w*l))/2
  have zl : w-A n w*r < z := by unfold z;linarith [mul_lt_mul_of_pos_left lr hw]
  have zu : z < w-A n w*l := by unfold z;linarith [mul_lt_mul_of_pos_left lr hw]
  have hz := cap z zl zu
  let m := round (z/4)
  rw [d_eq,abs_le] at hz
  change -(Y n) ≤ z/4-m ∧ z/4-m ≤ Y n at hz
  unfold Y at hz
  have he := es p.hn
  refine ⟨m,?_,?_⟩
  · by_contra! h
    obtain ⟨u,ul,ur⟩ := exists_between (lt_min h (show 4*(m:ℝ)+1+E n < 4*m+3-E n by linarith))
    exact (cap u (by linarith) (lt_min_iff.mp ur).1).not_gt (strict_band ul (lt_min_iff.mp ur).2)
  · by_contra! h
    obtain ⟨u,ul,ur⟩ := exists_between (max_lt h (show 4*(m:ℝ)-3+E n < 4*m-1-E n by linarith))
    have hl := (max_lt_iff.mp ul).2
    exact (cap u (max_lt_iff.mp ul).1 (by linarith)).not_gt
      (strict_band (j:=m-1) (by push_cast;linarith) (by push_cast;linarith))

theorem width (p : Candidate n v w) {l r k : ℝ} (idx : ∃ j : ℤ, v-k=4*(j:ℝ)+3)
    (ll : 1/3 ≤ l) (rr : r ≤ H n) (lr : l < r)
    (vl : k+E n ≤ A n v*l) (vr : A n v*r ≤ k+2-E n) :
    A n w*(r-l) ≤ 2+2*E n := by
  obtain ⟨m,hl,hr⟩ := cover p idx ll rr lr vl vr
  linarith

theorem full (p : Candidate n v w) {k : ℝ} (idx : ∃ j : ℤ, v-k=4*(j:ℝ)+3)
    (ll : A n v/3 ≤ k+E n) (rr : k+2-E n ≤ A n v * H n) :
    ((w-v:ℤ):ℝ) ≤ 2.01*A n v ∧
    ∃ m : ℤ, m%4=2 ∧
      ((w-v:ℤ):ℝ) - A n (w-v)*((k+E n)/A n v) ≤ m+2*E n ∧
      m-2*E n ≤ ((w-v:ℤ):ℝ) - A n (w-v)*((k+2-E n)/A n v) := by
  have h := ap n p.hv
  have he := es p.hn
  let l := (k+E n)/A n v
  let r := (k+2-E n)/A n v
  have el : A n v*l = k+E n := mul_div_cancel₀ _ h.ne'
  have er : A n v*r = k+2-E n := mul_div_cancel₀ _ h.ne'
  obtain ⟨m,hl,hr⟩ := cover p (l:=l) (r:=r) idx
    ((le_div_iff₀ h).mpr (by linarith)) ((div_le_iff₀ h).mpr (by linarith))
    ((div_lt_div_iff_of_pos_right h).mpr (by linarith)) el.ge er.le
  have hd : A n (w-v)=A n w-A n v := by unfold A;push_cast;ring
  constructor
  · have e : A n (w-v)*(2-2*E n) ≤ 4*E n*A n v := by
      have hh : A n (w-v)*(r-l) ≤ 4*E n := by rw [hd];linarith
      have eh : A n v*(r-l)=2-2*E n := by linarith
      rw [← eh,mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hh h.le).trans_eq (mul_comm _ _)
    have f' : ((w-v:ℤ):ℝ)*(2-2*E n) ≤ 4*A n v := by
      apply le_of_mul_le_mul_left _ (ep n)
      unfold A at e ⊢;linarith
    have ha : (0:ℝ) < ((w-v:ℤ):ℝ) := by exact_mod_cast sub_pos.mpr p.hw
    linarith [mul_lt_mul_of_pos_left he ha]
  · obtain ⟨j,hj⟩ := idx
    refine ⟨4*(m-j)-2, by omega, ?_,?_⟩ <;> rw [hd] <;> push_cast <;>
      dsimp [l,r] at * <;> linarith

theorem no_full_small (p : Candidate n v w) (hs : (w-v:ℤ) < 25)
    {k : ℝ} (idx : ∃ j : ℤ, v-k=4*(j:ℝ)+3)
    (ll : A n v/3 ≤ k+E n) (rr : k+2-E n ≤ A n v * H n)
    (late : A n v < k+2-E n) : False := by
  obtain ⟨bd,m,hm,hl,hr⟩ := full p idx ll rr
  have h := ap n p.hv
  have hp := ap n (sub_pos.mpr p.hw)
  have he := es p.hn
  have hh : A n (w-v) < 25*0.003 :=
    lt_trans (mul_lt_mul_of_pos_right (by exact_mod_cast hs) (ep n))
      (mul_lt_mul_of_pos_left he (by norm_num : (0:ℝ) < 25))
  have er : (k+2-E n)/A n v ≤ H n := (div_le_iff₀ h).mpr (by linarith)
  have el : (k+E n)/A n v < 3 :=
    ((div_lt_div_iff_of_pos_right h).mpr (by linarith : k+E n < k+2-E n)).trans
      (er.trans_lt (hbounds p.hn).2)
  have gt := mul_lt_mul_of_pos_left ((one_lt_div h).mpr late) hp
  have mm : w-v=m := by
    have lo : (w-v:ℤ) > m-1 := by exact_mod_cast (show ((w-v:ℤ):ℝ) > m-1 by linarith)
    have hi : (w-v:ℤ) < m+1 := by exact_mod_cast
      (show ((w-v:ℤ):ℝ) < m+1 by linarith [mul_lt_mul_of_pos_left el hp])
    omega
  have h2 : 2*E n ≤ A n (w-v) := by
    have := p.hw
    apply mul_le_mul_of_nonneg_right _ (ep n).le
    exact_mod_cast (show 2 ≤ w-v by omega)
  rw [← mm] at hr;linarith


theorem early (p : Candidate n v w) : A n v < 3.1 := by
  by_contra! h
  let a := A n v
  let e := E n
  let d := ((w-v:ℤ):ℝ)
  have ap' : 0 < a := ap n p.hv
  have ep' : 0 < e := ep n
  have es' : e < 0.003 := es p.hn
  have hs : 2.95*a < a*H n := by
    linarith [mul_lt_mul_of_pos_left (hbounds p.hn).1 ap']
  let j := ⌊((v:ℝ)-3-a)/4⌋
  let k := (v:ℝ)-3-4*j
  have kl : a ≤ k := by unfold k j;linarith [Int.floor_le (((v:ℝ)-3-a)/4)]
  have ku : k < a+4 := by unfold k j;linarith [Int.lt_floor_add_one (((v:ℝ)-3-a)/4)]
  change 3.1 ≤ a at h
  have ki : ∃ i : ℤ, v-k=4*(i:ℝ)+3 := ⟨j, by unfold k;ring⟩
  have ll : a/3 ≤ k+e := by linarith
  have rr : k+2-e ≤ a*H n := by linarith
  have hd : 25 ≤ d := by
    unfold d
    exact_mod_cast (show 25 ≤ w-v by
      by_contra! h'
      exact no_full_small p h' ki ll rr (by change a < k+2-e;linarith))
  obtain ⟨hb,m,hm,hl,hr⟩ := full p ki ll rr
  change d ≤ 2.01*a at hb
  have dp : 0 < d := by linarith
  let i := ⌊a/d⌋ + 1
  let D := 4*(i:ℝ)
  have dl : 4*a < d*D := by
    have f' := (div_lt_iff₀ dp).mp (Int.lt_floor_add_one (a/d))
    unfold D i;push_cast;linarith
  have du : d*D ≤ 4*a+4*d := by
    have f' := (le_div_iff₀ dp).mp (Int.floor_le (a/d))
    unfold D i;push_cast;linarith
  have dpos : 0 < D := pos_of_mul_pos_right (by linarith : 0 < d*D) dp.le
  have dd : D ≤ 4*a/25+4 := by
    have hh := mul_le_mul_of_nonneg_right hd (show 0 ≤ D-4 by
      unfold D i;push_cast;linarith [show (0:ℝ) ≤ ⌊a/d⌋ by
        exact_mod_cast Int.floor_nonneg.mpr (div_nonneg ap'.le dp.le)])
    linarith
  have ki' : ∃ z : ℤ, v-(k+D)=4*(z:ℝ)+3 := ⟨j-i, by unfold k D;push_cast;ring⟩
  obtain ⟨_,m',hm',hl',hr'⟩ := full p ki'
    (by change a/3 ≤ k+D+e;linarith) (by change k+D+2-e ≤ a*H n;linarith)
  let x := (k+e)/a
  let x' := (k+D+e)/a
  have eq : a*(x'-x) = D := by unfold x x';field_simp;ring
  have l1 : d-d*e*x ≤ m+2*e := hl
  have l2 : d-d*e*x' ≤ m'+2*e := hl'
  have r1 : m-2*e ≤ d-d*e*x := by
    change m-2*e ≤ d-d*e*((k+2-e)/a) at hr
    exact hr.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right ap').mpr (by linarith)) (mul_pos dp ep').le) _)
  have r2 : m'-2*e ≤ d-d*e*x' := by
    change m'-2*e ≤ d-d*e*((k+D+2-e)/a) at hr'
    exact hr'.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left
      ((div_le_div_iff_of_pos_right ap').mpr (by linarith)) (mul_pos dp ep').le) _)
  have span : 4 < d*(x'-x) ∧ d*(x'-x) ≤ 13 := by
    rw [← eq] at dl du
    constructor
    · apply lt_of_mul_lt_mul_left _ ap'.le;linarith
    · apply le_of_mul_le_mul_left _ ap';linarith
  have mp : m' < m := by exact_mod_cast
    (show (m':ℝ) < m by linarith only [l1,r2,mul_lt_mul_of_pos_right span.1 ep'])
  have mq : m < m'+1 := by exact_mod_cast
    (show (m:ℝ) < m'+1 by linarith only [l2,r1,mul_le_mul_of_nonneg_right span.2 ep'.le,es'])
  omega

theorem no_full (p : Candidate n v w)
    {k : ℝ} (idx : ∃ j : ℤ, v-k=4*(j:ℝ)+3)
    (ll : A n v/3 ≤ k+E n) (rr : k+2-E n ≤ A n v * H n)
    (late : A n v < k+2-E n) : False := by
  have h := (full p idx ll rr).1
  have hs : w-v < 25 := by exact_mod_cast
    (show ((w-v:ℤ):ℝ) < 25 by linarith [early p])
  exact no_full_small p hs idx ll rr late

end FixedCore.Quarter
