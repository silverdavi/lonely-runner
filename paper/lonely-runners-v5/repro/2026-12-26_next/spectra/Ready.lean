import Mixed
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1500000

variable {s n N W q : ℕ} {u v : Fin (s+4) → ℕ} {h : Scheme n W u}
    {hn : 100000 ≤ n} {V : Sub 4} {l : Fin 4}

def Prepared (hn : 100000 ≤ n) (V : Sub 4) (l : Fin 4) (N : ℕ) : Prop :=
   (∃ (b : Fin 4 → ℕ) (F : Finset (Fin 4)), (∀ i, b i ≤ N) ∧
     (∀ t : ℝ, y n < f (fixed hn) t → ∃ i ∈ F, d (b i*t) ≤ y n) ∧
     ∀ x ∈ V, ∀ i ∈ F, x (some i)=b i*x none) ∨
   ∃ b p : Rows, Line (fixed hn) (y n) V l b p ∧ Bi p ∧ (∃ i, p i=1) ∧ InRange N b p

theorem prepare (a : Template (fixed hn) (y n) V) (l : Fin 4) :
    ∀ᶠ N in atTop, Prepared hn V l N := by
  rcases a with ⟨b,F,_,cover,eq⟩|⟨b,p,e⟩
  · have z : ∀ᶠ N in atTop, ∀ i, b i ≤ N := eventually_all.mpr fun i => eventually_ge_atTop (b i)
    exact z.mono fun _ bnd => Or.inl ⟨b,F,bnd,cover,eq⟩
  obtain ⟨b,p,line⟩ := oriented e l
  obtain ⟨lo,hi⟩ := y_bounds hn
  have h1 : y n < f (fixed hn) (seedTime n) := by simpa using strict_grid hn (can hn (j:=0) (by decide))
  have h9 : y n < f (fixed hn) (9*seedTime n) := by
    have c := strict_grid hn (can hn (j:=1) (by decide))
    norm_num at c;exact c
  obtain ⟨p,line,u,bi⟩ := Form line hi lo h1 h9
  have z : ∀ᶠ N in atTop, InRange N b p := eventually_all.mpr fun i =>
    eventually_all.mpr fun j => eventually_ge_atTop _
  exact z.mono fun _ bnd => Or.inr ⟨b,p,line,bi,u,bnd⟩

theorem bound_all {B : Finset (Sub 4)} (a : Catalogue (fixed hn) (y n) B) :
    ∃ N : ℕ, (∀ v ∈ (fixed hn).speeds, v ≤ N) ∧ ∀ V ∈ B, ∀ l : Fin 4, Prepared hn V l N := by
  have z : ∀ᶠ N : ℕ in atTop, ∀ v ∈ (fixed hn).speeds, v ≤ N :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  have d : ∀ᶠ N : ℕ in atTop, ∀ V ∈ B, ∀ l : Fin 4, Prepared hn V l N :=
    (eventually_all_finset _).mpr fun V hv => eventually_all.mpr (prepare (a.1 V hv).2)
  exact (z.and d).exists

structure Ready (h : Scheme n W u) (q : ℕ) : Prop where
  guard : Guard h q
  tiny : step s n W q < 1/1000000
  gap : step s n W q < delta n/2
  lock : W*step s n W q < 1/1000
  endcap : edge n*step s n W q < 1/10000
  right : period n*(100*step s n W q) ≤ -offset n

theorem ready (h : Scheme n W u) : ∀ᶠ q in atTop, Ready h q := by
  obtain ⟨dp,_,_,_,mp,_,neg,_⟩ := scales h.big
  have wp : (0:ℝ) < W := by exact_mod_cast h.pos
  have ep : (0:ℝ) < edge n := by rw [eqL];positivity
  filter_upwards [guarding h,eventual_small h (show (0:ℝ) < 1/1000000 by norm_num),
    eventual_small h (show 0 < delta n/2 by positivity),
    eventual_small h (show 0 < 1/1000/(W:ℝ) by positivity),
    eventual_small h (show 0 < 1/10000/(edge n:ℝ) by positivity),
    eventual_small h (show 0 < -offset n/(100*period n) by exact div_pos (neg_pos.mpr neg) (by positivity))]
      with q guard tiny gap lock endcap right
  rw [lt_div_iff₀ wp] at lock
  rw [lt_div_iff₀ ep] at endcap
  rw [lt_div_iff₀ (by positivity)] at right
  exact ⟨guard,tiny,gap,by linarith,by linarith,by linarith⟩

theorem raise_aux (full : Complete n W u) (d : Ready h q) (hp : 0 < q)
    {i : Fin (s+4)} (hi : i ∈ aux s) :
    Highlight (extra W u q i) (time n+step s n W q) := by
  obtain ⟨b,hb⟩ := h.period
  let v := extra W u q i
  let A := v*time n
  let B := v*(time n+step s n W q)
  have eq : A=u i*time n + ((b*q^(i.val-3):ℤ):ℝ) := by
    unfold A v extra;push_cast
    linarith only [congrArg (fun x : ℝ => x*q^(i.val-3)) hb]
  have da := d_close (a:=A) (b:=B)
  have db := d_close (a:=B) (b:=A)
  have tin := (lt_min_iff.mp (d.guard i hi)).2
  have ep : 0 < step s n W q := (parameters h.big (exponent_pos s h.pos hp)).fine.1
  have c : |B-A| < 1/10000000 := by
    unfold B A;rw [mul_add,add_sub_cancel_left,abs_of_nonneg (by positivity)];exact tin
  rw [abs_sub_comm] at da
  have x : Safe A := by unfold Safe;rw [eq,d_shift];exact full.1 i hi
  refine Or.inr ?_
  push_cast
  change 1259/10000 < FixedCore.d B ∧ (FixedCore.d B < 246/1000 ∨ 254/1000 < FixedCore.d B)
  refine ⟨by linarith only [x.1,c,da],?_⟩
  rcases x.2.1 with e|e
  · exact Or.inl (by linarith only [db,e,c])
  · exact Or.inr (by linarith only [da,e,c])

theorem raise_fast (hn : 100000 ≤ n) {a : ℕ} (ap : 1 ≤ a) :
    Highlight (fast n a) (time n+eta n a) := by
  refine Or.inl ⟨⟨(4*(coarse n:ℤ)+1)*period n+2+(edge n+1)*a,?_⟩,?_⟩
  · unfold fast edge;push_cast;ring
  · push_cast
    have p := parameters hn ap
    have eq : fast n a*(time n+eta n a)=1/8+delta n-eta n a+mark n a := by
      have b := fast_phase n a
      unfold band at b;unfold delta at b ⊢;linarith only [b]
    rw [eq,d_shift]
    exact lt_of_le_of_lt (d_le_abs _) (abs_lt.mpr (by constructor <;>
      linarith only [p.bounds.1,p.fine.1,(scales hn).2.1]))

theorem obtain_live {h : Scheme n (width n N) u} (full : Complete n (width n N) u)
    (r : Ready h q) (rv : Rival h q v) {i : Fin (s+4)} (out : i ∉ trio s) :
    ∃ t, Live h.big (exponent s (width n N) q) N t ∧
      Protect n (width n N) (step s n (width n N) q) t ∧
      (∀ j, y n-step s n (width n N) q ≤ d (v j*t)) ∧
      Highlight (v i) (time n+step s n (width n N) q) := by
  obtain ⟨hp,track,⟨t,good⟩,_⟩ := rv
  have ap := exponent_pos s h.pos hp
  have eq : value s n (width n N) q=y n-step s n (width n N) q := by
    unfold value level band y step;ring
  simp only [Good,Pi.smul_apply,smul_eq_mul,vec,eq,mul_comm t,one_mul] at good
  have auxgood (j) (hj : j ∈ aux s) : y n-step s n (width n N) q ≤ d (extra (width n N) u q j*t) := by
    have l := (aux_spec j).mp hj
    simpa only [track j l.le,ite_eq_right (ne_of_gt l)] using good.2 j
  refine ⟨t,⟨ap,(parameters h.big ap).fine.1,r.tiny,r.lock,r.endcap,r.right,good.1,?_⟩,
    protected_at h full r.guard r.gap auxgood,good.2,?_⟩
  · let m : Fin (s+4) := ⟨3,by omega⟩
    simpa only [track m (by simp [m]),step,ite_eq_left (show m.val=3 from rfl)] using good.2 m
  · have l : 3 ≤ i.val := le_of_not_gt (by rwa [← trio_spec])
    rw [track i l];split
    · exact raise_fast h.big ap
    · exact raise_aux full r hp ((aux_spec _).mpr (by omega))
end FixedCore.Third.Family
