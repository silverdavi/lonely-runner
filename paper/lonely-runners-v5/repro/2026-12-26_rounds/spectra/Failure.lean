import Last
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
variable {D : Core} {a b m : ℤ} {y t u : ℝ}


theorem signed (x : ℝ) : ∃ j : ℤ, x=d x+j ∨ x= -d x+j := by
  refine ⟨round x,?_⟩
  rw [d_eq]
  rcases le_total 0 (x-round x) with h|h
  · rw [abs_of_nonneg h];left;ring
  · rw [abs_of_nonpos h];right;ring

theorem d_congr {x z : ℝ} {k : ℤ} (h : x=z+k) : d x=d z := by rw [h,d_shift]

theorem pin (ht : f D t=y) (hu : d u=y) :
    ∃ (c j : ℤ), u=c*t+j ∧ ∀ s : ℝ, f D s ≤ d (c*s) := by
  obtain ⟨v,hv,e⟩ := Finset.exists_mem_eq_inf' D.ne (fun v : ℕ => d (v*t))
  change f D t=d (v*t) at e
  obtain ⟨j,hj⟩ := signed (v*t)
  obtain ⟨k,hk⟩ := signed u
  rw [← e,ht] at hj
  rw [hu] at hk
  have g (s : ℝ) : f D s ≤ d (((v:ℤ):ℝ)*s) := by simpa using f_le D s hv
  have g' (s : ℝ) : f D s ≤ d (((-(v:ℤ)):ℝ)*s) := by
    rw [neg_mul,d_neg];exact g s
  rcases hj with hj|hj <;> rcases hk with hk|hk
  · exact ⟨v,k-j,by push_cast;linarith,g⟩
  · exact ⟨-v,k+j,by push_cast;linarith,g'⟩
  · exact ⟨-v,k+j,by push_cast;linarith,g'⟩
  · exact ⟨v,k-j,by push_cast;linarith,g⟩

structure Fail (D : Core) (y : ℝ) (a b m : ℤ) (t : ℝ) : Prop where
  low : 1/6 < y
  high : y < 1/4
  triple : Triple D y a b m
  miss : y ∉ spectrum D 2
  tight : f D t = y
  feas : ∃ u, Feasible D a b m y t u
  orient : ∃ j : ℤ, a*t=d (a*t)+j

theorem make_failure (g : Triple D y a b m) (lo : 1/6 < y) (hi : y < 1/4)
    (hne : y ∉ spectrum D 2) : ∃ t, Fail D y a b m t := by
  have hy : 0 < y := by linarith
  obtain ⟨t,u,ht,hf,hl⟩ := g.last hy
  have he := g.core_tight hy hi ht hf hl
  obtain ⟨j,h⟩ := signed (a*t)
  rcases h with h|h
  · exact ⟨t,lo,hi,g,hne,he,⟨u,hf⟩,j,h⟩
  refine ⟨-t,lo,hi,g,hne,by rwa [f_neg],⟨-u,?_⟩,-j,?_⟩
  · simpa only [Feasible,mul_neg,← neg_add,d_neg,f_neg] using hf
  · rw [mul_neg,d_neg,Int.cast_neg];linarith

theorem Fail.pos (g : Fail D y a b m t) : 0 < y := by linarith [g.low]
theorem Fail.mp (g : Fail D y a b m t) : (1:ℝ) ≤ m := by exact_mod_cast g.triple.mp

theorem Fail.open_point (g : Fail D y a b m t) :
    ∃ z : ℝ, y < f D z ∧ ∃ j : ℤ, a*z = d (a*z)+j := by
  have ex : ∃ z : ℝ, y < f D z := by
    by_contra! no
    obtain ⟨v,hv⟩ := D.ne
    have hc (z : ℝ) : f D z ≤ d (((v:ℤ):ℝ)*z) := by simpa using f_le D z hv
    let c : ℤ := v
    exact g.miss (integer_pair D c c g.pos g.tight.ge (g.tight.ge.trans (hc _))
      (g.tight.ge.trans (hc _)) (fun s hs _ _ => hs.not_ge (no s)))
  obtain ⟨z,hz⟩ := ex
  obtain ⟨j,h⟩ := signed (a*z)
  rcases h with h|h
  · exact ⟨z,hz,j,h⟩
  · exact ⟨-z,by rwa [f_neg],-j,by rw [mul_neg,d_neg,Int.cast_neg];linarith⟩

theorem Fail.no_end (g : Fail D y a b m t) (h : Feasible D a b m y t u) :
    y < d u ∧ y < d (u+a*t) := by
  obtain ⟨_,h1,h2,h3⟩ := h
  constructor
  · by_contra! h
    obtain ⟨c,j,e,hc⟩ := pin g.tight (le_antisymm h h1)
    apply g.miss
    apply integer_pair D (c+a) (m*c+b) g.pos g.tight.ge
    · rw [← d_congr (x:=u+a*t) (k:=j) (by push_cast;linarith)];exact h2
    · rw [← d_congr (x:=m*u+b*t) (k:=m*j) (by push_cast;rw [e];ring)];exact h3
    intro s h0 hx hz
    push_cast at hx hz
    rw [add_mul] at hx
    rw [add_mul,mul_assoc] at hz
    exact hz.not_ge (g.triple.closed _ _ h0 (h0.trans_le (hc _)) hx)
  · by_contra! h
    obtain ⟨c,j,e,hc⟩ := pin g.tight (le_antisymm h h2)
    have he : u=(c-a)*t+(j:ℝ) := by linarith
    apply g.miss
    apply integer_pair D (c-a) (m*(c-a)+b) g.pos g.tight.ge
    · rw [← d_congr (x:=u) (k:=j) (by push_cast;linarith)];exact h1
    · rw [← d_congr (x:=m*u+b*t) (k:=m*j) (by push_cast;rw [he];ring)];exact h3
    intro s h0 hx hz
    push_cast at hx hz
    rw [add_mul,mul_assoc] at hz
    apply hz.not_ge (g.triple.closed _ _ h0 hx ?_)
    rw [show ((c:ℝ)-a)*s+a*s=c*s by ring]
    exact h0.trans_le (hc _)

theorem Fail.test (g : Fail D y a b m t) (v : ℤ)
    (bad : ∀ s : ℝ, y < f D s → (∃ j : ℤ, a*s=d (a*s)+j) → d (v*s) ≤ y) : d (v*t) < y := by
  by_contra! h
  apply g.miss
  apply integer_pair D v v g.pos g.tight.ge h h
  intro s hs hv _
  obtain ⟨j,h⟩ := signed (a*s)
  rcases h with h|h
  · exact hv.not_ge (bad s hs ⟨j,h⟩)
  have hx := bad (-s) (by rwa [f_neg]) ⟨-j,by rw [mul_neg,d_neg,Int.cast_neg];linarith⟩
  rw [mul_neg,d_neg] at hx;exact hv.not_ge hx


theorem mod_close {z d' : ℝ} (j : ℤ) (l : (j:ℝ)-d' ≤ z) (u : z ≤ j+d') : d z ≤ d' := by
  rw [show z=z-j+(j:ℝ) by ring,d_shift]
  exact (d_le_abs _).trans (abs_le.mpr (by constructor <;> linarith))

theorem test_cap {z w : ℝ} (_hy : 1/6 < y) (hi : y < 1/4) (hc : y < d z) (hw : 1-3*y ≤ d w)
    (h1 : y < d (z+w)) (h2 : y < d (2*z+w)) : False := by
  let x := d z
  let p := d w
  change y < x at hc
  change 1-3*y ≤ p at hw
  have hx : x ≤ 1/2 := d_le _
  have hp : p ≤ 1/2 := d_le _
  have pos (a : y < d (x+p)) (b : y < d (2*x+p)) : False := by
    have k : x < 1-y-p := by
      by_contra! k
      exact a.not_ge (mod_close 1 (by norm_num;linarith) (by norm_num;linarith))
    exact b.not_ge (mod_close 1 (by norm_num;linarith) (by norm_num;linarith))
  have neg (a : y < d (x-p)) (b : y < d (2*x-p)) : False := by
    have k : x < p-y := by
      by_contra! k
      exact a.not_ge (mod_close 0 (by norm_num;linarith) (by norm_num;linarith))
    exact b.not_ge (mod_close 0 (by norm_num;linarith) (by norm_num;linarith))
  obtain ⟨i,hi⟩ := signed z
  obtain ⟨j,hj⟩ := signed w
  change z=x+i ∨ z= -x+i at hi
  change w=p+j ∨ w= -p+j at hj
  rcases hi with h|h <;> rcases hj with g|g
  · rw [d_congr (z:=x+p) (k:=i+j) (by push_cast;linarith)] at h1
    rw [d_congr (z:=2*x+p) (k:=2*i+j) (by push_cast;linarith)] at h2
    exact pos h1 h2
  · rw [d_congr (z:=x-p) (k:=i+j) (by push_cast;linarith)] at h1
    rw [d_congr (z:=2*x-p) (k:=2*i+j) (by push_cast;linarith)] at h2
    exact neg h1 h2
  · rw [d_congr (z:= -(x-p)) (k:=i+j) (by push_cast;linarith),d_neg] at h1
    rw [d_congr (z:= -(2*x-p)) (k:=2*i+j) (by push_cast;linarith),d_neg] at h2
    exact neg h1 h2
  · rw [d_congr (z:= -(x+p)) (k:=i+j) (by push_cast;linarith),d_neg] at h1
    rw [d_congr (z:= -(2*x+p)) (k:=2*i+j) (by push_cast;linarith),d_neg] at h2
    exact pos h1 h2

theorem Fail.test_high (g : Fail D y a b m t) (v : ℤ)
    (good : ∀ s : ℝ, y < f D s → (∃ j : ℤ, a*s=d (a*s)+j) → 1-3*y ≤ d (v*s)) :
    1-3*y < d (v*t) := by
  by_contra! h
  obtain ⟨c,i,e,hc⟩ := pin g.tight (u:=y)
    (by rw [d_small,abs_of_pos g.pos];rw [abs_of_pos g.pos];linarith [g.high])
  obtain ⟨w,j,he,hw⟩ : ∃ (w j : ℤ), w*t=d (v*t)+j ∧ ∀ s : ℝ, d (w*s)=d (v*s) := by
    obtain ⟨j,hv⟩ := signed (v*t)
    rcases hv with hv|hv
    · exact ⟨v,j,hv,fun _ => rfl⟩
    · exact ⟨-v,-j,by push_cast;linarith,fun s => by push_cast;rw [neg_mul,d_neg]⟩
  apply g.miss
  apply integer_pair D (c+w) (2*c+w) g.pos g.tight.ge
  · rw [d_congr (z:=y+d (v*t)) (k:=j-i) (by push_cast;linarith)]
    exact d_lower (by linarith [d_nonneg (v*t)]) (by linarith [g.pos])
  · rw [d_congr (z:=2*y+d (v*t)) (k:=j-2*i) (by push_cast;linarith)]
    exact d_lower (by linarith [d_nonneg (v*t),g.pos]) (by linarith)
  intro s hs h1 h2
  have hg : 1-3*y ≤ d (v*s) := by
    obtain ⟨j,h⟩ := signed (a*s)
    rcases h with h|h
    · exact good s hs ⟨j,h⟩
    have hx := good (-s) (by rwa [f_neg]) ⟨-j,by rw [mul_neg,d_neg,Int.cast_neg];linarith⟩
    rwa [mul_neg,d_neg] at hx
  apply test_cap g.low g.high (hs.trans_le (hc s)) (show 1-3*y ≤ d (w*s) by rwa [hw])
  · push_cast at h1;rw [add_mul] at h1;exact h1
  · push_cast at h2;rw [add_mul,mul_assoc] at h2;exact h2

end FixedCore.Quarter
