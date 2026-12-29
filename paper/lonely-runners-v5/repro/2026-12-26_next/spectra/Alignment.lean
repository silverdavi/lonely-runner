import Lock
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1000000

variable {n N a : ℕ} {t t' : ℝ}

theorem edge_member (hn : 100000 ≤ n) : edge n ∈ (fixed hn).speeds := by
  change edge n ∈ pool _ _ _ _ _ _
  apply Finset.mem_union.mpr
  right
  apply Finset.mem_union.mpr
  left
  unfold rates
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
    ⟨coarse n,Finset.mem_range.mpr (by omega),by unfold edge;ring⟩))

structure Live (hn : 100000 ≤ n) (a N : ℕ) (t : ℝ) : Prop where
  ap : 1 ≤ a
  ep : 0 < eta n a
  tiny : eta n a < 1/1000000
  lock : width n N*eta n a < 1/1000
  endcap : edge n*eta n a < 1/10000
  right : period n*(100*eta n a) ≤ -offset n
  low : y n-eta n a ≤ f (fixed hn) t
  q : y n-eta n a ≤ d (fast n a*t)

theorem Live.away {hn : 100000 ≤ n} (h : Live hn a N t)
    (near : |t-time n| ≤ 100*eta n a) : eta n a ≤ t-time n := by
  have p := parameters hn h.ap
  have l := h.low.trans (f_le _ _ (edge_member hn))
  have eq : edge n*time n=y n+a0 n := by unfold y delta;linarith only [eqT n]
  have g := h.q.trans (d_lift_bound _ (mark n a))
  have q : fast n a*(time n+eta n a)=1/8+delta n-eta n a+mark n a := by
    have b := fast_phase n a
    unfold band at b;unfold delta at b ⊢;linarith only [b]
  have yl : 1/8 < y n-eta n a := by
    unfold y;linarith only [p.bounds.1]
  have b : -eta n a ≤ edge n*(t-time n) := by
    have x := l.trans (d_lift_bound _ (a0 n))
    have z := mul_le_mul_of_nonneg_left (abs_le.mp near).1 (Nat.cast_nonneg (α:=ℝ) (edge n))
    rw [abs_of_nonneg (by linarith only [eq,z,h.endcap,yl,h.ep])] at x
    linarith only [eq,x]
  have f := p.fine
  obtain ⟨_,hm,he⟩ := p.growth
  have qp : (0:ℝ) < fast n a := by linarith only [hm,he,p.q]
  have rs : -(1/6) ≤ fast n a*((t-time n)-eta n a) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < edge n by linarith)
    linarith only [mul_le_mul_of_nonneg_left b qp.le,f.2.2.2.2]
  by_contra! lt
  have u := mul_lt_mul_of_pos_left lt qp
  unfold y at g yl
  exact (not_lt.mpr g) (abs_lt.mpr (by constructor <;> linarith only [yl,rs,q,u]))

theorem Live.strict {hn : 100000 ≤ n} (h : Live hn a N t)
    (near : |t-time n| ≤ 100*eta n a) : y n < f (fixed hn) t := by
  apply strict_right hn (by linarith only [h.away near,h.ep])
  exact (mul_le_mul_of_nonneg_left (abs_le.mp near).2 (Nat.cast_nonneg _)).trans h.right

def Twin (t t' : ℝ) := ∀ k : ℤ, d (k*t)=d (k*t')
theorem Twin.nat (h : Twin t t') (k : ℕ) : d (k*t)=d (k*t') := by simpa using h k
theorem Twin.core (h : Twin t t') (C : Core) : f C t=f C t' := by
  unfold f
  exact Finset.inf'_congr _ rfl fun i _ => h.nat i
theorem Live.flip {hn : 100000 ≤ n} (h : Live hn a N t) (e : Twin t t') :
    Live hn a N t' :=
  ⟨h.ap,h.ep,h.tiny,h.lock,h.endcap,h.right,by rw [← e.core];exact h.low,
    by rw [← e.nat];exact h.q⟩

theorem align {K H r : ℤ} (q : Protect n (width n N) (eta n a) t)
    (ep : 0 < eta n a) (b : Border n N (eta n a) t K H r) :
    ∃ t', Twin t t' ∧ |t'-time n| ≤ 100*eta n a := by
  obtain ⟨S,hS,hs,_⟩ := b.source ep
  obtain ⟨i,ei|ei⟩ := q S hS hs
  · exact ⟨t-i,fun k => d_int k (j:=i) (by ring),by rw [ei] at hs;ring_nf at hs ⊢;exact hs⟩
  · refine ⟨-(t-i),fun k => ?_,?_⟩
    · rw [mul_neg,d_neg];exact d_int k (j:=i) (by ring)
    · rw [ei] at hs
      rw [show -(t-i)-time n= -(t-(-time n+i)) by ring,abs_neg];exact hs

theorem Live.better {hn : 100000 ≤ n} (h : Live hn a N t)
    (q : Protect n (width n N) (eta n a) t)
    (c : ∀ v ∈ (fixed hn).speeds, v ≤ N) : y n < f (fixed hn) t := by
  by_contra! le
  obtain ⟨v,hv,e⟩ := Finset.exists_mem_eq_inf' (fixed hn).ne (fun v => d (v*t))
  have e' : f (fixed hn) t=d (v*t) := e
  obtain ⟨K,r,b⟩ := single_border (c v hv)
    (show 0 < y n-eta n a by unfold y;linarith [(scales hn).1,h.tiny])
    (h.low.trans_eq e') (e'.symm.trans_le le)
  obtain ⟨x,g,hx⟩ := align q h.ep b
  exact le.not_gt (by rw [g.core];exact (h.flip g).strict hx)

theorem Live.stationary {hn : 100000 ≤ n} (h : Live hn a N t)
    (q : Protect n (width n N) (eta n a) t)
    {v : ℕ} (vn : v ≤ N) (l : y n-eta n a ≤ d (v*t)) : y n < d (v*t) := by
  by_contra! le
  have p : 0 < y n-eta n a := by unfold y;linarith [(scales hn).1,h.tiny]
  obtain ⟨K,r,b⟩ := single_border vn p l le
  obtain ⟨x,g,hx⟩ := align q h.ep b
  rw [g.nat] at l le
  obtain ⟨K',r',b'⟩ := single_border vn p l le
  have := (b'.lock hn h.ep h.lock hx ((h.flip g).away hx)).2.1
  omega

end FixedCore.Third.Family
