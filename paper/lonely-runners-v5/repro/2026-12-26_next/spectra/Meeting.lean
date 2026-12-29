import Alignment
open Filter Set Topology
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1000000

abbrev Rows := Fin 4 → ℤ
def cross (b p : Rows) (i j : Fin 4) : ℤ := p j*b i-p i*b j
def coeff (p : Rows) (i j : Fin 4) : ℤ := p i+p j
def Bi (p : Rows) := ∀ i, p i=1 ∨ p i=2
def InRange (N : ℕ) (b p : Rows) := ∀ i j, (cross b p i j).natAbs ≤ N

variable {n N a : ℕ} {t z : ℝ} {p b w : Rows} {hn : 100000 ≤ n}
    {V : Sub 4} {l i j : Fin 4}

theorem Bi.real (h : Bi p) : Two (ratesR p) := by
  intro i;rcases h i with e|e <;> simp [ratesR,e]
theorem Bi.coeff (h : Bi p) (i j : Fin 4) :
    0 < Family.coeff p i j ∧ Family.coeff p i j ≤ 4 := by
  unfold Family.coeff
  have := h i;have := h j
  omega

theorem y_bounds (hn : 100000 ≤ n) : 1/8 ≤ y n ∧ y n < 1/8+1/1000000 := by
  unfold y
  exact ⟨by linarith [(scales hn).1],by linarith [(scales hn).2.1]⟩

theorem line_blocks (line : Line (fixed hn) (y n) V l b p) (eq : ∀ i, (w i:ℝ)=b i+p i*z)
    (gt : y n < f (fixed hn) t) : Blocks (atPhase w t) (ratesR p) (y n) := by
  have h := line.cover t gt
  refine ⟨h.regular,fun u => ?_⟩
  obtain ⟨i,b⟩ := h.cover (u+z*t)
  refine ⟨i,?_⟩
  unfold atPhase ratesR at b ⊢
  rw [eq]
  ring_nf at b ⊢
  exact b

theorem contact_border (g : Live hn a N t)
    (hr : InRange N b p) (bi : Bi p)
    (eq : ∀ i, (w i:ℝ)=b i+p i*z)
    (x : Blocks (atPhase w t) (ratesR p) (y n))
    (weak : ∀ i, y n-eta n a ≤ d (atPhase w t i)) :
    ∃ i j r s, Contact (atPhase w t) (y n) (eta n a) i j r s ∧
      Border n N (eta n a) t (cross b p i j) (coeff p i j) (p j*r-p i*s) := by
  obtain ⟨lo,hi⟩ := y_bounds hn
  obtain ⟨i,j,r,s,c⟩ := contact x bi.real lo hi g.ep g.tiny weak
  have u := c.closed x bi.real lo hi g.ep g.tiny weak
  have h1 := mul_le_mul_of_nonneg_left c.low (show 0 ≤ ratesR p j by linarith [bi.real.bound j])
  have h2 := mul_le_mul_of_nonneg_left c.high' (show 0 ≤ ratesR p i by linarith [bi.real.bound i])
  have id : ratesR p j*(atPhase w t i-r)-ratesR p i*(atPhase w t j-s)=
      cross b p i j*t-((p j*r-p i*s:ℤ):ℝ) := by
    unfold ratesR atPhase cross
    push_cast;rw [eq,eq];ring
  have he : (coeff p i j:ℝ)=ratesR p i+ratesR p j := by simp [coeff,ratesR]
  have lower : -((coeff p i j:ℝ)*eta n a) ≤ cross b p i j*t-coeff p i j*y n-((p j*r-p i*s:ℤ):ℝ) := by
    rw [he];linarith only [h1,h2,id]
  have upper : cross b p i j*t-coeff p i j*y n-((p j*r-p i*s:ℤ):ℝ) ≤ 0 := by
    rw [he];linarith only [u,id]
  obtain ⟨pos,top⟩ := bi.coeff i j
  refine ⟨i,j,r,s,c,?_,hr i j,pos,top,lower,upper⟩
  intro f
  rw [f,Int.cast_zero,zero_mul] at lower upper
  have pos' : (0:ℝ) < coeff p i j := by exact_mod_cast pos
  have top' : (coeff p i j:ℝ) ≤ 4 := by exact_mod_cast top
  have a1 : (0:ℝ) < -((p j*r-p i*s:ℤ):ℝ) := by
    linarith only [lower,mul_pos pos' (show 0 < y n-eta n a by linarith [g.tiny])]
  have a2 : -((p j*r-p i*s:ℤ):ℝ) < 1 := by
    linarith only [upper,top',mul_lt_mul_of_pos_left hi pos']
  have b1 : 0 < -(p j*r-p i*s) := by exact_mod_cast a1
  have b2 : -(p j*r-p i*s) < 1 := by exact_mod_cast a2
  omega

structure Meet (n a : ℕ) (p w : Rows) (t : ℝ) (i j : Fin 4) (r s : ℤ) : Prop where
  ne : i ≠ j
  same : p i=p j
  slope : w i-w j= -2
  pos : (w i:ℝ)*t-r=y n-eta n a
  neg : (w j:ℝ)*t-s= -(y n-eta n a)

theorem meeting (live : Live hn a N t)
    (near : |t-time n| ≤ 100*eta n a) (hr : InRange N b p) (bi : Bi p)
    (eq : ∀ i, (w i:ℝ)=b i+p i*z)
    (x : Blocks (atPhase w t) (ratesR p) (y n))
    (weak : ∀ i, y n-eta n a ≤ d (atPhase w t i)) :
    t=time n+eta n a ∧ ∃ i j r s, Meet n a p w t i j r s := by
  obtain ⟨i,j,r,s,c,bd⟩ := contact_border live hr bi eq x weak
  obtain ⟨k,h,e⟩ := bd.lock hn live.ep live.lock near (live.away near)
  have same : p i=p j := by
    unfold coeff at h
    have := bi i;have := bi j;omega
  have slope : w i-w j= -2 := by
    have kb : b i-b j= -2 := by
      unfold cross coeff at k
      rw [same] at k
      rcases bi j with p|p <;> rw [p] at k <;> omega
    have kb' : (b i:ℝ)-b j= -2 := by exact_mod_cast kb
    have e' : (w i:ℝ)-w j= -2 := by rw [eq,eq,same];linarith
    exact_mod_cast e'
  suffices res : (w i:ℝ)*t-r=y n-eta n a ∧ (w j:ℝ)*t-s= -(y n-eta n a) from
    ⟨by linarith,i,j,r,s,c.ne,same,slope,res.1,res.2⟩
  have d : (w i:ℝ)*t-w j*t= -2*t := by rw [← sub_mul];congr 1;exact_mod_cast slope
  have y' : y n-eta n a=1/2-t := by unfold y delta;linarith only [e]
  obtain ⟨_,u1,u2,u3,u4⟩ := c
  unfold atPhase at u1 u2 u3 u4
  have rs : r-s= -1 := by
    have a1 : (r:ℝ)-s < 0 := by linarith only [d,y',u1,u4]
    have a2 : -2 < (r:ℝ)-s := by linarith only [d,y',u2,u3,live.tiny]
    have h1 : r-s < 0 := by exact_mod_cast a1
    have h2 : -2 < r-s := by exact_mod_cast a2
    omega
  have u : (r:ℝ)-s= -1 := by exact_mod_cast rs
  constructor <;> linarith only [u,d,y',u1,u4]

end FixedCore.Third.Family
