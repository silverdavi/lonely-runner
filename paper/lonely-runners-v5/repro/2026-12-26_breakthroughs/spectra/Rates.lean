import Collision
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 1300000
variable {x p : Phase 4} {y g : ℝ} {i j : Fin 4}
  {a b u v : ℤ}

theorem Blocks.large_step (h : Blocks x p y) (hy : y < 1/8+1/1000000) (hp : 1/8 ≤ y)
    (ne : i ≠ j) {r : ℝ} {c k : ℤ} (ei : r*p i=c)
    (ej : 1/8 ≤ r*p j-k ∧ r*p j-k ≤ 1/4) : False := by
  let z : Fin 4 × Fin 9 → ℝ := fun t => (t.1.val:ℝ)/4/p i + (t.2.val:ℝ)*r
  apply h.forbidden hy z (by simp)
  intro t
  obtain ⟨l,hl⟩ := hit_grid 4 (by decide) (x i+t*p i)
  norm_num at hl
  let t' := t+(l.val:ℝ)/4/p i
  obtain ⟨m,hm⟩ := small_step (x j+t'*p j) _ ej.1 ej.2
  refine ⟨(l,m),Blocks.double ne ?_ ?_⟩
  · have ee : x i+(t+z (l,m))*p i=x i+t*p i+(l.val:ℝ)/4+((m.val*c:ℤ):ℝ) := by
      dsimp only [z]
      push_cast
      rw [add_mul,add_mul,div_mul_cancel₀ _ (h.regular i)]
      linarith only [congrArg (fun q : ℝ => (m.val:ℝ)*q) ei]
    rw [ee,d_shift]
    exact hl.trans hp
  · have ee : x j+(t+z (l,m))*p j=x j+t'*p j+m.val*(r*p j-k)+((m.val*k:ℤ):ℝ) := by
      dsimp only [z,t']
      push_cast;ring
    rw [ee,d_shift]
    exact hm.trans hp

theorem Blocks.bound (h : Blocks x p y) (hy : y < 1/8+1/1000000) (hp : 1/8 ≤ y)
    (ne : i ≠ j) (ei : p i=a*g) (ej : p j=b*g) (bez : u*a+v*b=1) :
    a ≤ 3 := by
  by_contra! hn
  let m := (a+7)/8
  have m1 : a ≤ 8*m := by unfold m;omega
  have m2 : 4*m ≤ a := by unfold m;omega
  have m1' : (a:ℝ) ≤ 8*m := by exact_mod_cast m1
  have m2' : 4*(m:ℝ) ≤ a := by exact_mod_cast m2
  have pa : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  let r := ((m*v:ℤ):ℝ)/p i
  have e : r*p i=((m*v:ℤ):ℝ) := div_mul_cancel₀ _ (h.regular i)
  apply h.large_step hy hp ne (k:= -m*u) e
  have f : (a:ℝ)*(r*p j-((-m*u:ℤ):ℝ))=m := by
    have b' : (u:ℝ)*a+v*b=1 := by exact_mod_cast bez
    rw [ei] at e
    rw [ej]
    push_cast at e ⊢
    linarith only [congrArg (fun z : ℝ => (b:ℝ)*z) e,
      congrArg (fun z : ℝ => (m:ℝ)*z) b']
  constructor
  · apply le_of_mul_le_mul_left _ pa;linarith only [f,m1']
  · apply le_of_mul_le_mul_left _ pa;linarith only [f,m2']

theorem close_row {z t q : ℝ} {k : ℤ} (eq : z=q+k)
    (small : |q| ≤ 1249/10000) (a : ℤ) (size : 0 < a ∧ a ≤ 3)
    (near : d t ≤ 1/32000) : d (z+a*t) ≤ 1/8 := by
  have pa : (0:ℝ) < a := by exact_mod_cast size.1
  have sa : (a:ℝ) ≤ 3 := by exact_mod_cast size.2
  rw [d_eq,abs_le] at near
  rw [abs_le] at small
  apply (d_lift_bound _ (k+a*round t)).trans
  push_cast
  rw [abs_le]
  constructor <;> linarith only [small,eq,sa,mul_le_mul_of_nonneg_left near.1 pa.le,
    mul_le_mul_of_nonneg_left near.2 pa.le]

theorem Blocks.near_both (h : Blocks x p y) (hy : y < 1/8+1/1000000) (hp : 1/8 ≤ y)
    (ne : i ≠ j) (ei : p i=a*g) (ej : p j=b*g) (size : 0 < a ∧ a ≤ 3)
    (size' : 0 < b ∧ b ≤ 3) {w q : ℝ} {c k : ℤ}
    (a0 : x i+a*w=q+c) (b0 : x j+b*w= -q+k) (small : |q| ≤ 1249/10000) :
    False := by
  have gp : g ≠ 0 := fun e => h.regular i (by rw [ei,e,mul_zero])
  let z (l : Fin 16000) := (l.val:ℝ)/16000/g
  apply h.forbidden hy z (by rw [Fintype.card_fin];decide)
  intro t
  obtain ⟨l,hl⟩ := hit_grid 16000 (by decide) (t*g-w)
  norm_num at hl
  have e : z l*g=(l.val:ℝ)/16000 := div_mul_cancel₀ _ gp
  refine ⟨l,Blocks.double ne ?_ ?_⟩
  · have f := close_row a0 small a size hl
    rw [show x i+a*w+a*(t*g-w+l.val/16000) = x i+(t+z l)*p i by rw [ei,← e];ring] at f
    exact f.trans hp
  · have f := close_row b0 (q:= -q) (by rwa [abs_neg]) b size' hl
    rw [show x j+b*w+b*(t*g-w+l.val/16000) = x j+(t+z l)*p j by rw [ej,← e];ring] at f
    exact f.trans hp

theorem Blocks.invariant (h : Blocks x p y) (hy : y < 1/8+1/1000000) (hp : 1/8 ≤ y)
    (ne : i ≠ j) (ei : p i=a*g) (ej : p j=b*g) (bez : u*a+v*b=1)
    (ap : 0 < a) (bp : 0 < b) :
    a+b ≤ 4 ∧ 1249/10000*((a:ℝ)+b) < d (b*x i-a*x j) := by
  have sa := h.bound hy hp ne ei ej bez
  have sb := h.bound hy hp ne.symm ej ei (show v*b+u*a=1 by linarith)
  let k := round (b*x i-a*x j)
  let q := (b*x i-a*x j-k)/((a:ℝ)+b)
  have pa : (0:ℝ) < a := by exact_mod_cast ap
  have pb : (0:ℝ) < b := by exact_mod_cast bp
  have p' : (0:ℝ) < a+b := by positivity
  have strict : 1249/10000*((a:ℝ)+b) < d (b*x i-a*x j) := by
    by_contra! hn
    have small : |q| ≤ 1249/10000 := by
      unfold q k
      rw [abs_div,abs_of_pos p',div_le_iff₀ p',← d_eq];exact hn
    let w := (q+v*k-x i)/(a:ℝ)
    have ex : x i+a*w=q+((v*k:ℤ):ℝ) := by
      push_cast
      unfold w
      rw [mul_div_cancel₀ _ pa.ne'];ring
    have ex' : x j+b*w= -q+((-u*k:ℤ):ℝ) := by
      have b' : (u:ℝ)*a+v*b=1 := by exact_mod_cast bez
      have eq : q*((a:ℝ)+b)=b*x i-a*x j-k := div_mul_cancel₀ _ p'.ne'
      apply mul_left_cancel₀ pa.ne'
      push_cast at ex ⊢
      linarith only [eq,congrArg (fun z : ℝ => z*k) b',congrArg (fun z : ℝ => z*b) ex]
    exact h.near_both hy hp ne ei ej ⟨ap,sa⟩ ⟨bp,sb⟩ ex ex' small
  refine ⟨?_,strict⟩
  have e : (a:ℝ)+b < 5 := by linarith [d_le (b*x i-a*x j)]
  have f : a+b < 5 := by exact_mod_cast e
  omega

#print axioms Blocks.invariant
end FixedCore.Third
