import Mixed
noncomputable section
namespace FixedCore.Third.Family
set_option maxHeartbeats 1300000
variable {n : ℕ} {p w : Rows} {hn : 100000 ≤ n}
    {i j k l : Fin 4} {a b c e : ℝ}

def Conn (n : ℕ) (w : Rows) (i j : Fin 4) (a : ℝ) :=
  ∃ z : ℤ, ((w i:ℝ)-w j)*seedTime n = 1/4+a+z

def Integral (n : ℕ) (a : ℝ) := ∃ z : ℤ, 4*period n*a = (z:ℝ)

structure Circ (n : ℕ) (w : Rows) (i j k l : Fin 4) (a b c e : ℝ) : Prop where
  full : ∀ m : Fin 4, m=i ∨ m=j ∨ m=k ∨ m=l
  x : Conn n w i j a
  z : Conn n w j k b
  r : Conn n w k l c
  s : Conn n w l i e
  sum : a+b+c+e=0
  bound : -(1/1000) ≤ a ∧ -(1/1000) ≤ b ∧ -(1/1000) ≤ c ∧ -(1/1000) ≤ e
  integral : Integral n a ∧ Integral n b ∧ Integral n c ∧ Integral n e

theorem Circ.roll (h : Circ n w i j k l a b c e) : Circ n w j k l i b c e a :=
  ⟨fun m => by have := h.full m;tauto,h.z,h.r,h.s,h.x,by linarith only [h.sum],
    by have := h.bound;tauto,by have := h.integral;tauto⟩

theorem Circ.covers (h : Circ n w i j k l a b c e)
    (one : ∀ q, p q=1) (allB : AllBlocks hn w p) {v : ℕ} (hv : allowance n v) :
    Blocks (unitGrid a b c v) (fun _ => 1) (y n) := by
  refine ⟨by simp,fun u => ?_⟩
  let L := 8*(v:ℝ)+1
  obtain ⟨m,hm⟩ := (allB _ (strict_grid hn hv)).cover (u-(w i:ℝ)*(L*seedTime n))
  unfold ratesR atPhase at hm
  rw [one,Int.cast_one,mul_one] at hm
  obtain ⟨X,hx⟩ := h.x
  obtain ⟨Z,hz⟩ := h.z
  obtain ⟨R,hr⟩ := h.r
  unfold L at hm
  rcases h.full m with rfl|rfl|rfl|rfl
  · exact ⟨0,by simpa [unitGrid] using hm⟩
  · refine ⟨1,?_⟩
    change d (-(1/4+(8*(v:ℝ)+1)*a)+u*1) ≤ _
    rw [← d_lift (x:=w m*((8*(v:ℝ)+1)*seedTime n)+(u-w i*((8*(v:ℝ)+1)*seedTime n)))
      (j:= -(8*(v:ℤ)+1)*X-2*v) (by push_cast;linarith only [congrArg (fun q : ℝ => (8*(v:ℝ)+1)*q) hx])]
    exact hm
  · refine ⟨2,?_⟩
    change d (-(1/2+(8*(v:ℝ)+1)*(a+b))+u*1) ≤ _
    rw [← d_lift (x:=w m*((8*(v:ℝ)+1)*seedTime n)+(u-w i*((8*(v:ℝ)+1)*seedTime n)))
      (j:= -(8*(v:ℤ)+1)*(X+Z)-4*v) (by push_cast;linarith only [congrArg (fun q : ℝ => (8*(v:ℝ)+1)*q) hx,congrArg (fun q : ℝ => (8*(v:ℝ)+1)*q) hz])]
    exact hm
  · refine ⟨3,?_⟩
    change d (-(3/4+(8*(v:ℝ)+1)*(a+b+c))+u*1) ≤ _
    rw [← d_lift (x:=w m*((8*(v:ℝ)+1)*seedTime n)+(u-w i*((8*(v:ℝ)+1)*seedTime n)))
      (j:= -(8*(v:ℤ)+1)*(X+Z+R)-6*v) (by push_cast;linarith only [congrArg (fun q : ℝ => (8*(v:ℝ)+1)*q) hx,congrArg (fun q : ℝ => (8*(v:ℝ)+1)*q) hz,congrArg (fun q : ℝ => (8*(v:ℝ)+1)*q) hr])]
    exact hm

theorem Circ.upper (h : Circ n w i j k l a b c e)
    (one : ∀ q, p q=1) (allB : AllBlocks hn w p) : a ≤ 2*delta n := by
  let v := 1/8+a/2
  obtain ⟨m,hm⟩ := (h.covers one allB (can hn (j:=0) (by decide))).cover v
  have s := h.sum
  obtain ⟨l1,l2,l3,l4⟩ := h.bound
  have add (z : ℝ) : d z=d (z+1) := by simpa using (d_shift z 1).symm
  have g : v ≤ d (unitGrid a b c 0 m + v*1) := by
    rw [mul_one]
    fin_cases m
    · change v ≤ d (0+v)
      apply d_lower <;> unfold v <;> linarith
    · change v ≤ d (-(1/4+(8*((0:ℕ):ℝ)+1)*a)+v)
      rw [add];apply d_lower <;> unfold v <;> push_cast <;> linarith
    · change v ≤ d (-(1/2+(8*((0:ℕ):ℝ)+1)*(a+b))+v)
      rw [add];apply d_lower <;> unfold v <;> push_cast <;> linarith
    · change v ≤ d (-(3/4+(8*((0:ℕ):ℝ)+1)*(a+b+c))+v)
      rw [add];apply d_lower <;> unfold v <;> push_cast <;> linarith
  have m := g.trans hm
  unfold v y at m
  linarith only [m]

theorem Circ.burst (h : Circ n w i j k l a b c e)
    (one : ∀ q, p q=1) (allB : AllBlocks hn w p) (ap : 0 < a)
    (hb : b ≤ a) (hc : c ≤ a) (he : e ≤ a) : False := by
  obtain ⟨dp,du,_,big,mp,_⟩ := scales hn
  obtain ⟨z,hz⟩ := h.integral.1
  have zp : 0 < z := by exact_mod_cast (show (0:ℝ) < z by rw [← hz];positivity)
  have lower : 1 ≤ 4*period n*a := by rw [hz];exact_mod_cast (show 1 ≤ z by omega)
  exact no_unit_grid dp du mp big lower (h.upper one allB) h.sum hb hc he
    (fun _ hv => h.covers one allB hv)

theorem Circ.bust (h : Circ n w i j k l a b c e)
    (one : ∀ q, p q=1) (allB : AllBlocks hn w p) (an : a < 0) : False := by
  have s := h.sum
  rcases le_total b c with q|q
  · rcases le_total c e with r|r
    · exact h.roll.roll.roll.burst one allB (by linarith) (by linarith) (by linarith) r
    · exact h.roll.roll.burst one allB (by linarith) r (by linarith) q
  · rcases le_total b e with r|r
    · exact h.roll.roll.roll.burst one allB (by linarith) (by linarith) r (by linarith)
    · exact h.roll.burst one allB (by linarith) q r (by linarith)
end FixedCore.Third.Family
