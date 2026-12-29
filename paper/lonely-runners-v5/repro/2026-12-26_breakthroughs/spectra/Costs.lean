import Budget
open Filter Set Topology
noncomputable section
namespace FixedCore.Third
set_option maxHeartbeats 1500000

def chip (y x : ℝ) : ℝ := if d x ≤ y then 1 else 0
theorem chip_nonneg (y x : ℝ) : 0 ≤ chip y x := by unfold chip;split <;> norm_num
theorem chip_one {y x : ℝ} (h : d x ≤ y) : chip y x = 1 := by simp [chip,h]
theorem chip_sq (y x : ℝ) : chip y x * chip y x = chip y x := by unfold chip;split <;> norm_num

variable {r : ℕ} {W : Directions r} {i j : Fin r} {y : ℝ}

def FreeRow (W : Directions r) (i : Fin r) := ∀ a : ℝ, ∃ v ∈ W, v i = a
def Pair (W : Directions r) (i j : Fin r) := ∀ a b : ℝ, ∃ v ∈ W, v i=a ∧ v j=b

theorem single_lower (f : FreeRow W i) (n : ℕ) (hn : 0 < n) (z : ℝ) :
    Budget W (fun x => -chip (1/(2*n)) (x i-z)) (-(1/n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  choose v hv e using f
  refine ⟨Fin n,inferInstance,inferInstance,fun a => v (a.val/n),fun _ => hv _,fun x => ?_⟩
  obtain ⟨a,ha⟩ := hit_grid n hn (x i-z)
  simp only [Pi.add_apply,e,Finset.sum_neg_distrib,Fintype.card_fin]
  have h : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_neg,mul_one_div,div_self h.ne',neg_le_neg_iff]
  have e' : chip (1/(2*n)) (x i + a.val/(n:ℝ)-z) = 1 :=
    chip_one (by rw [show x i + a.val/(n:ℝ)-z=x i-z+a.val/n by ring];exact ha)
  exact e'.symm.le.trans (Finset.single_le_sum
    (f:=fun b : Fin n => chip (1/(2*n)) (x i+b.val/(n:ℝ)-z))
    (fun _ _ => chip_nonneg _ _) (Finset.mem_univ a))

theorem pair_lower (f : Pair W i j) (n : ℕ) (hn : 0 < n) (z u : ℝ) :
    Budget W (fun x => -(chip (1/(2*n)) (x i-z)*chip (1/(2*n)) (x j-u))) (-(1/(n*n))) := by
  have : NeZero n := ⟨hn.ne'⟩
  choose v hv e using f
  refine ⟨Fin n × Fin n,inferInstance,inferInstance,
    fun a => v (a.1.val/n) (a.2.val/n),fun _ => hv _ _,fun x => ?_⟩
  obtain ⟨a,ha⟩ := hit_grid n hn (x i-z)
  obtain ⟨b,hb⟩ := hit_grid n hn (x j-u)
  simp only [Pi.add_apply,(e _ _).1,(e _ _).2,Finset.sum_neg_distrib,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul]
  have h : (0:ℝ) < n := by exact_mod_cast hn
  rw [mul_neg,mul_one_div,div_self (by positivity),neg_le_neg_iff]
  let g (p : Fin n × Fin n) := chip (1/(2*n)) (x i+p.1.val/(n:ℝ)-z) *
      chip (1/(2*n)) (x j+p.2.val/(n:ℝ)-u)
  have g' : g (a,b) = 1 := by
    simp only [g,add_sub_right_comm (x i) _ z,add_sub_right_comm (x j) _ u,chip_one ha,chip_one hb,
      one_mul]
  exact g'.symm.le.trans (Finset.single_le_sum (f:=g)
    (fun _ _ => mul_nonneg (chip_nonneg _ _) (chip_nonneg _ _)) (Finset.mem_univ (a,b)))

theorem interval_hit {a h x : ℝ} (ha : 0 < a-h) (hh : a+h < 1)
    (g : d (x-a) ≤ h) : a-h ≤ Int.fract x ∧ Int.fract x ≤ a+h := by
  rw [d_eq,abs_le] at g
  have eq : ⌊x⌋ = round (x-a) := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  rw [Int.fract,eq]
  constructor <;> linarith

theorem four_intervals (x : ℝ) (hy : y < 1/8+1/1000000) :
    chip y x ≤ 1 + -chip (1/(2*2)) (x-(125001/1000000+1/(2*2))) +
      -chip (1/(2*5)) (x-(625002/1000000+1/(2*5))) +
      -chip (1/(2*21)) (x-(825003/1000000+1/(2*21))) +
      -chip (1/(2*421)) (x-(825004/1000000+1/21+1/(2*421))) := by
  have help (a h : ℝ) (lo : 1/8+1/1000000 ≤ a-h) (up : a+h ≤ 1-(1/8+1/1000000))
      (q : d (x-a) ≤ h) : ¬ d x ≤ y ∧ a-h ≤ Int.fract x ∧ Int.fract x ≤ a+h := by
    obtain ⟨l,r⟩ := interval_hit (by linarith : 0 < a-h) (by linarith : a+h < 1) q
    rw [d_fract,not_le,lt_min_iff];exact ⟨⟨by linarith,by linarith⟩,l,r⟩
  have a := help (125001/1000000+1/(2*2)) (1/(2*2)) (by norm_num) (by norm_num)
  have b := help (625002/1000000+1/(2*5)) (1/(2*5)) (by norm_num) (by norm_num)
  have c := help (825003/1000000+1/(2*21)) (1/(2*21)) (by norm_num) (by norm_num)
  have e := help (825004/1000000+1/21+1/(2*421)) (1/(2*421)) (by norm_num) (by norm_num)
  let a0 := 125001/1000000+(1:ℝ)/(2*2)
  let b0 := 625002/1000000+(1:ℝ)/(2*5)
  let c0 := 825003/1000000+(1:ℝ)/(2*21)
  let e0 := 825004/1000000+1/21+(1:ℝ)/(2*421)
  unfold chip
  by_cases ha : d (x-a0) ≤ 1/(2*2)
  · obtain ⟨hy',hl,hu⟩ := a ha
    have hb : ¬d (x-b0) ≤ 1/(2*5) := by
      intro w;obtain ⟨_,l,u⟩ := b w;linarith only [hl,hu,l,u]
    have hc : ¬d (x-c0) ≤ 1/(2*21) := by
      intro w;obtain ⟨_,l,u⟩ := c w;linarith only [hl,hu,l,u]
    have he : ¬d (x-e0) ≤ 1/(2*421) := by
      intro w;obtain ⟨_,l,u⟩ := e w;linarith only [hl,hu,l,u]
    unfold a0 at ha;unfold b0 at hb;unfold c0 at hc;unfold e0 at he
    simp only [hy',ha,hb,hc,he,↓reduceIte];norm_num
  by_cases hb : d (x-b0) ≤ 1/(2*5)
  · obtain ⟨hy',hl,hu⟩ := b hb
    have hc : ¬d (x-c0) ≤ 1/(2*21) := by
      intro w;obtain ⟨_,l,u⟩ := c w;linarith only [hl,hu,l,u]
    have he : ¬d (x-e0) ≤ 1/(2*421) := by
      intro w;obtain ⟨_,l,u⟩ := e w;linarith only [hl,hu,l,u]
    unfold a0 at ha;unfold b0 at hb;unfold c0 at hc;unfold e0 at he
    simp only [hy',ha,hb,hc,he,↓reduceIte];norm_num
  by_cases hc : d (x-c0) ≤ 1/(2*21)
  · obtain ⟨hy',hl,hu⟩ := c hc
    have he : ¬d (x-e0) ≤ 1/(2*421) := by
      intro w;obtain ⟨_,l,u⟩ := e w;linarith only [hl,hu,l,u]
    unfold a0 at ha;unfold b0 at hb;unfold c0 at hc;unfold e0 at he
    simp only [hy',ha,hb,hc,he,↓reduceIte];norm_num
  by_cases he : d (x-e0) ≤ 1/(2*421)
  · obtain ⟨hy',hl,hu⟩ := e he
    unfold a0 at ha;unfold b0 at hb;unfold c0 at hc;unfold e0 at he
    simp only [hy',ha,hb,hc,he,↓reduceIte];norm_num
  unfold a0 at ha;unfold b0 at hb;unfold c0 at hc;unfold e0 at he
  simp only [ha,hb,hc,he,↓reduceIte]
  split <;> norm_num

theorem single_upper (f : FreeRow W i) (hy : y < 1/8+1/1000000) :
    Budget W (fun x => chip y (x i)) (25001/100000) := by
  have a : Budget W (fun _ => 1) 1 := Budget.point W (fun _ => le_rfl)
  have b := a.add (single_lower f 2 (by decide) (125001/1000000+1/(2*2)))
  have c := b.add (single_lower f 5 (by decide) (625002/1000000+1/(2*5)))
  have e := c.add (single_lower f 21 (by decide) (825003/1000000+1/(2*21)))
  have g := e.add (single_lower f 421 (by decide) (825004/1000000+1/21+1/(2*421)))
  refine (g.upper (b':=25001/100000) (by norm_num)).mono ?_
  intro x
  simpa only [Nat.cast_ofNat] using four_intervals (x i) hy

end FixedCore.Third
