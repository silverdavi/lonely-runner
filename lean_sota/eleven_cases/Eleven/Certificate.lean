import Eleven.Contact

/-! Finite certificates are only suggestions. All inequalities, endpoints
and coverage of the triangle are checked below, by kernel computation. -/
namespace Eleven

structure Witness where
  b : ℕ
  l : ℕ
  m : ℕ
  d : ℕ
  p : ℕ
  f : ℕ

/-- Witness supplies one segment [l/d,(l+m)/d] and a proposed endpoint p/f.
We never need to assume the supplied segment is longest. -/
def test (a : ℕ) (c : Witness) : Bool :=
  let H := 4*a+2*c.b
  decide (0 < c.d ∧ 0 < c.m ∧ 0 < c.f) &&
  allStrips a c.b c.l c.m c.d &&
  edgeTest a c.b c.p c.f &&
  (List.range (2*c.d/c.m-H)).all fun i =>
    let w := H+1+i
    decide (2*c.d ≤ w*c.m) || strip w c.p 0 c.f ||
      inspectContacts a c.b w c.m c.d

theorem test_sound {a : ℕ} {c : Witness} (ha : 0 < a) (hb : 0 < c.b)
    (check : test a c = true) : Settled a c.b := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨⟨⟨⟨hd,hm,hf⟩,safe⟩,edge⟩,inspect⟩ := check
  let x := (c.l:ℝ)/c.d
  let y := x+(c.m:ℝ)/c.d
  have dp : 0 < (c.d:ℝ) := by exact_mod_cast hd
  have fp : 0 < (c.f:ℝ) := by exact_mod_cast hf
  have sx : (c.d:ℝ)*x=c.l+8*((0:ℤ):ℝ)*c.d := by
    unfold x; rw [mul_div_cancel₀ _ dp.ne']; simp
  have sy : (c.d:ℝ)*(y-x)=c.m := by
    unfold y; rw [add_sub_cancel_left,mul_div_cancel₀ _ dp.ne']
  have seg := (allStrips_iff hd sx sy a c.b).mp safe
  refine ⟨⟨x,y,seg⟩,?_⟩
  intro s t long
  refine ⟨(c.p:ℝ)/c.f,edgeTest_sound hf edge,?_⟩
  intro w hw block
  have h : 4*a+2*c.b < w := by exact_mod_cast hw
  have low : (c.m:ℝ) ≤ c.d*(t-s) := sy ▸
    (mul_le_mul_of_nonneg_left (long.2 x y seg) dp.le)
  have lim : w*c.m < 2*c.d := by
    have lim' : (w:ℝ)*c.m < 2*c.d := by
      linarith only [mul_le_mul_of_nonneg_left low (Nat.cast_nonneg w),
        mul_lt_mul_of_pos_left (block_length block) dp]
    exact_mod_cast lim'
  have cap : w ≤ 2*c.d/c.m := (Nat.le_div_iff_mul_le hm).mpr lim.le
  let H := 4*a+2*c.b
  let i := w-(H+1)
  have hi : i < 2*c.d/c.m-H := by unfold i H; omega
  have item := List.all_eq_true.mp inspect i (List.mem_range.mpr hi)
  rw [show 4*a+2*c.b+1+i = w by unfold i H; omega] at item
  simp only [Bool.or_eq_true,decide_eq_true_eq] at item
  rcases item with (bad|ok)|pass
  · exact (bad.not_gt lim).elim
  · have sz : (c.f:ℝ)*((c.p:ℝ)/c.f)=c.p+8*((0:ℤ):ℝ)*c.f := by
      rw [mul_div_cancel₀ _ fp.ne']; simp
    exact strip_point hf sz ok
  · exact (inspectContacts_sound ha hb (by omega) hd long low pass block).elim

def cover (a : ℕ) (row : List Witness) : Bool :=
  (List.range (2*a+31)).all fun b =>
    decide (b=0) || !(decide (a.gcd b = 1)) || decide (Easy a b) ||
    row.any fun c => decide (c.b=b) && test a c

theorem cover_sound {a b : ℕ} {row : List Witness} (ha : 0 < a) (hb : 0 < b)
    (g : a.Coprime b) (h : b < 2*a+31) (cov : cover a row = true) :
    Settled a b := by
  have valid := List.all_eq_true.mp cov b (List.mem_range.mpr h)
  simp only [Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,
    List.any_eq_true,Bool.and_eq_true] at valid
  rcases valid with ((zero|ng)|easy)|⟨c,_,eq,ok⟩
  · omega
  · exact (ng g.gcd_eq_one).elim
  · exact easy_settled ha hb g easy
  · subst b; exact test_sound ha hb ok

end Eleven
