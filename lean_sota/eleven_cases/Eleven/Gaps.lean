import Eleven.Intervals

/-! Maximal closed intervals, endpoints and the return to ordinary laps. -/
namespace Eleven

/-- A maximal scaled safe interval. Singleton intervals are allowed. -/
def MaximalSegment (a b s t : ℝ) : Prop :=
  Segment a b s t ∧ ∀ x y, Segment a b x y → x ≤ s → t ≤ y → x=s ∧ y=t

theorem lower_start {a b x y s : ℝ} (ha : 0 < a) (hb : 0 < b) (l : Lower a b s)
    (h : Segment a b x y) (xs : x ≤ s) (sy : s ≤ y) : x=s := by
  obtain ⟨v,r,k,eq⟩ := l
  obtain ⟨i,low,hi⟩ := Six.iff_forall.mp h.2 v r
  have vp := r.pos ha hb
  have vx := mul_le_mul_of_nonneg_left xs vp.le
  have vy := mul_le_mul_of_nonneg_left sy vp.le
  have ki : k ≤ i := by
    by_contra! lt
    have : (i:ℝ)+1 ≤ k := by exact_mod_cast (show i+1 ≤ k by omega)
    linarith
  have ki' : (k:ℝ) ≤ i := by exact_mod_cast ki
  apply mul_left_cancel₀ vp.ne'
  linarith

theorem upper_end {a b x y t : ℝ} (ha : 0 < a) (hb : 0 < b) (l : Lower a b (-t))
    (h : Segment a b x y) (xt : x ≤ t) (ty : t ≤ y) : y=t := by
  exact neg_injective (lower_start ha hb l (segment_neg h) (neg_le_neg ty) (neg_le_neg xt))

theorem enclose {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (seg : Segment a b s t) :
    ∃ x y, MaximalSegment a b x y ∧ x ≤ s ∧ t ≤ y := by
  obtain ⟨x,xs,l,g⟩ := extend_left ha hb seg
  obtain ⟨q,qt,r,g'⟩ := extend_left ha hb (segment_neg g)
  have h := segment_neg g'
  rw [neg_neg] at h
  refine ⟨x,-q,⟨h,?_⟩,xs,by linarith⟩
  intro u v seg' ux yv
  exact ⟨lower_start ha hb l seg' ux (h.1.trans yv),
    upper_end ha hb (by simpa using r : Lower a b (- -q)) seg' (ux.trans h.1) yv⟩

theorem at_edge {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (e : Edge a b z) :
    ∃ x y, MaximalSegment a b x y ∧ (z=x ∨ z=y) := by
  obtain ⟨h,v,r,i,eq⟩ := e
  have sg : Segment a b z z := ⟨le_rfl,h⟩
  obtain ⟨x,y,g,xz,zy⟩ := enclose ha hb sg
  refine ⟨x,y,g,?_⟩
  rcases eq with l|u
  · exact .inl (lower_start ha hb ⟨v,r,i,l⟩ g.1 xz zy).symm
  · right
    have neg : Lower a b (-z) := by
      refine ⟨v,r,-i-1,?_⟩
      push_cast; linarith
    exact (upper_end ha hb neg g.1 xz zy).symm

theorem longest_maximal {a b s t : ℝ} (l : Longest a b s t) :
    MaximalSegment a b s t := by
  refine ⟨l.1,?_⟩
  intro x y h xs ty
  constructor <;> linarith [l.2 x y h]

/-- Ordinary distance from all integers is at least 1/8 of a lap. -/
def Away (v z : ℝ) : Prop := ∀ i : ℤ, (1:ℝ)/8 ≤ |v*z-i|

def Safe (a b : ℕ) (z : ℝ) : Prop := ∀ v ∈ speeds a b, Away v z

def Window (a b : ℕ) (s t : ℝ) : Prop :=
  s ≤ t ∧ ∀ z, s ≤ z → z ≤ t → Safe a b z

/-- A gap of the original problem, lifted to the real line. -/
def Gap (a b : ℕ) (s t : ℝ) : Prop :=
  Window a b s t ∧ ∀ x y, Window a b x y → x ≤ s → t ≤ y → x=s ∧ y=t

def LongestGap (a b : ℕ) (s t : ℝ) : Prop :=
  Gap a b s t ∧ ∀ x y, Gap a b x y → y-x ≤ t-s

theorem away_iff (v z : ℝ) : Away v z ↔ Good v (8*z) := by
  constructor
  · intro h
    rcases phase_cases v (8*z) with g|⟨i,l,r⟩
    · exact g
    · have lt : |v*z-i| < (1:ℝ)/8 := abs_lt.mpr ⟨by linarith,by linarith⟩
      exact ((h i).not_gt lt).elim
  · intro g i
    by_contra! lt
    have bad := abs_lt.mp lt
    exact bad_between (k:=i) (by linarith) (by linarith) g

theorem safe_iff (a b : ℕ) (z : ℝ) : Safe a b z ↔ Clear a b (8*z) := by
  simp only [Safe,away_iff,Clear,Six.iff_forall,row_nat]
  constructor
  · rintro h v ⟨n,hn,rfl⟩
    exact h n hn
  · exact fun h v hv => h v ⟨v,hv,rfl⟩

theorem window_iff {a b : ℕ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ)) (s t : ℝ) :
    Window a b s t ↔ Segment a b (8*s) (8*t) := by
  rw [segment_iff ha hb]
  constructor
  · rintro ⟨st,h⟩
    refine ⟨by linarith,?_⟩
    intro z sz zt
    have good := (safe_iff a b (z/8)).mp (h _ (by linarith) (by linarith))
    rwa [show 8*(z/8)=z by ring] at good
  · rintro ⟨st,h⟩
    exact ⟨by linarith,fun z sz zt => (safe_iff a b z).mpr (h _ (by linarith) (by linarith))⟩

theorem gap_iff {a b : ℕ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ)) (s t : ℝ) :
    Gap a b s t ↔ MaximalSegment a b (8*s) (8*t) := by
  constructor
  · rintro ⟨sg,h⟩
    refine ⟨(window_iff ha hb _ _).mp sg,?_⟩
    intro x y g xs ty
    have g' : Window a b (x/8) (y/8) := by
      apply (window_iff ha hb _ _).mpr
      rwa [show 8*(x/8)=x by ring, show 8*(y/8)=y by ring]
    have out := h _ _ g' (by linarith) (by linarith)
    constructor <;> linarith
  · rintro ⟨sg,h⟩
    refine ⟨(window_iff ha hb _ _).mpr sg,?_⟩
    intro x y g xs ty
    have out := h _ _ ((window_iff ha hb x y).mp g) (by linarith) (by linarith)
    constructor <;> linarith

theorem longest_iff {a b : ℕ} (ha : 0 < (a:ℝ)) (hb : 0 < (b:ℝ)) (s t : ℝ) :
    LongestGap a b s t ↔ Longest a b (8*s) (8*t) := by
  constructor
  · rintro ⟨g,h⟩
    refine ⟨((gap_iff ha hb _ _).mp g).1,?_⟩
    intro x y sg
    obtain ⟨u,v,g',ux,yv⟩ := enclose ha hb sg
    have guv : Gap a b (u/8) (v/8) := by
      apply (gap_iff ha hb _ _).mpr
      rwa [show 8*(u/8)=u by ring, show 8*(v/8)=v by ring]
    linarith [h _ _ guv]
  · intro l
    refine ⟨(gap_iff ha hb _ _).mpr (longest_maximal l),?_⟩
    intro x y g
    linarith [l.2 _ _ ((gap_iff ha hb x y).mp g).1]

end Eleven
