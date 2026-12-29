import Odd
import Sharp
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000


theorem quarter_iff (D : Core) {r : ℕ} (hr : 2 ≤ r) {y : ℝ} (hy : y ≤ 1/4) :
    y ∈ deriv (spectrum D r) (r-2) ↔ y ∈ spectrum D 2 := by
  constructor
  · intro h
    rcases hy.eq_or_lt with rfl|hi
    · exact endpoint D h
    rcases le_or_gt y (1/6) with lo|lo
    · have eq : r-(r-2) = 2 := by omega
      have h' := Window.low_iff D (j:=r-2) (r:=r) (by omega) (y:=y)
        (by rw [eq];norm_num;exact lo)
      rw [eq] at h'
      exact h'.mp h
    by_contra miss
    obtain ⟨a,b,m,g⟩ := three_rows (by omega) hi h miss
    obtain ⟨_,g'⟩ := make_failure g lo hi miss
    exact g'.false
  · intro h
    simpa only [Nat.add_sub_of_le hr] using lower_all D (r-2) 2 h

/-- Every core and every second layer, including the endpoint. -/
theorem quarter (D : Core) (r : ℕ) (hr : 2 ≤ r) :
    deriv (spectrum D r) (r-2) ∩ Iic (1/4) = spectrum D 2 ∩ Iic (1/4) := by
  ext y
  exact ⟨fun h => ⟨(quarter_iff D hr h.2).mp h.1,h.2⟩,
    fun h => ⟨(quarter_iff D hr h.2).mpr h.1,h.2⟩⟩

/-- For every fixed r ≥ 3, a bound is uniform over all cores exactly up to one quarter. -/
theorem cutoff (r : ℕ) (hr : 3 ≤ r) (z : ℝ) :
    (∀ D : Core, deriv (spectrum D r) (r-2) ∩ Iic z = spectrum D 2 ∩ Iic z) ↔
      z ≤ 1/4 := by
  constructor
  · intro uniform
    by_contra! h
    obtain ⟨D,y,_,lt,mem,miss⟩ := optimal r hr h
    have he : y ∈ deriv (spectrum D r) (r-2) ∩ Iic z := ⟨mem,lt.le⟩
    rw [uniform] at he
    exact miss he.1
  · intro h D
    ext y
    have eq (hy : y ≤ z) := quarter_iff D (show 2 ≤ r by omega) (hy.trans h)
    exact ⟨fun h => ⟨(eq h.2).mp h.1,h.2⟩,fun h => ⟨(eq h.2).mpr h.1,h.2⟩⟩

#print axioms quarter_iff
#print axioms quarter
#print axioms sharp
#print axioms optimal
#print axioms cutoff
end FixedCore.Quarter
