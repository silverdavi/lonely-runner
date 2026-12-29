import Shift
open Set Filter Topology
noncomputable section
namespace FixedCore.Quarter
set_option maxHeartbeats 800000
open Window Module
variable {r j : ℕ} {D : Core} {V : Sub r} {S' : Finset (Fin r)} {y : ℝ}


def Integral (x : Space r) := ∀ i, ∃ z : ℤ, x i = z
def Generated (V : Sub r) :=
  ∀ F : Space r →ₗ[ℝ] ℝ, (∀ x ∈ V, Integral x → F x = 0) → ∀ x ∈ V, F x = 0

theorem refine_slice (hy : y ∈ deriv (spectrum D r) j) :
    ∃ V : Sub r, Generated V ∧ y ∈ deriv (S D V) j ∧
      ∀ x ∈ V, ∀ z : ℝ, Good D x z → z ≤ y := by
  obtain ⟨U,hu,hmax⟩ := minimal_slice D r j hy
  let V := Submodule.span ℝ {x : Space r | x ∈ U ∧ Integral x}
  have vu : V ≤ U := Submodule.span_le.mpr fun _ h => h.1
  have vv (v : Fin r → ℕ) (h : vec v ∈ U) : vec v ∈ V := by
    apply Submodule.subset_span
    refine ⟨h,fun i => ?_⟩
    cases i with
    | none => exact ⟨1,by simp [vec]⟩
    | some i => exact ⟨v i,by simp [vec]⟩
  have eq : S D V = S D U := by
    ext z
    constructor
    · rintro ⟨v,hv,hv',hz⟩;exact ⟨v,hv,vu hv',hz⟩
    · rintro ⟨v,hv,hv',hz⟩;exact ⟨v,hv,vv v hv',hz⟩
  refine ⟨V,?_,by rwa [eq],fun x hx => hmax x (vu hx)⟩
  intro F h x hx
  have hle : V ≤ LinearMap.ker F := Submodule.span_le.mpr fun x h' => h x (Submodule.subset_span h') h'.2
  exact hle hx

theorem generated_cut (h : Generated V) (K : Finset (Option (Fin r))) (F : Space r →ₗ[ℝ] ℝ)
    (hi : ∀ x ∈ V, Integral x → (∀ i ∈ K, x i = 0) → F x = 0) :
    ∀ x ∈ V, (∀ i ∈ K, x i = 0) → F x = 0 := by
  induction K using Finset.induction_on generalizing F with
  | empty => exact fun x hx _ => h F (fun y hy iy => hi y hy iy (by simp)) x hx
  | @insert i K _ ih =>
    intro x hx hx'
    have xx : x i = 0 ∧ ∀ j ∈ K, x j = 0 := by simpa using hx'
    by_cases he : ∃ u ∈ V, Integral u ∧ (∀ j ∈ K, u j = 0) ∧ u i ≠ 0
    · obtain ⟨u,hu,ui,uz,un⟩ := he
      let G := u i • F - F u • (LinearMap.proj i : Space r →ₗ[ℝ] ℝ)
      have gi (p : Space r) (hp : p ∈ V) (pi : Integral p) (pz : ∀ j ∈ K, p j = 0) : G p = 0 := by
        let z := u i • p - p i • u
        have zi : Integral z := by
          intro j
          obtain ⟨a,ha⟩ := ui i;obtain ⟨b,hb⟩ := pi j
          obtain ⟨c,hc⟩ := pi i;obtain ⟨d,hd⟩ := ui j
          exact ⟨a*b-c*d,by simp [z,ha,hb,hc,hd]⟩
        have zz : ∀ j ∈ insert i K, z j = 0 := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl|hj
          · simp [z,mul_comm]
          · simp [z,uz _ hj,pz _ hj]
        have h' := hi z (V.sub_mem (V.smul_mem _ hp) (V.smul_mem _ hu)) zi zz
        simpa [G,z,mul_comm] using h'
      have g := ih G gi x hx xx.2
      simpa [G,xx.1,un] using g
    · apply ih F _ x hx xx.2
      intro p hp pi pz
      apply hi p hp pi
      have : p i = 0 := Classical.byContradiction fun hn => he ⟨p,hp,pi,pz,hn⟩
      simpa [this] using pz

structure Block (D : Core) (y : ℝ) (V : Sub r) (S' : Finset (Fin r)) : Prop where
  generated : Generated V
  height : y < 1/4
  big : 2 < S'.card
  no : ¬∃ x ∈ V, Clean D y S' x
  drop : ∀ i ∈ S', ∃ x ∈ V, Clean D y (S'.erase i) x
  move : Distance V S' 2
  support : ∀ A ⊆ S', A.card = 3 → ∃ p ∈ V, p none = 0 ∧ ∀ i, p (some i) ≠ 0 ↔ i ∈ A

theorem extract_block (hj : r=j+2) (h : y < 1/4) (hy : y ∈ deriv (spectrum D r) j)
    (hne : y ∉ spectrum D 2) :
    ∃ (V : Sub r) (S' : Finset (Fin r)), y ∈ deriv (S D V) j ∧ Block D y V S' := by
  classical
  obtain ⟨V,hg,hV,hu⟩ := refine_slice hy
  obtain ⟨_,v,hv,hv',_⟩ := deriv_nonempty hV
  have hd := dimension D V hV
  let P := fun m => ∃ T : Finset (Fin r), T.card = m ∧ ¬∃ x ∈ V, Clean D y T x
  have hex : ∃ m, P m := ⟨_,_,rfl,blocked hu⟩
  obtain ⟨T,he,hT⟩ := Nat.find_spec hex
  have dist : Distance V T 2 := by
    rintro p hp ht ⟨i,hi,hni⟩
    by_contra! hcount
    let A := T.filter (fun i => p (some i) ≠ 0)
    have hsub : A ⊆ T := Finset.filter_subset _ _
    have hpos : 0 < A.card := Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hni⟩⟩
    have lt : (T \ A).card < Nat.find hex := by
      have := Finset.card_sdiff_add_card_eq_card hsub;omega
    have start : ∃ x ∈ V, Clean D y (T \ A) x := by
      by_contra h';exact Nat.find_min hex lt ⟨_,rfl,h'⟩
    have pf : ∀ k ∈ T \ A, p (some k) = 0 := by
      intro k hk
      have h' := Finset.mem_sdiff.mp hk
      by_contra hn
      exact h'.2 (Finset.mem_filter.mpr ⟨h'.1,hn⟩)
    have sol := rescue (A := A) (n := 2) (by decide) hcount (by norm_num;linarith)
      (by linarith) hv hv' hp ht (fun k hk => (Finset.mem_filter.mp hk).2) pf start
    rw [Finset.sdiff_union_of_subset hsub] at sol
    exact (hT sol).elim
  have big : 2 < T.card := by
    by_contra! hsm
    apply hne
    apply spectrum_mono D hsm
    refine realize_fixed hV hv hv' ?_ hT
    intro p hp ht i hi
    by_contra hn
    exact (dist p hp ht ⟨i,hi,hn⟩).not_ge ((Finset.card_filter_le _ _).trans hsm)
  refine ⟨V,T,hV,hg,h,big,hT,?_,dist,?_⟩
  · intro i hi;by_contra hn
    have hlt := Finset.card_erase_lt_of_mem hi
    exact Nat.find_min hex (hlt.trans_eq he) ⟨_,rfl,hn⟩
  · intro A hs ha
    apply full_support hd _ A hs (by omega)
    rwa [show r-j=2 by omega]


def Dir (V : Sub r) (A : Finset (Fin r)) (p : Space r) :=
  p ∈ V ∧ p none=0 ∧ ∀ i ∉ A, p (some i)=0

theorem Block.thin (b : Block D y V S') {p : Space r} (hp : p ∈ V) (pt : p none = 0)
    {i j : Fin r} (h : ∀ l ∈ S', l ≠ i → l ≠ j → p (some l) = 0) :
    ∀ l ∈ S', p (some l) = 0 := by
  intro l hl
  by_contra h'
  have n := b.move p hp pt ⟨l,hl,h'⟩
  have sub : S'.filter (fun i => p (some i) ≠ 0) ⊆ {i,j} := by
    intro k hk
    obtain ⟨hk,hv⟩ := Finset.mem_filter.mp hk
    by_contra he
    simp at he
    exact hv (h k hk he.1 he.2)
  have sz : ({i,j} : Finset (Fin r)).card ≤ 2 := by by_cases e : i=j <;> simp [e]
  exact n.not_ge ((Finset.card_le_card sub).trans sz)

theorem Block.integral_dir (b : Block D y V S') (A : Finset (Fin r)) (hs : A ⊆ S')
    (ha : A.card=3) (i : Fin r) (hi : i ∈ A) :
    ∃ p : Space r, Dir V A p ∧ Integral p ∧ p (some i) ≠ 0 := by
  obtain ⟨q,hq,hqt,sq⟩ := b.support A hs ha
  let K := insert none (Aᶜ.image some)
  by_contra! no
  have cut : ∀ x ∈ V, (∀ j ∈ K, x j = 0) → x (some i)=0 := by
    apply generated_cut b.generated K (LinearMap.proj (some i))
    intro x hx ix kx
    apply no x _ ix
    refine ⟨hx,kx _ (by simp [K]),fun j hj => kx _ ?_⟩
    simp [K,hj]
  apply (sq i).mpr hi
  apply cut _ hq
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact hqt
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
  exact not_not.mp (fun hh => Finset.mem_compl.mp hl ((sq l).mp hh))

end FixedCore.Quarter
