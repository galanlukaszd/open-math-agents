import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Private neighbors for a chosen set of targets

The definitions, the bare-neighborhood exchange lemma, and the original
private-neighbor injection adapt Exten298's `MinimumHost62.lean` from the
Erdős 151 discussion in lefttosolve2/open-math-agents pull request #20460.
The sharper bound restricts the codomain to pivots that see the target set.
-/

namespace Erdos151.PrivatePaths
open Finset SimpleGraph
open scoped Classical

def Bare {V : Type*} (G : SimpleGraph V) (x y : V) :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj z x ∧ G.Adj z y

def Good {V : Type*} (G : SimpleGraph V) (U : Finset V) :=
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
   ∀ a ∈ U, ∀ b ∈ U, ¬ Bare G a b

def Indep {V : Type*} (G : SimpleGraph V) (U : Finset V) :=
  ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b

private theorem bare_symm {V : Type*} {G : SimpleGraph V} {a b : V} (h : Bare G a b) :
    Bare G b a := ⟨h.1.symm, fun ⟨z,p,q⟩ => h.2 ⟨z,q,p⟩⟩

noncomputable def bareNeighborhood {V : Type*} (G : SimpleGraph V) (S T : Finset V) :=
  S.filter fun s => ∃ x ∈ T, Bare G x s

/-- Every independent set outside a maximum independent free set has at least
as many distinct bare neighbors in that set as it has vertices. -/
theorem independent_bare_hall {V : Type*} (G : SimpleGraph V) (S T : Finset V)
    (hST : Disjoint S T) (hS : Indep G S) (hT : Indep G T)
    (hmax : ∀ U, Good G U → U.card ≤ S.card) :
    T.card ≤ (bareNeighborhood G S T).card := by
  classical
  let B := bareNeighborhood G S T
  let R := S \ B
  have rsub : R ⊆ S := sdiff_subset
  have bsub : B ⊆ S := filter_subset _ _
  have cross (x : V) (hx : x ∈ T) (s : V) (hs : s ∈ R) : ¬ Bare G x s := by
    intro h
    exact (mem_sdiff.mp hs).2 (mem_filter.mpr ⟨rsub hs, x, hx, h⟩)
  have ri (a : V) (ha : a ∈ R) (b : V) (hb : b ∈ R) := hS a (rsub ha) b (rsub hb)
  have good : Good G (R ∪ T) := by
    constructor
    · intro a ha b hb c hc ⟨hab,hac,hbc⟩
      rcases mem_union.mp ha with hA|hA <;> rcases mem_union.mp hb with hB|hB <;>
        rcases mem_union.mp hc with hC|hC
      all_goals first | exact ri _ hA _ hB hab | exact ri _ hA _ hC hac | exact ri _ hB _ hC hbc
                      | exact hT _ hA _ hB hab | exact hT _ hA _ hC hac | exact hT _ hB _ hC hbc
    · intro a ha b hb e
      rcases mem_union.mp ha with hA|hA <;> rcases mem_union.mp hb with hB|hB
      · exact ri _ hA _ hB e.1
      · exact cross _ hB _ hA (bare_symm e)
      · exact cross _ hA _ hB e
      · exact hT _ hA _ hB e.1
  have hh := hmax _ good
  rw [card_union_of_disjoint (hST.mono_left rsub)] at hh
  have eq : R.card = S.card - B.card := card_sdiff_of_subset bsub
  have bound := card_le_card bsub
  change T.card ≤ B.card
  omega

/-- A private bare neighbor can only be charged at a vertex that sees the
target outside set. Counting empty pivots would weaken the inequality. -/
theorem private_path_bound {V : Type*} (G : SimpleGraph V) (S X : Finset V)
    (hd : Disjoint S X) (hi : Indep G S) (hm : ∀ U, Good G U → U.card ≤ S.card) :
    2 * X.card ≤ (S.filter (fun s => ∃ x ∈ X, Bare G x s)).card +
      ∑ x ∈ X, (S.filter (Bare G x)).card := by
  classical
  let B (x : V) := S.filter (Bare G x)
  have hpos (x : V) (hx : x ∈ X) : 1 ≤ (B x).card := by
    have h := independent_bare_hall G S {x}
      (hd.mono_right (singleton_subset_iff.mpr hx)) hi
      (by intro a ha b hb; simp only [mem_singleton] at ha hb; subst a; subst b; exact G.loopless.irrefl _) hm
    simpa [bareNeighborhood,B] using h
  let P := X.filter fun x => (B x).card = 1
  have one (x : P) : ∃ s, B x.val = {s} := card_eq_one.mp (mem_filter.mp x.property).2
  let f (x : P) := (one x).choose
  have spec (x : P) : B x.val = {f x} := (one x).choose_spec
  have hp (x : P) : f x ∈ S ∧ Bare G x.val (f x) := by
    have : f x ∈ B x.val := by rw [spec]; simp
    exact mem_filter.mp this
  let Q := S.filter fun s => ∃ x ∈ X, Bare G x s
  let F (x : P) : Q := ⟨f x, mem_filter.mpr
    ⟨(hp x).1, x.val, (mem_filter.mp x.property).1, (hp x).2⟩⟩
  have hj : Function.Injective F := by
    intro x y hxy
    apply Subtype.ext
    by_contra hne
    have eqf : f x = f y := congrArg Subtype.val hxy
    have hno : ¬ G.Adj x.val y.val := fun e =>
      (hp x).2.2 ⟨y.val,e.symm,eqf.symm ▸ (hp y).2.1⟩
    let T : Finset V := {x.val,y.val}
    have hTX : T ⊆ X := by
      intro a ha
      rcases mem_insert.mp ha with rfl|hh
      · exact (mem_filter.mp x.property).1
      · obtain rfl := mem_singleton.mp hh
        exact (mem_filter.mp y.property).1
    have hTi : Indep G T := by
      intro a ha b hb e
      simp only [T,mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals first | exact e.ne rfl | exact hno e | exact hno e.symm
    have heq : bareNeighborhood G S T = {f x} := by
      ext s
      simp only [bareNeighborhood,mem_filter,mem_singleton]
      constructor
      · rintro ⟨hs,a,ha,e⟩
        simp only [T,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl
        · have h : s ∈ B x.val := mem_filter.mpr ⟨hs,e⟩
          simpa [spec x] using h
        · have h : s ∈ B y.val := mem_filter.mpr ⟨hs,e⟩
          simpa [spec y,← eqf] using h
      · rintro rfl
        exact ⟨(hp x).1,x.val,by simp [T],(hp x).2⟩
    have h := independent_bare_hall G S T (hd.mono_right hTX) hi hTi hm
    rw [heq] at h
    simp [T,hne] at h
  have hpbound := card_le_card_of_injective hj
  have bound : 2*X.card ≤ P.card + ∑ x ∈ X, (B x).card := calc
    _ = ∑ _ ∈ X, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ X, ((if (B x).card = 1 then 1 else 0) + (B x).card) := by
      apply sum_le_sum
      intro x hx
      have := hpos x hx
      split <;> omega
    _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [P]
  exact bound.trans (Nat.add_le_add_right hpbound _)


/-- The same bound written as the sum of contributions from the intermediate
vertices of paths into the target set. -/
theorem path_bound_by_middle {V : Type*} (G : SimpleGraph V) (S X : Finset V)
    (hd : Disjoint S X) (hi : Indep G S) (hm : ∀ U, Good G U → U.card ≤ S.card) :
    2 * X.card ≤
      ∑ s ∈ S,
        ((X.filter (Bare G s)).card + if 0 < (X.filter (Bare G s)).card then 1 else 0) := by
  classical
  have hb := private_path_bound G S X hd hi hm
  have htranspose :
      (∑ x ∈ X, (S.filter (Bare G x)).card) =
        ∑ s ∈ S, (X.filter (Bare G s)).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro s _
    refine Finset.sum_congr rfl ?_
    intro x _
    have he : Bare G x s ↔ Bare G s x := ⟨bare_symm, bare_symm⟩
    simp only [he]
  rw [htranspose] at hb
  have hpivot :
      (S.filter (fun s => ∃ x ∈ X, Bare G x s)).card =
        ∑ s ∈ S, if 0 < (X.filter (Bare G s)).card then 1 else 0 := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl ?_
    intro s _
    have he : (∃ x ∈ X, Bare G x s) ↔ 0 < (X.filter (Bare G s)).card := by
      rw [Finset.card_pos]
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨x, mem_filter.mpr ⟨hx, bare_symm h⟩⟩
      · rintro ⟨x, hx⟩
        exact ⟨x, (mem_filter.mp hx).1, bare_symm (mem_filter.mp hx).2⟩
    simp only [he]
  rw [hpivot, add_comm, ← Finset.sum_add_distrib] at hb
  exact hb

noncomputable def neighbors {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    Finset V :=
  univ.filter (G.Adj v)

noncomputable def outside {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V)
    (v : V) : Finset V :=
  T \ insert v (neighbors G v)

private theorem filtered_outside {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : Finset V) {v s : V} (hvs : Bare G v s) :
    (outside G T v).filter (Bare G s) = (T.filter (Bare G s)).erase v := by
  ext x
  simp only [outside, neighbors, mem_filter, mem_sdiff, mem_insert, mem_univ, true_and,
    mem_erase, not_or]
  constructor
  · rintro ⟨⟨hT, hx, _⟩, h⟩
    exact ⟨hx, hT, h⟩
  · rintro ⟨hx, hT, h⟩
    exact ⟨⟨hT, hx, fun hvx => hvs.2 ⟨x, hvx.symm, h.1.symm⟩⟩, h⟩

/-- One may take any set of targets that contains every source or no source.
Each intermediate vertex contributes its number of sources times its number
of targets, less the source itself when appropriate, with one additional
unit exactly when it sees another target. -/
theorem target_sum_bound {V : Type*} [Fintype V] (G : SimpleGraph V) (P T : Finset V)
    (includeSources : Bool)
    (hpt : ∀ v ∈ P, v ∈ T ↔ includeSources = true)
    (hpure : ∀ v ∈ P, ∀ s, G.Adj v s → Bare G v s)
    (hmax : ∀ v ∈ P, ∀ U, Good G U → U.card ≤ (neighbors G v).card) :
    (∑ v ∈ P, 2 * (outside G T v).card) ≤
      ∑ s : V, (P.filter (Bare G s)).card *
        (let m := (T.filter (Bare G s)).card - includeSources.toNat
         m + if 0 < m then 1 else 0) := by
  classical
  let f (s : V) : ℕ :=
    let m := (T.filter (Bare G s)).card - includeSources.toNat
    m + if 0 < m then 1 else 0
  have one (v : V) (hv : v ∈ P) :
      2 * (outside G T v).card ≤ ∑ s ∈ neighbors G v, f s := by
    have hs (s : V) (hs : s ∈ neighbors G v) : G.Adj v s := (mem_filter.mp hs).2
    have hd : Disjoint (neighbors G v) (outside G T v) := by
      exact disjoint_left.mpr fun s hs ht => (mem_sdiff.mp ht).2 (mem_insert_of_mem hs)
    have hi : Indep G (neighbors G v) := by
      intro a ha b hb hab
      exact (hpure v hv a (hs a ha)).2 ⟨b, (hs b hb).symm, hab.symm⟩
    refine (path_bound_by_middle G _ _ hd hi (hmax v hv)).trans_eq ?_
    refine sum_congr rfl ?_
    intro s hns
    have hbare := hpure v hv s (hs s hns)
    rw [filtered_outside G T hbare]
    have hcard :
        ((T.filter (Bare G s)).erase v).card =
          (T.filter (Bare G s)).card - includeSources.toNat := by
      cases h : includeSources
      · have hnot : v ∉ T.filter (Bare G s) := fun hv' =>
          Bool.noConfusion (h ▸ (hpt v hv).mp (mem_filter.mp hv').1)
        simp [erase_eq_of_notMem hnot]
      · have hmem : v ∈ T.filter (Bare G s) :=
          mem_filter.mpr ⟨(hpt v hv).mpr h, bare_symm hbare⟩
        simp [card_erase_of_mem hmem]
    simp only [f, hcard]
  refine (sum_le_sum one).trans_eq ?_
  calc
    (∑ v ∈ P, ∑ s ∈ neighbors G v, f s) =
        ∑ s : V, ∑ v ∈ P, if G.Adj v s then f s else 0 := by
      simp only [neighbors, sum_filter]
      exact sum_comm
    _ = ∑ s : V, ∑ v ∈ P with Bare G s v, f s := by
      refine sum_congr rfl ?_
      intro s _
      rw [sum_filter]
      refine sum_congr rfl ?_
      intro v hv
      have he : G.Adj v s ↔ Bare G s v :=
        ⟨fun h => bare_symm (hpure v hv s h), fun h => h.1.symm⟩
      simp only [he]
    _ = _ := by simp [f]

end Erdos151.PrivatePaths

#print axioms Erdos151.PrivatePaths.target_sum_bound
