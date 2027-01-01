/-
SPDX-License-Identifier: Apache-2.0
Licence text: LICENSES/Apache-2.0.txt (it covers this file only).

This file adapts Lean proofs from Left to Solve (https://lefttosolve.com),
Copyright 2026 Guillaume Baud and the Left to Solve contributors:
* reductions/gillibert-ggraph-lovasz.R1.lean and
* proofs/gillibert-ggraph-lovasz.R1.H4.R1.H1.lean, both credited to @ArneDeutsch
  (developed with OpenAI Codex; the second file was later revised by @cenyejinxi),
in https://github.com/lefttosolve2/open-math-agents.
Changes: the lemmas needed here were gathered in one file and restated for the definition of
`gGraph` used in `ggraph_lovasz_conjecture.lean`; `abelian_case` was added.
-/
import Mathlib

/-!
# The Lovász conjecture for G-graphs holds for abelian groups

Conjecture: https://github.com/Gillibert/ConjecturesGillibert/blob/main/ggraph_lovasz_conjecture.tex

* `abelian_case`: if `G` is a finite abelian group and the `G`-graph of `S ⊆ G` is connected and
  vertex-transitive, then it has a Hamiltonian path. This is the statement of
  `ggraph_lovasz_conjecture.lean`, with `Group G` replaced by `CommGroup G`.
* `cyclic_arrangement`: the same conclusion for any finite group `G`, if the elements of `S` can be
  arranged in a cycle so that `⟨s⟩⟨t⟩ = ⟨t⟩⟨s⟩` for consecutive `s`, `t`, with at most one
  exception. The abelian case follows, since all these subgroups permute.

The conjecture for all finite groups remains open.

Idea of the proof. Vertex-transitivity forces all elements of `S` to have the same order, so Hall's
theorem gives a perfect matching between any two parts `V_s` and `V_t`. Following the cyclic
arrangement, these matchings form a permutation `f` of the vertices. Where two consecutive
subgroups permute, the edges between their parts form disjoint complete bipartite graphs, which
allows the cycles of `f` to be merged into one Hamiltonian path, as in an Eulerian trail.

Checked with Lean v4.33.1 and Mathlib 0df444a3. The `#print axioms` commands at the end report only
`propext`, `Classical.choice` and `Quot.sound`.
-/

namespace GillibertGGraphAbelian

open SimpleGraph Finset
open scoped Classical Pointwise

/-! ### Definitions, as in `ggraph_lovasz_conjecture.lean` -/

/-- A graph is vertex-transitive if any vertex can be mapped to any other by an automorphism. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

/-- The vertices of the `G`-graph: an element `s` of `S` and a right coset of `⟨s⟩`. -/
abbrev GVertex {G : Type} [Group G] (S : Set G) : Type :=
  Σ s : S, Quotient (QuotientGroup.rightRel (Subgroup.zpowers (s : G)))

/-- The simple `G`-graph: `(s, ⟨s⟩x)` and `(t, ⟨t⟩y)` with `s ≠ t` are adjacent when the cosets
`⟨s⟩x` and `⟨t⟩y` have a common element `g`. -/
def gGraph {G : Type} [Group G] (S : Set G) : SimpleGraph (GVertex S) :=
  SimpleGraph.fromRel fun u v =>
    u.1 ≠ v.1 ∧ ∃ g : G, u.2 = Quotient.mk _ g ∧ v.2 = Quotient.mk _ g

/-! ### Cosets and adjacency -/

section Basic
variable {G : Type} [Group G] {S : Set G}

/-- The right cosets of `⟨s⟩`. -/
abbrev Cycles (s : G) : Type := Quotient (QuotientGroup.rightRel (Subgroup.zpowers s))

/-- The vertex `(s, ⟨s⟩x)`. -/
abbrev pt (s : S) (x : G) : GVertex S := ⟨s, Quotient.mk _ x⟩

theorem gGraph_adj {a b : GVertex S} : (gGraph S).Adj a b ↔
    a.1 ≠ b.1 ∧ ∃ g : G, Quotient.mk _ g = a.2 ∧ Quotient.mk _ g = b.2 := by
  unfold gGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, ⟨h, g, ha, hb⟩ | ⟨h, g, hb, ha⟩⟩
    · exact ⟨h, g, ha.symm, hb.symm⟩
    · exact ⟨h.symm, g, ha.symm, hb.symm⟩
  · rintro ⟨h, g, ha, hb⟩
    exact ⟨fun e => h (congrArg Sigma.fst e), .inl ⟨h, g, ha.symm, hb.symm⟩⟩

theorem pt_eq (s : S) (x y : G) :
    pt s x = pt s y ↔ y * x⁻¹ ∈ Subgroup.zpowers (s : G) := by
  rw [Sigma.mk.inj_iff, heq_eq_eq, eq_self, true_and, Quotient.eq, QuotientGroup.rightRel_apply]

theorem pt_rep_iff (v : GVertex S) (x : G) : pt v.1 x = v ↔ Quotient.mk _ x = v.2 := by
  obtain ⟨s, c⟩ := v
  exact ⟨fun h => sigma_mk_injective (β := fun s : S => Cycles (s : G)) h,
    fun h => congrArg (Sigma.mk s) h⟩

theorem adj_pt (s t : S) (x : G) (h : s ≠ t) : (gGraph S).Adj (pt s x) (pt t x) :=
  gGraph_adj.mpr ⟨h, x, rfl, rfl⟩

theorem finite_vertex [Finite G] : Finite (GVertex S) := by
  unfold GVertex
  infer_instance

/-- With a single element in `S`, a connected `G`-graph has a single vertex. -/
theorem single_tag (h : (gGraph S).Connected) [Subsingleton S] : Subsingleton (GVertex S) := by
  have hb : gGraph S = ⊥ := by
    ext a b
    exact iff_of_false (fun e => (gGraph_adj.mp e).1 (Subsingleton.elim _ _)) (by simp)
  rw [hb] at h
  exact SimpleGraph.preconnected_bot_iff_subsingleton.mp h.preconnected

theorem adj_iff_product (s t : S) (x y : G) :
    (gGraph S).Adj (pt s x) (pt t y) ↔
    s ≠ t ∧ y * x⁻¹ ∈ (Subgroup.zpowers (t : G) : Set G) * (Subgroup.zpowers (s : G) : Set G) := by
  rw [gGraph_adj]
  constructor
  · rintro ⟨hne, g, hg, hg'⟩
    have a := (pt_rep_iff (pt s x) g).mpr hg
    have b := (pt_rep_iff (pt t y) g).mpr hg'
    refine ⟨hne, y * g⁻¹, (pt_eq t g y).mp b, g * x⁻¹, (pt_eq s x g).mp a.symm, ?_⟩
    group
  · rintro ⟨hne, b, hb, a, ha, e⟩
    refine ⟨hne, a*x, (pt_rep_iff (pt s x) _).mp ?_, (pt_rep_iff (pt t y) _).mp ?_⟩
    · exact ((pt_eq s x (a*x)).mpr (by simpa using ha)).symm
    · apply (pt_eq t (a*x) y).mpr
      rw [mul_inv_rev, ← mul_assoc, ← e, mul_inv_cancel_right]
      exact hb

end Basic

/-! ### Vertex-transitivity forces equal orders -/

section Orders
variable {G : Type} [Group G] [Finite G] {S : Set G}

omit [Finite G] in
theorem pt_tags_injective (f : gGraph S ≃g gGraph S) (x : G) :
    Function.Injective (fun s : S => (f (pt s x)).1) := by
  intro s t h
  by_contra hne
  exact (gGraph_adj.mp (f.map_adj_iff.mpr (adj_pt s t x hne))).1 h

theorem one_per_tag (f : gGraph S ≃g gGraph S) (x : G) (s : S) :
    ∃! y : Cycles (s : G), ∃ t : S, f ⟨s, y⟩ = pt t x := by
  have inj := pt_tags_injective f.symm x
  obtain ⟨t, h⟩ := Finite.surjective_of_injective inj s
  change (f.symm (pt t x)).1 = s at h
  subst s
  refine ⟨(f.symm (pt t x)).2, ⟨t, f.apply_symm_apply _⟩, ?_⟩
  rintro y ⟨u, hu⟩
  have eq : f.symm (pt u x) = ⟨(f.symm (pt t x)).1, y⟩ := by
    rw [← hu, f.symm_apply_apply]
  have e := congrArg Sigma.fst eq
  have ut : u = t := inj e
  subst u
  exact sigma_mk_injective (β := fun s : S => Cycles (s : G)) eq.symm

theorem orbit_sum {V : Type} {Γ : SimpleGraph V} [Fintype (Γ ≃g Γ)]
    (vt : IsVertexTransitive Γ) (w : V → ℕ) (u v : V) :
    ∑ f : Γ ≃g Γ, w (f u) = ∑ f : Γ ≃g Γ, w (f v) := by
  obtain ⟨g, rfl⟩ := vt u v
  exact (Equiv.sum_comp (Equiv.mulRight g) (fun f : Γ ≃g Γ => w (f u))).symm

theorem equal_classes (vt : IsVertexTransitive (gGraph S)) (s t : S) :
    Nat.card (Cycles (s : G)) = Nat.card (Cycles (t : G)) := by
  have := finite_vertex (S := S)
  let A := gGraph S ≃g gGraph S
  have : Finite A := DFunLike.finite _
  let _ : Fintype A := Fintype.ofFinite A
  let w := fun v : GVertex S => if ∃ u, v = pt u 1 then 1 else 0
  let k := ∑ f : A, w (f (pt s 1))
  have hk (r : S) : Nat.card (Cycles (r : G)) * k = Fintype.card A := by
    let _ : Fintype (Cycles (r : G)) := Fintype.ofFinite _
    calc
      _ = ∑ y : Cycles (r : G), k := by simp [Nat.card_eq_fintype_card]
      _ = ∑ y : Cycles (r : G), ∑ f : A, w (f ⟨r, y⟩) :=
        Finset.sum_congr rfl fun y _ => orbit_sum vt w _ _
      _ = ∑ f : A, ∑ y : Cycles (r : G), w (f ⟨r, y⟩) := Finset.sum_comm
      _ = ∑ _ : A, 1 := by
        refine Finset.sum_congr rfl fun f _ => ?_
        obtain ⟨y, hp, hu⟩ := one_per_tag f 1 r
        rw [Finset.sum_eq_single y]
        · exact if_pos hp
        · intro z _ hzy
          exact if_neg fun hz => hzy (hu z hz)
        · simp
      _ = _ := by simp
  have pos : 0 < k := by
    by_contra! h
    have hz : k = 0 := Nat.eq_zero_of_le_zero h
    exact Fintype.card_ne_zero (α := A) (by simpa [hz] using (hk s).symm)
  exact Nat.eq_of_mul_eq_mul_right pos ((hk s).trans (hk t).symm)

omit [Finite G] in
theorem classes_mul_order (x : G) : Nat.card (Cycles x) * orderOf x = Nat.card G := by
  let H := Subgroup.zpowers x
  have e : Cycles x ≃ (G ⧸ H) := QuotientGroup.quotientRightRelEquivQuotientLeftRel H
  rw [Nat.card_congr e, ← Subgroup.index_eq_card, ← Nat.card_zpowers]
  exact H.index_mul_card

theorem equal_orders (vt : IsVertexTransitive (gGraph S)) (s t : S) :
    orderOf (s : G) = orderOf (t : G) := by
  have : Nonempty (Cycles (s : G)) := ⟨Quotient.mk _ 1⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Cycles (s : G)))
  rw [classes_mul_order, equal_classes vt s t, classes_mul_order]

end Orders

/-! ### A perfect matching between two parts, by Hall's theorem -/

section Matching
variable {G : Type} [Group G] {S : Set G}

theorem count_layer [Fintype G] (s : S) (D : Finset (Cycles (s : G))) :
    (univ.filter fun x : G => (Quotient.mk _ x : Cycles (s : G)) ∈ D).card =
      D.card * orderOf (s : G) := by
  rw [← sum_card_fiberwise_eq_card_filter]
  refine sum_const_nat fun c _ => ?_
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, ← Nat.card_zpowers]
  exact Nat.card_congr ((Equiv.mulRight z⁻¹).subtypeEquiv fun x => by
    rw [eq_comm, Quotient.eq, QuotientGroup.rightRel_apply]; rfl)

theorem layer_matching [Finite G] (s t : S) (eq : orderOf (s : G) = orderOf (t : G)) :
    ∃ f : Cycles (s : G) → Cycles (t : G), Function.Injective f ∧ ∀ c, ∃ x : G,
      Quotient.mk _ x = c ∧ Quotient.mk _ x = f c := by
  let _ := Fintype.ofFinite G
  let _ := Fintype.ofFinite (Cycles (t : G))
  refine (Fintype.all_card_le_filter_rel_iff_exists_injective
    fun (c : Cycles (s : G)) (d : Cycles (t : G)) =>
      ∃ x : G, Quotient.mk _ x = c ∧ Quotient.mk _ x = d).mp fun D => ?_
  apply Nat.le_of_mul_le_mul_right _ (orderOf_pos (s : G))
  rw [← count_layer s D, eq, ← count_layer t]
  exact card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, mem_filter.mpr
    ⟨mem_univ _, Quotient.mk _ x, (mem_filter.mp hx).2, x, rfl, rfl⟩⟩

end Matching

/-! ### Merging the cycles of a permutation into one path

To order the vertices, take a longest trail in the directed multigraph whose arcs are the vertices,
arc `v` running from the class of `f⁻¹ v` to the class of `v`. In-degrees equal out-degrees, so the
trail is closed, and by the linking hypothesis it uses every arc. -/

/-- An ordering of all vertices with consecutive ones adjacent is a Hamiltonian path. -/
theorem path_of_order {V : Type} [DecidableEq V] {Γ : SimpleGraph V}
    (l : List V) (hne : l ≠ []) (chain : l.IsChain Γ.Adj)
    (distinct : l.Nodup) (span : ∀ v, v ∈ l) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  refine ⟨_,_,SimpleGraph.Walk.ofSupport l hne chain,?_⟩
  intro v
  rw [SimpleGraph.Walk.support_ofSupport]
  exact List.nodup_iff_count_eq_one.mp distinct v (span v)

theorem switch_path {V A : Type} [Finite V] [DecidableEq V] [Nonempty V] {Γ : SimpleGraph V}
    (f : Equiv.Perm V) (c : V → A)
    (edge : ∀ i j, c i = c j → Γ.Adj i (f j))
    (linked : ∀ P : V → Prop, (∀ v, P v ↔ P (f v)) →
      (∀ i j, c i = c j → (P i ↔ P j)) → ∀ i j, P i → P j) :
    ∃ (u v : V) (p : Γ.Walk u v), p.IsHamiltonian := by
  let _ := Fintype.ofFinite V
  let l := fun v => c (f.symm v)
  obtain ⟨i₀⟩ := ‹Nonempty V›
  let T := {s : {s : List V // s.Nodup} // ∃ x y, x :: s.1.map c = s.1.map l ++ [y]}
  have : Nonempty T := ⟨⟨⟨[],List.nodup_nil⟩,c i₀,c i₀,rfl⟩⟩
  obtain ⟨⟨⟨s,nd⟩,x,y,tr⟩,mt⟩ := Finite.exists_max fun s : T => s.1.1.length
  have incoming (a b) (u : List V) (p : a :: u.map c = u.map l ++ [b]) (perm : s.Perm u)
      (i) (h : c i = a) : i ∈ s := by
    by_contra miss
    have := mt ⟨⟨i::u,List.nodup_cons.mpr ⟨fun h => miss (perm.mem_iff.mpr h),
      perm.nodup_iff.mp nd⟩⟩,l i,b,by simp [h,p]⟩
    simp [perm.length_eq] at this
  have closes : x = y := by
    by_contra ne
    let g (a : A) : ℕ := if a = x then 1 else 0
    have h := congrArg (fun L => (L.map g).sum) tr
    have le := sum_le_sum_of_subset (f := fun i => g (l i)) (subset_univ s.toFinset)
    rw [Equiv.sum_comp f.symm (fun i => g (c i)),
      ← sum_subset (f := fun i => g (c i)) (subset_univ s.toFinset) fun i _ hi =>
        if_neg fun e => hi (List.mem_toFinset.mpr (incoming _ _ _ tr (.refl _) i e)),
      List.sum_toFinset _ nd,List.sum_toFinset _ nd] at le
    simp [g,Ne.symm ne,Function.comp_def] at h le
    omega
  subst y
  have rot (u) (h : s.IsRotated u) : u.map c = (u.map l).rotate 1 := by
    obtain ⟨n,rfl⟩ := h
    have : s.map c = (s.map l).rotate 1 := by
      cases s with
      | nil => rfl
      | cons a t =>
        simp at tr ⊢
        exact tr.1 ▸ tr.2
    simp [List.map_rotate,this,List.rotate_rotate,Nat.add_comm]
  have perm : (s.map c).Perm (s.map l) := rot s (.refl s) ▸ List.rotate_perm _ _
  have back (i) (h : c i ∈ s.map c) : i ∈ s := by
    obtain ⟨k,hk,e⟩ := List.mem_map.mp (perm.mem_iff.mp h)
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hk
    exact incoming (l k) (l k) (k::q ++ p)
      (by simpa using congrArg (l k :: ·) (rot _ List.isRotated_append))
      List.perm_append_comm i e.symm
  obtain ⟨j,hj⟩ :=
    List.exists_mem_of_length_pos (mt ⟨⟨[i₀],List.nodup_singleton _⟩,l i₀,c i₀,rfl⟩)
  have step (k) (hk : f k ∈ s) : k ∈ s :=
    back k (perm.mem_iff.mpr (List.mem_map.mpr ⟨f k,hk,by simp [l]⟩))
  have fwd : Set.MapsTo f {v | v ∈ s} {v | v ∈ s} :=
    Equiv.Perm.perm_symm_mapsTo_iff_mapsTo.mp fun v hv => step _ (by simpa using hv)
  refine path_of_order s (List.ne_nil_of_mem hj) (List.isChain_iff_getElem.mpr fun n hn => ?_) nd
    fun v => linked (· ∈ s) (fun v => ⟨(fwd ·),step v⟩)
      (fun a b e => ⟨fun h => back b (e ▸ List.mem_map_of_mem h),
        fun h => back a (e ▸ List.mem_map_of_mem h)⟩) j v hj
  have e : c s[n] = l s[n+1] := by
    have := List.getElem_of_eq (rot s (.refl s)) (i := n) (by simp; omega)
    simpa [List.getElem_rotate,Nat.mod_eq_of_lt hn] using this
  simpa using edge _ (f.symm s[n+1]) e

/-! ### The main argument -/

/-- Arrange the elements of `S` in a single cycle `σ`. If the cyclic subgroups of consecutive
elements permute, except possibly after one element `b`, then a connected vertex-transitive
`G`-graph has a Hamiltonian path. -/
theorem cyclic_arrangement {G : Type} [Group G] [Finite G] {S : Set G} [Nontrivial S]
    (hc : (gGraph S).Connected) (vt : IsVertexTransitive (gGraph S))
    (σ : Equiv.Perm S) (cyc : σ.IsCycleOn Set.univ) (b : S)
    (perm : ∀ s : S, s ≠ b →
      (Subgroup.zpowers (s : G) : Set G) * (Subgroup.zpowers (σ s : G) : Set G) =
      (Subgroup.zpowers (σ s : G) : Set G) * (Subgroup.zpowers (s : G) : Set G)) :
    ∃ (u v : GVertex S) (p : (gGraph S).Walk u v), p.IsHamiltonian := by
  have := finite_vertex (S := S)
  have := hc.nonempty
  have ne (s : S) := cyc.apply_ne Set.nontrivial_univ (Set.mem_univ s)
  choose e he using fun s : S => layer_matching s (σ s) (equal_orders vt s (σ s))
  let f := Equiv.ofBijective _
    (Finite.injective_iff_bijective.mp (σ.injective.sigma_map fun s => (he s).1))
  let c (v : GVertex S) := {w | w.1 = σ v.1 ∧ (gGraph S).Adj v w}
  have hf (v) : f v ∈ c v := ⟨rfl, gGraph_adj.mpr ⟨(ne v.1).symm, (he v.1).2 v.2⟩⟩
  have sub (v u w : GVertex S) (e : v.1 = u.1) (good : v.1 ≠ b) (h : w ∈ c v) (k : w ∈ c u) :
      c u ⊆ c v := by
    rintro q ⟨hq, huq⟩
    obtain ⟨_, z, huz, hqz⟩ := gGraph_adj.mp huq
    obtain ⟨hw, hvw'⟩ := h
    obtain ⟨hvw, x, hvx, hwx⟩ := gGraph_adj.mp hvw'
    obtain ⟨-, huw⟩ := k
    obtain ⟨-, y, huy, hwy⟩ := gGraph_adj.mp huw
    have hqw : q.1 = w.1 := by rw [hq, hw, e]
    have ab : z*x⁻¹ ∈
        (Subgroup.zpowers (v.1 : G) : Set G) * (Subgroup.zpowers (σ v.1 : G) : Set G) :=
      ⟨z*y⁻¹, by
          rw [e]
          exact QuotientGroup.rightRel_apply.mp (Quotient.exact (huy.trans huz.symm)),
        y*x⁻¹,
        hw ▸ QuotientGroup.rightRel_apply.mp (Quotient.exact (hwx.trans hwy.symm)),
        by group⟩
    rw [perm _ good, ← hw, ← hqw] at ab
    refine ⟨e ▸ hq, ?_⟩
    have := (adj_iff_product v.1 q.1 x z).mpr ⟨hqw ▸ hvw, ab⟩
    rwa [(pt_rep_iff v x).mpr hvx, (pt_rep_iff q z).mpr hqz] at this
  refine switch_path f c (fun i j e => (show f j ∈ c i from e.symm ▸ hf j).2) ?_
  intro P matchP color v w
  have same (x : G) (t : S) : P (pt t x) ↔ P (pt b x) := by
    obtain ⟨n, h⟩ := cyc.exists_pow_eq' (Set.toFinite _) (Set.mem_univ t) (Set.mem_univ b)
    induction n generalizing t with
    | zero => rw [show t = b from h]
    | succ n ih =>
      by_cases good : t = b
      · rw [good]
      refine Iff.trans ?_ (ih (σ t) h)
      obtain ⟨u, hu⟩ := f.surjective (pt (σ t) x)
      have hw : pt (σ t) x ∈ c (pt t x) := ⟨rfl, adj_pt _ _ _ (ne t).symm⟩
      have hw' := hu ▸ hf u
      have e : t = u.1 := σ.injective hw'.1
      exact (color _ u (Set.Subset.antisymm (sub u _ _ e.symm (e ▸ good) hw' hw)
        (sub _ u _ e good hw hw'))).trans (hu ▸ matchP u)
  obtain ⟨walk⟩ := hc.preconnected v w
  induction walk with
  | nil => exact id
  | @cons a a' _ adj _ ih =>
    obtain ⟨_, x, ha, hb⟩ := gGraph_adj.mp adj
    have h := (same x a.1).trans (same x a'.1).symm
    simp only [pt, ha, hb] at h
    exact fun k => ih (h.mp k)

/-- **The Lovász conjecture for G-graphs holds for abelian groups.** If `G` is a finite abelian
group and the `G`-graph of `S` is connected and vertex-transitive, it has a Hamiltonian path. -/
theorem abelian_case :
    ∀ {G : Type} [CommGroup G] [Finite G] (S : Set G),
      (gGraph S).Connected → IsVertexTransitive (gGraph S) →
      ∃ (a b : GVertex S) (p : (gGraph S).Walk a b), p.IsPath ∧ ∀ v, v ∈ p.support := by
  intro G _ _ S hc vt
  rcases subsingleton_or_nontrivial S with _ | _
  · have := single_tag hc
    obtain ⟨u⟩ := hc.nonempty
    exact ⟨u, u, .nil, .nil, fun v => by simp [Subsingleton.elim v u]⟩
  · obtain ⟨σ, cyc, _⟩ := (Set.countable_univ (α := S)).exists_cycleOn
    obtain ⟨a, b, p, hp⟩ := cyclic_arrangement hc vt σ cyc (Classical.arbitrary S)
      fun s _ => mul_comm _ _
    exact ⟨a, b, p, hp.isPath, hp.mem_support⟩

end GillibertGGraphAbelian

#print axioms GillibertGGraphAbelian.cyclic_arrangement
#print axioms GillibertGGraphAbelian.abelian_case
