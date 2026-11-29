import Mathlib

/-!
# Tree divisibility conjecture (vertex-transitive graphs)

Source: https://github.com/Gillibert/ConjecturesGillibert/blob/main/tree_divisibility_conjecture.tex
Credit: @Gillibert

Let `G` be a finite connected vertex-transitive graph on `n` vertices. If `4` divides `n`, then
`n` divides the number `τ(G)` of spanning trees of `G`.

Translation notes:
* A spanning tree of `G` is a graph `T : SimpleGraph V` on the same vertex set with `T ≤ G` and
  `T.IsTree` (connected and acyclic). `τ(G)` is the number of such `T`, written with `Set.ncard`;
  the set is finite because `V` is.
* `4 ∣ Fintype.card V` already forces `V` to be nonempty, as Mathlib's `Connected` requires.
* Equivalent form from the source: `n ∣ τ(G)` or `τ(G)` is odd. The source proves that the odd
  part of `n` always divides `τ(G)` and that `n ∣ 2 τ(G)`, so only the factor `2` is in question,
  and only when `4 ∣ n`. For `n ≡ 2 (mod 4)` it can fail: the triangular prism has `n = 6` and
  `τ = 75`.
* `IsVertexTransitive` is the same definition as `LovaszConjecture.IsVertexTransitive`
  in formal-conjectures.
-/

namespace OMA.S_gillibert_tree_divisibility

open SimpleGraph

/-- A graph is vertex-transitive if any vertex can be mapped to any other by an automorphism. -/
def IsVertexTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v : V, ∃ φ : G ≃g G, φ u = v

theorem main :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → IsVertexTransitive G → 4 ∣ Fintype.card V →
      Fintype.card V ∣ Set.ncard {T : SimpleGraph V | T ≤ G ∧ T.IsTree} := by
  sorry

end OMA.S_gillibert_tree_divisibility
