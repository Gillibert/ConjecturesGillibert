import Mathlib

/-!
# Brooks minus one for arc-transitive graphs

Source: https://github.com/Gillibert/ConjecturesGillibert/blob/main/arc_transitive_brooks_conjecture.tex
Credit: @Gillibert

Let `G` be a finite connected arc-transitive graph of valency `d ≥ 4`. Then `G` can be properly
coloured with `d - 1` colours, unless `G` is the complete graph `K_{d+1}`, the line graph of the
Petersen graph, or the circulant graph `C₁₃(1,5)`. Brooks' theorem gives `d` colours for every
connected graph other than complete graphs and odd cycles; the conjecture says that
arc-transitivity saves one more colour.

Translation notes:
* `G` is arc-transitive if for any two arcs (ordered pairs of adjacent vertices) `(u, v)` and
  `(x, y)` some automorphism maps `u` to `x` and `v` to `y`. For a connected graph with at least
  one edge this implies vertex-transitivity.
* The valency is stated as `(G.neighborSet v).ncard = d` for every vertex `v`, which needs no
  decidability instance. The conclusion `χ(G) ≤ d - 1` is `G.Colorable (d - 1)`.
* `G ≠ ⊤` excludes `K_{d+1}`: a connected `d`-regular complete graph has `d + 1` vertices.
* The Petersen graph is the Kneser graph on the `2`-subsets of a `5`-set, two subsets being
  adjacent when they are disjoint (`fromRel` also takes the symmetric closure and removes loops,
  which changes nothing here). Its line graph is Mathlib's `lineGraph`, whose vertices are the
  edges of the Petersen graph. `C₁₃(1,5)` is `circulantGraph {1, 5}` on `ZMod 13`, with jumps
  `±1` and `±5`. Both graphs have valency `4`, so these two exceptions only matter for `d = 4`.
* The hypothesis `4 ≤ d` is needed: every non-bipartite cubic graph has chromatic number `3`.
* The source proves the statement for `d ≥ 13`, from a theorem of Cranston and Rabern, so the
  open cases are `4 ≤ d ≤ 12`.
-/

namespace OMA.S_gillibert_arc_transitive_brooks

open SimpleGraph

/-- A graph is arc-transitive if any arc can be mapped to any other arc by an automorphism. -/
def IsArcTransitive {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v x y : V, G.Adj u v → G.Adj x y → ∃ φ : G ≃g G, φ u = x ∧ φ v = y

/-- The Petersen graph: the `2`-subsets of `Fin 5`, adjacent when disjoint. -/
def petersen : SimpleGraph {s : Finset (Fin 5) // s.card = 2} :=
  SimpleGraph.fromRel fun s t => Disjoint s.1 t.1

/-- The circulant graph `C₁₃(1,5)`: `ZMod 13` with jumps `±1` and `±5`. -/
def circulant13 : SimpleGraph (ZMod 13) :=
  SimpleGraph.circulantGraph {1, 5}

theorem main :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (d : ℕ),
      G.Connected → IsArcTransitive G → (∀ v, (G.neighborSet v).ncard = d) → 4 ≤ d →
      G ≠ ⊤ → IsEmpty (G ≃g petersen.lineGraph) → IsEmpty (G ≃g circulant13) →
      G.Colorable (d - 1) := by
  sorry

end OMA.S_gillibert_arc_transitive_brooks
