# Counting cycles in a chain of triangles

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A layer of three vertices can carry a cycle, but cannot accommodate two disjoint cycles. This lets us count from left to right and prove the empirical generating function in A339136.

## Exactly two edges across an occupied cut

Line up n triangles and join corresponding vertices in neighboring layers. This is the Cartesian product C₃ □ Pₙ. We count simple cycles by their undirected edge sets, ignoring starting points and directions. Write aₙ for the count, with a₀=0 for the empty graph.

Sum the chosen degrees to the left of any cut. Internal edges contribute twice and crossing edges once. All used degrees are two, so the crossing count is even. There are only three available edges. A nonempty cut uses two and can be named by the omitted vertex.

## Free ends and a forced interior

A cycle occupying just one layer is a triangle. For a longer cycle two crossing edges arrive at either end. Join their endpoints directly or take the two-edge detour through the third vertex.

In an interior layer, identical incoming and outgoing pairs saturate both vertices, leaving no triangle edge to add. Distinct pairs have one common vertex already saturated. The remaining two vertices each need one more edge, forcing the edge between them.

We must also exclude multiple components. A nonempty edge set with all degrees zero or two is a disjoint union of cycles. If split into two such families, each family needs at least two vertices in every layer it visits. They cannot both visit the same layer. Consecutive nonempty cuts therefore belong to one cycle. Lean expresses connectivity directly by forbidding a split into two nonempty edge sets of degrees zero or two.

## Read from the left

Fix an incoming pair and let pₙ count completions on the remaining n layers. No layer means no completion. With one more layer, either close immediately in two ways or choose one of three outgoing pairs and continue. The forced interior makes the count independent of the incoming label.

$$p_0=0,\qquad p_{n+1}=2+3p_n,\qquad p_n=3^n-1.$$

For a whole cycle the first layer can be empty, form a triangle on its own, or start a longer cycle with a chosen outgoing pair and one of the two end connections. The edge set uniquely recovers all the choices.

$$a_{n+1}=a_n+1+6p_n=a_n+6\cdot 3^n-5.$$

## The count and its generating function

Summing the differences gives the closed form. For three layers there are three single triangles, twelve cycles on each of the two adjacent pairs and thirty-six spanning all three layers, for a total of sixty-three.

$$a_n=3^{n+1}-5n-3.$$

Summing the differences as formal power series and clearing the denominator with constant coefficient one yields the proposed formula.

$$G(x)=\sum_{n\ge0} a_n x^n=\frac{x(1+9x)}{(1-x)^2(1-3x)}.$$

## Verification

Extract the project and run lake update. Then run lake build. The definition deg labels a triangle edge by its opposite vertex. Theorems cycle_cons and path_cons decompose undirected edge sets. Theorems nextCycle_bij and nextPath_bij prove the bijections. Theorems closed_form and A339136 give the formula and formal power series identity.

## Source and scope

Seiichi Manyama · 2020-11-25 · [OEIS A339136](https://oeis.org/A339136) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A339/A339136.seq). This proves the empirical generating function listed by Václav Kotešovec on 9 December 2020. Each layer is represented by its triangle edges and the three possible edges to the next layer. No edge leaves the last layer. This note has not been peer reviewed and makes no claim of priority.
