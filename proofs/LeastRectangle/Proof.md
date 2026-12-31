# Cutting a rectangle from a partition

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

When the number of parts is twice the smallest part, cutting away the full rectangle leaves a compulsory zero. That zero explains the denominator in Peter Bala’s formula.

## One compulsory zero

Represent a partition by a nondecreasing list of positive integers. Fix its minimum $m\ge1$. Subtract $m$ from all $2m$ entries. The weight drops by $2m^2$ and the first entry becomes zero. Delete that entry.

What remains is a nondecreasing list of $2m-1$ nonnegative integers. More leading zeros are allowed because the minimum can repeat. Prepending one zero and adding $m$ to each entry recovers the partition.

## Where the denominator comes from

Let $F_d(q)$ count nondecreasing nonnegative lists of length $d$ by weight. For $d\ge1$, delete the initial zero if there is one. Otherwise subtract one from every entry. The two cases are disjoint and both operations are reversible.

$$F_0=1,\qquad F_d=F_{d-1}+q^dF_d,\qquad F_d=\frac{1}{\prod_{j=1}^d(1-q^j)}.$$

Combining the classes by minimum gives the proposed generating function.

$$\sum_{n\ge1}a(n)q^n=\sum_{m\ge1}\frac{q^{2m^2}}{\prod_{j=1}^{2m-1}(1-q^j)}.$$

## An arbitrary length rule

The proof works for any function $d\colon\mathbb N\to\mathbb N$. If minimum $m$ prescribes total length $d(m)+1$, the series is

$$\sum_{m\ge1} q^{m(d(m)+1)} F_{d(m)}(q).$$

The minimum cannot exceed the total weight. Thus the coefficient of $q^n$ stabilizes once all terms with $m\le n$ are included. This proves the identity over integral formal power series.

## Verification

Extract the project and run lake update. Then run lake build. LeastRectangle.rectangle proves the rectangle correspondence, reciprocal verifies the denominator, limit handles any length rule, and A237757 gives the exact coefficient identity.

## Source and scope

Clark Kimberling · Peter Bala · 2021-02-02 · [OEIS A237757](https://oeis.org/A237757) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A237/A237757.seq). This note proves the generating function. The entry’s asymptotic estimate is outside its scope. This note has not been peer reviewed and makes no claim of priority.
