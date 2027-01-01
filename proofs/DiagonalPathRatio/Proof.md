# Why the growth ratio of three-dimensional paths is near 30

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Replace one diagonal step by three axial steps and the endpoint stays fixed. From this local substitution we obtain the exact ratio limit and the limiting probability of any fixed initial word.

## The first step gives a ratio

Walk from the origin to (n,n,n). Write X, Y and Z for the three unit axial steps, D=(1,1,1) and T=(2,2,2). Let Wₙ be the set of paths, write aₙ for its size and choose a path uniformly. Deleting an initial D gives a bijection with paths to (n−1,n−1,n−1).

$$\Pr_{n+1}(\text{first step is }D)=\frac{a_n}{a_{n+1}}.$$

The axial steps occur equally often. Let x be the fraction of the word occupied by each one and let y and z be the fractions of D and T. Every nonempty path satisfies 3x+y+z=1. We show that the probability of an initial D tends to t³, where t is the unique positive solution of

$$3t+t^3+t^6=1.$$

## Mark a position

Let s be the five step frequencies, with the zero vector for the empty word. In a finite family W closed under permutations, mark an occurrence of the letter A. Rotate it to the front and keep its old index. This is reversible and preserves s. Giving each mark the weight g(s) divided by the word length gives

$$\sum_{w\in W}s_A(w)\,g(s(w))=\sum_{Av\in W}g(s(Av)).$$

Removing one letter changes each frequency by at most the reciprocal of the original length. A continuous g is uniformly continuous on the unit cube. Thus replacing g(s(Av)) on the right by g(s(v)) incurs an error tending to zero after division by the original family size.

For a fixed prefix p let wₚ(s) be the product of the frequencies of its letters, including repetitions. The remaining suffix family is still closed under permutations, and every path has length at least n/2. Iterating the identity yields

$$\mathbb E_n[w_p(s)g(s)]-\frac{1}{a_n}\sum_{pv\in W_n}g(s(v))\longrightarrow 0.$$

## Equal displacements allow identical suffixes

Write F ≡ G when the mean of (F−G)g tends to zero for every continuous test function g. We may add and subtract such identities and multiply by any continuous function by absorbing it into g. Prefixes of equal displacement give identical suffix sums. Comparing D with XYZ and T with DD gives

$$y\equiv x^3,\qquad z\equiv y^2\equiv x^6.$$

Substitution into 3x+y+z=1 gives 3x+x³+x⁶ ≡ 1. Subtract the equation for t and factor the difference.

$$(x-t)\left[3+(x^2+xt+t^2)(1+x^3+t^3)\right]\equiv 0.$$

The bracket is at least 3 and its reciprocal is continuous. Hence x ≡ t, y ≡ t³ and z ≡ t⁶. Allowing arbitrary test functions is crucial. Equality of means alone would not justify squaring both sides.

## Any fixed prefix

Take g=1. Each fixed initial word has limiting probability equal to the product of its letter probabilities. Thus any fixed number of initial steps become independent in the limit, with probabilities t, t, t, t³ and t⁶. In particular the probability of starting with D tends to t³. Taking reciprocals yields

$$29.994446 < \lim_{n\to\infty}\frac{a_{n+1}}{a_n}=t^{-3}<29.994447.$$

The polynomial is strictly increasing on the positive axis. At the rational endpoints 0.3218496573 and 0.3218496574 its values straddle 1, giving the stated strict bounds.

## Verification

Extract the project and run lake update. Then run lake build. Theorem transport gives the marked bijection. Theorems delete_prefix and exchange compare prefixes. Theorem balance expands the factorization into two explicit test functions. Theorems A339390 and prefix_law prove the bounded ratio limit and the product law for all fixed prefixes.

## Source and scope

William J. Wang · 2020-12-02 · [OEIS A339390](https://oeis.org/A339390) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A339/A339390.seq). This sharpens the observation of a ratio near 30 to an exact limit with rational bounds. The argument starts from path words and assumes neither monotonicity of the ratios nor the higher-order recurrence in the entry. This note has not been peer reviewed and makes no claim of priority.
