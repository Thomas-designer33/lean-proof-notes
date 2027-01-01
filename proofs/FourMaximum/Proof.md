# The largest sum of four roots

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

On square inputs the parity of the square root determines the correction. For general inputs, after scaling, one integer square root and one three-squares test suffice.

## When is the bound attained?

Write n as a sum of four squares with 0 ≤ a ≤ b ≤ c ≤ d and let M(n) be the largest possible a+b+c+d. Robert Israel's observation in the entry is

$$M(m^2)=2m-(m\bmod 2).$$

Allow the four integers to have either sign. Cauchy's inequality and the parity of squares give two constraints on their sum S.

$$S^2\le 4n,\qquad S\equiv n\pmod 2.$$

If a signed representation attains an upper bound valid for all signed representations, taking absolute values gives a solution to the original problem. The sum cannot decrease or exceed that bound. Sort the four entries to finish.

## Fixing the sum as one coordinate

Replace the four integers by their sum and the three differences obtained by splitting them into pairs. The rows of the transformation are mutually orthogonal and have length two.

$$X=a+b-c-d,\quad Y=a-b+c-d,\quad Z=a-b-c+d,$$

$$S^2+X^2+Y^2+Z^2=4n.$$

For odd n and odd S with S² ≤ 4n, the difference 4n−S² is 3 modulo 8. The Legendre–Gauss theorem gives three squares representing this difference. Modulo 4, X,Y,Z must all be odd. Flip the sign of X if needed to make S+X+Y+Z divisible by four. The other three numerators agree with it modulo four, so the inverse gives four integers.

$$4(a,b,c,d)=(S+X+Y+Z,S+X-Y-Z,S-X+Y-Z,S-X-Y+Z).$$

For odd n the maximum is therefore the largest odd integer at most 2√n. When m is odd, take n = m² and S = 2m−1. For even m four copies of m/2 attain equality, including at zero.

## One remainder test for even inputs

For positive n divisible by eight, reduction modulo four shows that all four roots have the same parity. They cannot all be odd since each odd square is 1 modulo 8. Halving the roots, or doubling them in reverse, gives

$$M(n)=2M(n/4)\qquad(8\mid n).$$

After scaling, let n be even and not divisible by eight. Write S = 2j. The entries X,Y,Z are even. Halve them to obtain the equation below. Conversely, any such triple makes j+x+y+z even by reduction modulo two, so the same inverse gives four integers.

$$n-j^2=x^2+y^2+z^2.$$

Put k = ⌊√n⌋. Start with j = k. By the three-squares theorem the only obstruction is n−k² of the form 4ʳ(8b+7). In that event k must be even. Indeed, an odd j has square 1 modulo 8, so n−j² would be 1, 3 or 5 modulo 8. Hence the odd choice k−1 attains the next possible score.

## An example with a drop of exactly two

Take n = 284. The integer square root is 16. The remainder 28 = 4·7 rules out 32. The next score, 30, has a short witness.

$$284=3^2+5^2+9^2+13^2,\qquad 3+5+9+13=30.$$

## Verification

Extract the project and run lake update. Then run lake build. Theorem A307531 handles square inputs. Theorem all_inputs proves that maximum returns the required maximum for every nonnegative integer. The project pins the three-squares library at 783ec66 and uses its Arith module with this project's Mathlib version.

## Source and scope

Rémy Sigrist · 2019-04-13 · [OEIS A307531](https://oeis.org/A307531) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A307/A307531.seq). Robert Israel posted the observation on April 14, 2019. The square case follows from [Theorem 2 and Proposition 3 of Goldmakher and Pollack](https://arxiv.org/abs/1703.03092). This note formalizes the corollary and a general recurrence for the maximum. The sufficiency proof for three squares uses results from Juan Pablo Traverso Gianini's [three-squares library](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5), released under Apache 2.0. Its README describes AI assistance in its development. This note has not been peer reviewed and makes no claim of priority.
