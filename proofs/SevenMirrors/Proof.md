# Two digits determine a seven-digit palindrome

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Fix the first and third digits. Apart from a linear number of pairs near four boundaries, there is exactly one palindrome shared by the two consecutive bases.

## Only the smaller base requires seven digits

Write Pₙ(a,b,c,d) for the base-n word abcdcba, one digit per letter. Let A(n) count the seven-digit numbers of this form that are also palindromes in base N = n+1, with no length restriction there. We prove

$$A(n)=n^2+O(n),\qquad \lim_{n\to\infty}\frac{A(n)}{n^2}=1.$$

First exclude a change of length. For n ≥ 128 we have N⁵ ≤ n⁶, leaving only six or seven digits in base N. In the six-digit case the number is below N⁶ ≤ (n+63)n⁵, so a = 1 and b < 63. Let R be the sum of the first three digits in base N. Each symmetric pair of exponents adds to 5, so expansion at N = 1+n gives

$$1+bn\equiv 2R+5Rn \pmod{n^2}.$$

Write 2R = 1+un with 0 ≤ u ≤ 6. Now 2b and 5+2u agree modulo n. Both lie between 0 and n−1, yet one is even and the other odd.

## Two divisions produce both rows

Choose a pair in the grid 0 ≤ a,c < n. Use nonnegative remainders in both divisions, even if the second dividend is negative.

$$3a=jn+r,\qquad 5a-2c=kn+t,\qquad u=2j+2-k.$$

Use lowercase letters for the first four digits in base n and capitals for the first four in base N. Keep a,c and fill in the other six digits.

$$b=r+u,\qquad d=n-t+2j-3u+4,$$

$$A=a-2j-1,\qquad B=n-r+u+7j+1,$$

$$C=c+5-11j-7u,\qquad D=t-10+12j+12u.$$

Why does one identity suffice? Evaluate both rows by the polynomial below. After substitution every term cancels, for arbitrary integers j,k. The divisions serve to put the digits in range.

$$P_n(a,b,c,d)=a(n^6+1)+b(n^5+n)+c(n^4+n^2)+dn^3=P_N(A,B,C,D).$$

Call the pair interior if a,c,r,t all lie in [256,n−256]. Since 0 ≤ j ≤ 2 and −2 ≤ k ≤ 4, both rows are legal. Their distances from 0 and n are at least 8 for b,B, at least 40 for C and at least 100 for D.

## Pinning down a second solution from both ends

For any solution let S be the digit sum of the second row and H its three-digit prefix. By symmetry the linear coefficient in the expansion at N = 1+n is 3S. The two lowest places give

$$S=a+un,\qquad 0\le u\le 6,\qquad b\equiv 3a+u\pmod n.$$

For two solutions at fixed a,c put q = Δb. Their values differ by q(n⁵+n)+Δd·n³. Taking the floor of each value divided by N⁴ gives its H. Use 0 ≤ N⁵−(n⁵+n) ≤ 5N⁴ and |Δd| < n. The two fractional parts differ by less than 1, giving the integer bound

$$|\Delta H-qN|\le 5|q|+1.$$

Equal carries u give equal b, so the two prefixes differ by at most one. Their parity then distinguishes them, and S recovers D. Every pair a,c therefore gives at most 14 solutions.

Compare an interior construction with any second solution. The margin at b gives q = Δu and |q| ≤ 6. Write ΔH = qN+e, so |e| ≤ 31. The margins at B,C prevent a carry in the prefix, giving ΔA = 0, ΔB = q and ΔC = e. Hence

$$nq=\Delta S=2(q+e)+\Delta D.$$

The right side has absolute value at most 74+n−100, below n. Thus q = 0. Substitute ΔD = −2ΔC into the difference of the two value identities and cancel n² to get nΔd = N²ΔC. The left side has absolute value below N², forcing ΔC = 0. The solutions coincide.

## Four boundaries affect only the linear term

For any noninterior pair, at least one of a,c,3a,5a−2c has residue near the boundary. There are at most 512 possible residues and seven quotients from −2 through 4. One more coordinate recovers the pair. For instance, given a and 5a−2c one recovers c uniquely.

Thus among the n² pairs the number E of exceptions is at most 4·512·7n. Each interior pair contributes one solution and each exception contributes between zero and fourteen. For n ≥ 128 this gives

$$n^2-14336n\le n^2-E\le A(n)\le n^2+13E\le n^2+186368n.$$

The constants simplify the boundary estimates. Divide by n² and take the limit.

## Verification

Extract the project and run lake update. Then run lake build. The set numbers uses Nat.digits. Theorem length_seven eliminates the shorter length and bounds gives explicit inequalities. See error_linear, A308918 and logarithmic_upper for the error, limit and proposed upper bound.

## Source and scope

A. H. M. Smeets · 2019-06-30 · [OEIS A308918](https://oeis.org/A308918) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A308/A308918.seq). The comment mentions at least seven digits. We treat exactly seven as in the sequence definition and do not sum over longer lengths. Max Alekseyev proved [finiteness for different lengths](https://math.stackexchange.com/a/3371018) and reported computing all seven-digit solutions in his [answer on linearization for equal lengths](https://mathoverflow.net/a/342945). Our focus is the asymptotic count and a proof without enumerating carries. This note has not been peer reviewed and makes no claim of priority.
