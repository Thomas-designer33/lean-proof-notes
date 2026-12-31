# How binary reversal forces the first and last bits

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Two reversal equations force every positive solution to start with the bits $1011$ and end in $11010$. The key is to extract a hidden palindrome.

## Removing the trailing zero

Let $R$ reverse the binary digits, discarding leading zeros after reversal, with $R(0)=0$. Set $y=R(x)$. The problem concerns positive integers $x$ with

$$|x+y-R(x+y)|=|x-y|+R(|x-y|)=x.$$

A positive integer reverses to an odd number, with $0<R(x)<2x$. Two positive integers have the same reversal precisely when their binary expansions differ only by trailing zeros. The larger is therefore twice the smaller or at least four times as large.

If $R(x+y)=y$, the bounds $x<x+y<3x$ force $x+y=2x$. This gives $x=y$, contradicting the second equation. Thus $R(x+y)=2x+y$. A positive even number shrinks under reversal, so $x+y$ is odd. Hence $x$ is even and $y<x$.

Now $R(x-y)=y$ and $y<2(x-y)$. The same argument forces $x=2(x-y)$. Putting $h=y$ gives the equivalence below. The converse follows by substitution using $R(2h)=R(h)$.

$$x=2h,\qquad h>0,\qquad R(h)=h,\qquad R(3h)=5h.$$

## Read high bits from low bits

Choose $P=2^m\le h<2P$. The numbers $3h$ and $5h$ have the same bit length. Since $5h\ge5P$ and $3h<6P$, both are in $[4P,8P)$. In particular $h\ge4P/3$.

If $h\ge3P/2$, the palindrome $h$ starts and ends with $11$. Then $3h$ ends with $01$, so $5h$ starts with $10$. This would give $5h<6P$, a contradiction. Thus $h<3P/2$.

This forces both ends of $h$ to read $101$. Thus $3h$ ends with $111$ and $5h$ starts with $111$, giving $5h\ge7P$. Combining the bounds,

$$\frac{11}{8}P<\frac75P\le h<\frac{12}{8}P.$$

So $h$ begins with $1011$ and ends in $1101$. Append a zero to prove the conjecture. Moreover $2\equiv-1\pmod3$, so reversal preserves divisibility by three. Thus $3\mid5h$, and every solution is divisible by three and contains just one factor of two.

## An infinite family

Take $t\ge4$ and $h=3(2^t-1)$. Here $1^j$ denotes a run of $j$ ones, possibly empty.

$$\begin{aligned}h&=(10\;1^{t-2}\;01)_2,\\3h&=(1000\;1^{t-4}\;0111)_2,\\5h&=(1110\;1^{t-4}\;0001)_2.\end{aligned}$$

The first line is a palindrome and the last two reverse into each other. Hence every $6(2^t-1)$ is a solution.

## Verification

Extract the project and run lake update. Run lake build. ReflectBits.characterization proves the equivalence, ReflectBits.A179697 handles the end blocks and divisibility, and ReflectBits.family and ReflectBits.unbounded prove the construction and unboundedness.

## Source and scope

The end blocks have an [earlier Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/0983524039a8cbfa631e0bbdf8036bb1fbe3bb36/proofs/oeis-a179697.lean) and [a statement review](https://github.com/lefttosolve2/open-math-agents/issues/316693). This note gives an independent palindrome characterization, divisibility results and an explicit infinite family.

Dylan Hamilton · Michael S. Branicky · 2026-11-08 · [OEIS A179697](https://oeis.org/A179697) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A179/A179697.seq). We use the reversal convention of [A030101](https://oeis.org/A030101). This proves the end-block conjecture and related observations. The explicit family need not exhaust the solutions. This note has not been peer reviewed and makes no claim of priority.
