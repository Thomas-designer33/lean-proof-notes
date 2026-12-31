# Two rows, one step apart

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

With exactly $2p$ odd divisors, the number of groups must be odd whenever it lies strictly between $2$ and the prime $p$.

## Skip the minimization

Sort the divisors of $N$ and break at ratios greater than $2$. Let $T(u,k)$ be the least positive integer with $u$ odd divisors and $k$ groups, with zero for an empty class. In this divisor formulation of the entry, the second conjecture holds.

$$p\ \mathrm{prime},\quad 4\le k<p,\quad 2\mid k\quad\Longrightarrow\quad T(2p,k)=0.$$

Write $N=2^t m$ with $m$ odd. Each odd divisor $d$ carries an unbroken chain $d,2d,\ldots,2^td$. We can therefore use just the divisors of $m$ with threshold $B=2^{t+1}$. A divisor $x$ begins a group exactly when no smaller divisor $y$ satisfies $x\le By$.

## Complementary rows

Since $p$ is prime and $\prod_{q\mid m,\ q\ \mathrm{prime}}(v_q(m)+1)=2p$, some prime $q$ satisfies $q^{p-1}\mid m$. Write $m=q^{p-1}r$. All the divisors of $m$ now fit in two rows.

$$X_i=q^i,\qquad Y_i=rq^i\qquad(0\le i<p).$$

An overlap would give $r=q^j$ with $0\le j<p$. Then $m$ would have only $p+j<2p$ divisors. Thus the rows are disjoint, the count proves completeness, and $r>1$.

## The offset forces parity

If $q\le B$, each row is internally connected, giving at most two groups. Now suppose $q>B$ and there are fewer than $p$ groups. Each row has a nonstarter, and its smaller neighbor must be in the other row. Canceling common powers of $q$ from the two cross-row links gives

$$r<q^a\le Br,\qquad q^b<r\le Bq^b,\qquad 0\le b<a<p.$$

Thus $q^b<q^a\le B^2q^b<q^{b+2}$, so $a=b+1$. In the first row $X_0,\ldots,X_{a-1}$ lie below $r$ and begin groups. Each later $X_i$ links back to $Y_{i-a}$. In the second row $Y_i$ links back to $X_{i+b}$ when $i+b<p$. All remaining $Y_i$ exceed $q^p>Bq^{p-1}$ and begin groups.

The rows contribute $b+1$ and $b$ group starts, respectively. Their sum $2b+1$ is odd.

## Verification

Extract the project and run lake update. Then run lake build. Stagger.stretch proves the change of threshold. Stagger.odd_middle gives the parity theorem and Stagger.zero_entries deduces the requested zero entries.

## Source and scope

Hartmut F. W. Hoft · 2026-09-25 · [OEIS A400412](https://oeis.org/A400412) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A400/A400412.seq). This treats conjecture 2. We use the equivalent divisor definition in the entry, with groups as in [A384222](https://oeis.org/A384222). See also [the correspondence between groups and parts](https://power-series-lean-notes.sparseridge256.chatgpt.site/DivisorLayers.html). Conjecture 1, on the parity of positive minimal values, is outside this result. This note has not been peer reviewed and makes no claim of priority.
