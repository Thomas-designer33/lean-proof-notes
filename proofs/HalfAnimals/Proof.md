# Directed animals and forbidden distances

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Cut the shape into horizontal layers. A one-dimensional exclusion rule then encodes its growth. We first compute the generating function on any finite transverse domain and then remove the far wall one coefficient at a time.

## A layer is a set

Take steps $(k,1)$ with $0\le k\le3$. A finite set contains the origin, every point is reachable from it within the set, and $2i\le3j$ everywhere. Let $a(n)$ count such sets with $n+1$ sites. Jeff Sponaugle proposed

$$A=\sum_{n\ge0}a(n)x^n,\qquad P=1+xA,\qquad P^2=1+x+xP^5.$$

Set $p=3j-2i$. A step changes $p$ by $3-2k$, a jump of one or three in either direction. At height $j$ every reachable point has $0\le p\le3j$ and $p\equiv j\pmod 2$, giving the unique inverse $i=(3j-p)/2$.

Let $N(S)$ be the nonnegative positions one jump from $S$. The next layer $T$ is any subset of $N(S)$. A site needs a predecessor, but choosing a path to the site contributes no extra multiplicity.

## An exact finite-domain formula

Restrict transverse positions to a finite set $U$. Write $F_U(S)$ for the series of shapes with first layer $S\subseteq U$, weighted by total size. Sites of $S$ have one parity. An empty first layer gives the empty shape.

$$F_U(\varnothing)=1,\qquad F_U(S)=x^{|S|}\sum_{T\subseteq N(S)\cap U}F_U(T)\quad(S\ne\varnothing).$$

Choose $z=-x/(1+x)$. Define $Z(U)=\sum_I z^{|I|}$ over subsets $I$ of $U$ with no two positions at distance $1$ or $3$. Put

$$G_U(S)=(-z)^{|S|}Z\bigl(U\setminus(S\cup N(S))\bigr).$$

For a single-parity set $M\subseteq U$, sum $G_U(T)$ over $T\subseteq M$. Each fixed $I$ picks up the factor $\sum_{T\subseteq I\cap M}(-1)^{|T|}$. Only sets avoiding $M$ survive.

$$\sum_{T\subseteq M}G_U(T)=Z(U\setminus M).$$

Set $M=N(S)\cap U$. After deleting $M$, each site of $S$ is isolated and contributes a factor $1+z$. Since $x(1+z)=-z$, the recurrence for $G_U$ agrees with that for $F_U$, with initial value $Z(U)$ at the empty layer. Each nonempty layer costs at least one power of $x$. Induction on degree gives

$$Z(U)F_U(S)=G_U(S).$$

## Two possibilities at the boundary

Write $Q_w=Z(\{0,\ldots,w-1\})$, with constant term $1$. Forbidding the leftmost site shortens the interval by one. At $S=\{0\}$ the formula gives, for every $w\ge1$,

$$1+F_{\{0,\ldots,w-1\}}(\{0\})=\frac{Q_{w-1}}{Q_w}.$$

If site $0$ is empty, $w-1$ sites remain. If occupied, it forbids $1$ and $3$. With $2$ empty the remaining width is $w-4$. With $2$ occupied the rest is an interval starting at $2$ whose first site must be occupied. Thus for $w\ge4$,

$$Q_w=Q_{w-1}+z\left(Q_{w-4}+Q_{w-2}-Q_{w-3}\right).$$

## Removing the far wall

No step moves more than three positions. When $w>3h$, a shape with at most $h$ sites cannot meet the far wall. Thus $Q_{w-1}/Q_w\equiv P\bmod x^{h+1}$. Multiplying consecutive ratios gives coefficientwise limit $P^r$ for $Q_{w-r}/Q_w$. Divide the recurrence by $Q_w$ to obtain

$$1-P=z(P^4+P^2-P^3),\qquad P-1=x(1-P+P^2-P^3+P^4).$$

Multiplying by $1+P$ gives the proposed quintic. The solution with constant term $1$ is unique, since subtracting two solutions and factoring out their difference leaves a series with constant term $2$. Substituting $P=1+xA$ also gives the other form in the entry.

$$A=1+2xA+4x^2A^2+3x^3A^3+x^4A^4.$$

## Verification

Extract the project and run lake update. Then run lake build. HalfAnimals.main counts rows of sites in the original coordinates. The map encodeAnimal preserves size. The theorems finite_domain and strip_formula cover arbitrary finite domains and intervals. The sums enter as set identities without individual generation of shapes.

## Source and scope

Jeff Sponaugle · 2026-12-03 · [OEIS A011791](https://oeis.org/A011791) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A011/A011791.seq). A [public proof by mafei-12](https://github.com/mafei-12/A011791-A011792-Lean/blob/604e558772c30066f0cbfafecbfd8f82b3012e69/HalfPlane.lean#L643) already covers more general even step counts, as [reported on 16 December 2026](https://github.com/lefttosolve2/open-math-agents/issues/301026). This is an independent formalization. For the gas method see [Le Borgne and Marckert, 2007](https://doi.org/10.37236/989). Uniqueness identifies the solution with [A259757](https://oeis.org/A259757). This note has not been peer reviewed and makes no claim of priority.
