# Why does the sequence stop at 342?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Pontus von Brömssen suggested in A380383 that $342$ is the last population for which an even number of districts can attain the minimum vote count. We prove this and show that from $343$ on, every optimal partition has no ties and wins by exactly one district.

## Saving one vote

Split $n$ voters into any number of nonempty districts differing in size by at most one. Each voter chooses one of two parties. A strict majority wins a district and a tie counts for neither party. Let $a(n)$ be the fewest votes needed to win more districts than the opponent. Each dot represents a district. With $342$ voters, eighteen wins, one tie and seventeen losses cost just $95$ votes.

The useful question runs in the opposite direction. How many voters can a budget of $B$ votes accommodate? We show that for $B\ge95$, at most $B$ votes suffice throughout the range

$$1\le n\le 4B-2\lfloor\sqrt{4B+1}\rfloor+4.$$

This will beat any plan costing at least $96$ votes that has a tie or wins by at least two districts. We first explain why, then construct the plan and return to $342$.

## The cost of a tie

Let the district sizes be $m$ or $m+1$. Suppose $v$ votes give $W$ wins, $U$ losses and $T$ ties, with $W>U$. Put $D=4v-n$. For odd $m$ each tie has size $m+1$. For even $m$ each win requires at least $(m+2)/2$ votes. Adding over districts gives

$$2v\ge(m+1)W+mT+P,\qquad 2v+(m+1)U\ge n+W,$$

where $P=T$ for odd $m$ and $P=W$ for even $m$. The second inequality uses the strict majority in each win. A tie or a margin of at least two implies $W+T\ge U+2$ and $2W+P\ge2U+3$. Add the two bounds, then double the second to obtain

$$D\ge2m+U+3,\qquad n\le D+2mU-2.$$

Substituting $8mU\le(2m+U)^2\le(D-3)^2$ gives $4n\le(D-1)^2$, or equivalently

$$16v\le(D+1)^2.$$

For $v\ge96$ set $B=v-1$ and $s=\lfloor\sqrt{4B+1}\rfloor$. Since $4s^2<16v$, we get $2s\le D$. Hence $n\le4B-2s+4$, and the construction saves a vote. If $v\le95$, then $n\le4v-4\sqrt v+1\le381-4\sqrt{95}<343$.

## Turning a rectangle into districts

Take positive integers $x,z$ with $B=xz+r$ and $0\le r\le x$. Use $x$ wins against $x-1$ losses. Start each win with $z$ votes among $2z-1$ voters. Add one voter and one vote to each of $r$ wins. Each loss has $2z$ voters and no votes for the chosen party. The population is

$$4xz-x-2z+r=4B-(x+2z+3r).$$

Smaller positive populations are covered too. From a largest district remove an opposing voter if possible, otherwise a supporter. In a district of size at least two this cannot worsen the outcome. If every district is a singleton, remove a loss first. With only wins left, a single district suffices. It remains to achieve $x+2z+3r\le2s-4$.

## Choosing the two sides

Write $s+1=2h+e$ with $e$ zero or one. From $s^2\le4B+1<(s+1)^2$ we get $h\ge10$ and $1\le u=h(h+e)-B\le h$. Now set

$$q=\left\lfloor\frac{\lfloor\sqrt{4(u-1)+e}\rfloor-e}{2}\right\rfloor,\qquad j=u-1-q(q+e).$$

Then $0\le j\le2q+e$ and $2q\le h$. Our target is $x+2z+3r\le4h+2e-6$. Start with the preceding rectangle and then shift the sides. Each line gives $(x,z,r)$ with $xz+r=B$.

$$(h,\ h-1+e,\ h-u),$$

$$(h+q+1+e,\ h-q-1,\ 2q+e-j),$$

$$(h+q+3+e,\ h-q-2,\ 5q+5+2e-j-h).$$

The first two remainders are nonnegative. If the second line exceeds the target, the third remainder is also nonnegative. Any line meeting the target has $r\le x$. If all three exceed it, substitution gives

$$3q(q+e)+3j\le2h,\qquad h+3j\le5q+4+2e,\qquad 4h+3j\le14q+19+5e.$$

The first and third bounds imply $6q^2\le14q+24$, while the third also gives $40\le14q+24$. Thus $2\le q\le3$. The remaining rounding depends on whether the center is a square or an oblong.

## Absorbing the rounding error

For $e=0$, replace $h^2$ by the tangent to the square function at $5q$. The error is exactly $(h-5q)^2$. Using $q^2=5q-6$, take

$$(x,z,r)=\big(2q(h-13)+31,\ 5,\ (h-5q)^2-j\big).$$

For $q=2$ the inequalities give $10\le h\le11$ and $j\le1$. If $h=10$, the assumption $B\ge95$ forces $j=0$. For $q=3$ we have $14\le h\le15$ and $j=0$. Both ranges give $0\le r\le1$. The first costs at most $4h-8$. In the second, $(15-h)^2\le15-h$ bounds the cost by $3h+8\le4h-6$.

For $e=1$ we have $q=2$, $18+3j\le2h$ and $4h+3j\le52$. Thus $10\le h\le13$ and $0\le j\le1$. Take one side near $h/2$. With $p=\lfloor h/2\rfloor$, use the following lines for even and odd $h$, respectively.

$$(2h-3,\ p+1,\ p-4-j),\qquad(2h+3+6j,\ p-j,\ p-5).$$

For odd $h$ we have $j(h-11)=0$ since $j=1$ forces $11\le h\le12$. Both products therefore give $xz+r=h(h+1)-7-j=B$. The remainders are nonnegative and at most two for even $h$ and one for odd $h$. Substitution gives a cost of at most $4h-4$, completing the construction.

## Why 94 votes fall short

Return to $342$ voters. If $v\le94$ then $D\le34$. A tie or a margin of at least two would give $4n\le(D-1)^2$, which is impossible. Thus there are $w$ wins and $w-1$ losses. Put $z=\lfloor m/2\rfloor+1$. A win costs at least $z$ votes and each voter beyond size $2z-1$ costs another vote. A loss holds at most $2z$ voters. Hence

$$wz\le94,\qquad 342+w+2z\le94+3wz.$$

If $wz\le91$, then $w+2z\le25$ but $wz\ge83$, contradicting $8wz\le(w+2z)^2$. Also $w+2z\le34$ and $z\ge2$, so both factors are below $31$. This rules out $93=3\cdot31$ and $94=2\cdot47$.

This leaves $wz=92$. The bounds force $w+2z=28$, so $(w-2z)^2=48$, again impossible. Conversely, take five votes in each of eighteen districts of size nine, five in one district of size ten, and none in seventeen districts of size ten. These thirty-six districts attain $a(342)=95$. The last term is exactly $342$.

## Verification

Extract the project and run lake update. Then run lake build. The project includes BalancedDistricts.lean from the preceding note. In the EvenDistricts namespace, budget proves the capacity guarantee, sharp_shape gives the optimal structure, witness_342 checks the endpoint and last_even is the conjecture.

## Source and scope

Pontus von Brömssen · 2025-01-24 · [OEIS A380383](https://oeis.org/A380383) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A380/A380383.seq). The model is from [A380377](https://oeis.org/A380377). The original entry supplies the thirty-six-district example. We prove its optimality and the assertion about the last term without computing the preceding terms. This note has not been peer reviewed and makes no claim of priority.
