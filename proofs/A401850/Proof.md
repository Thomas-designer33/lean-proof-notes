# Why do lattice triangles come in multiples of eight?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Count equilateral triangles in the integer lattice with centroid at the origin. The normal of an ordered pair explains the factor $8$ and yields an exact count for squarefree $n$.

## The question

Fix a positive integer $n$. Write $a(n)$ for the number of unordered sets $\{u,v,w\}\subset\mathbb Z^3$ with $u+v+w=0$ and $|u|^2=|v|^2=|w|^2=2n$. Put $Q(x,y)=x^2+xy+y^2$ and let $r(n)$ count ordered integer solutions to $Q(x,y)=n$, with signs. These counts are [A401850](https://oeis.org/A401850) and [A004016](https://oeis.org/A004016), respectively.

For every positive integer we have

$$8\mid a(n),\qquad 3a(n)\ge 4r(n),\qquad a(n)>0\iff r(n)>0.$$

For squarefree $n$ the inequality becomes an equality.

$$\boxed{\,3a(n)=4r(n)\,}$$

## Eight octants

Choose two vertices in order. The third is $-u-v$, and its length condition becomes $u\cdot v=-n$. Each triangle gives six ordered pairs. The cross product $p=u\times v$ satisfies

$$|p|^2=|u|^2|v|^2-(u\cdot v)^2=3n^2.$$

No coordinate of $p$ vanishes. Otherwise $x^2+y^2=3n^2$ for some integers $x,y$. For odd $n$ this is impossible modulo $4$. For even $n$, both $x$ and $y$ are even, so division of all three integers by $2$ gives a solution with smaller positive $n$. Descent rules this out.

Change the sign of one coordinate of both vectors and swap them. This involution flips just that coordinate of $p$, so all eight open octants contain equally many ordered pairs. Writing $E$ for the number whose normal has three positive coordinates gives

$$6a(n)=8E,\qquad 3a(n)=4E.$$

Simultaneous negation $(u,v)\mapsto(-u,-v)$ preserves $p$ and has no fixed points. Thus $E$ is even. Since $3$ is coprime to $8$, the triangle count is a multiple of $8$.

## Where the factor 4/3 comes from

Focus on the diagonal normal $p=(n,n,n)$. Each solution of $Q(x,y)=n$ gives a pair

$$u=(x,y,-x-y),\qquad v=(-x-y,x,y).$$

Direct calculation gives $u\times v=(n,n,n)$. Conversely, $p\cdot u=0$ forces the coordinates of $u$ to sum to zero. Its length gives $Q(x,y)=n$ and $p\times u=2nv+nu$ determines $v$ uniquely. This accounts for exactly $r(n)$ pairs, giving $3a(n)\ge4r(n)$.

The key is to expand one squared coordinate of the cross product at a time. For every $i$,

$$p_i^2=n\big(3n-2Q(u_i,v_i)\big).$$

For squarefree $n$, divisibility of $p_i^2$ by $n$ implies divisibility of $p_i$ by $n$. In the positive octant all three coordinates are at least $n$, yet their squares sum to exactly $3n^2$. Each must equal $n$. Hence $E=r(n)$, which gives the claimed factor $4/3$.

## Removing denominators

To finish, suppose $a(n)>0$. Pick any ordered pair and compare its normal $p$ with $b=(n,n,n)$. If they coincide, the preceding bijection applies. Otherwise put $d=p-b$ and $D=|d|^2$. Reflection in the plane perpendicular to $d$ exchanges the two equal-length normals. Multiplying the reflected $u$ by $D$ gives the integer vector

$$z=Du-2(u\cdot d)d.$$

It is perpendicular to $b$ and has $|z|^2=2nD^2$, so $Q(z_1,z_2)=nD^2$.

More generally, suppose $Q(x,y)=nD^2$ for a positive integer $D$. Round each coordinate of $(x/D,y/D)$ to a nearest integer and write $(x,y)=D(a,b)+(r,s)$, where $|r|,|s|\le D/2$. Expansion shows $D\mid Q(r,s)$. For $q=Q(r,s)/D$ we have

$$0\le Dq=Q(r,s)\le 3D^2/4<D^2.$$

If $q=0$ then both remainders vanish and we are done. Otherwise set $t=Q(a,b)-n$. Expansion gives $q+Dt+2ar+as+br+2bs=0$. A second expansion now gives

$$Q(qa+tr,qb+ts)=nq^2.$$

The positive denominator drops from $D$ to $q$. Descent therefore yields an integral representation of $n$. The diagonal construction proves the converse.

## Verification

The Lean file witnesses the size of a finite set by the existence of a list without repetitions. Triangles are identified by equality of their vertex sets. Bijections, divisibility and descent do the counting without computing any lists of lattice points. The only dependency is the Lean standard library.

| Theorem | Meaning |
| --- | --- |
| Lattice.edge_count | Six ordered vertex pairs per triangle |
| Lattice.divisible_by_eight | Divisibility by eight |
| Lattice.lower_bound | Lower bound for every positive integer |
| Lattice.squarefree_count | Exact formula for squarefree integers |
| Lattice.positive_iff | Existence criterion |

## Sources and scope

[Revision 16 of A401850](https://github.com/oeis/oeisdata/blob/539e9c691cf8155b3c1aee211f57bd15f6acab75/seq/A401/A401850.seq) by Mahmoud Elgamal records the existence criterion and the squarefree count as conjectures and divisibility by eight as an empirical observation. All results here assume $n>0$.

The existence criterion also follows from [Ionascu’s theorem on side lengths](https://cs.uwaterloo.ca/journals/JIS/VOL10/Ionascu/ionascu2.html), since $0,u,-v$ form an equilateral lattice triangle of side $\sqrt{2n}$. See [Chandler and Ionascu](https://arxiv.org/abs/0710.0708) for a more general parametrization. This self-contained formalization makes no claim of priority. The text and code were generated by AI and have not been peer reviewed.
