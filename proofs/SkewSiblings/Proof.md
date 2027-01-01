# One digit finds a sibling

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Rémy Sigrist observed that the sibling of a node can be found by swapping 1 and 2 at the lowest nonzero digit of its skew-binary label. That digit is precisely the child’s position in its family.

## Reading the tree

Start with the empty word $S_0$ and put $S_{k+1}=S_k S_k\,(k+1)$. For instance, $S_3$ reads $1,1,2,1,1,2,3$. The nested prefixes define [A082850](https://oeis.org/A082850). Place each positive integer $n$ on the level given by letter $n$. Within each level the labels increase from left to right and form consecutive pairs.

In canonical skew binary, [A169683](https://oeis.org/A169683), the weights from right to left are $1,3,7,15,\ldots$. Digits are 0 or 1 except that the lowest nonzero digit may be 2. For example, $10=7+3$ and $13=7+2\cdot3$ read $110$ and $120$. They form a sibling pair on level 2.

## Locating a subtree

Allow $b\ge2$ children and repeat the preceding word $b$ times. Write $w_k$ for the length of the word. Columns $q$ on level $k$ start at zero. Let $P_k(q)$ count the nodes before that subtree and let $N_k(q)$ label its root.

$$w_0=0,\qquad w_{k+1}=b w_k+1,\qquad N_k(q)=P_k(q)+w_k.$$

Each parent lists its subtrees before itself. Exactly $r$ equal-sized subtrees precede child $r+1$. Consequently

$$P_k(bq+r)=P_{k+1}(q)+r w_k\qquad(0\le r<b).$$

To verify the column indices directly, put $C(q)=\sum_{i\ge1}\lfloor q/b^i\rfloor$. Only finitely many terms are nonzero and $C(bq+r)=q+C(q)$. Thus $P_k(q)=q w_k+C(q)$ satisfies the recursion and $P_k(0)=0$. On a fixed level the intervals $(P_k(q),N_k(q)]$ are disjoint and ordered from left to right.

For any positive integer, start with a prefix containing it. Unless it labels the root, descend into the unique child interval containing it. Height decreases at each step, so this reaches a root. Conversely, repeatedly dividing any column by $b$ reaches zero, so every subtree lies in some prefix. A root follows all its child intervals, preventing labels from coinciding at different heights.

## Turning columns into digits

Write $q$ in ordinary base $b$ with digits $e_0,e_1,\ldots$ from low to high. Iterate the recursion for the starting position and add the root offset to get

$$N_k(bq+r)=(r+1)w_k+\sum_{i\ge0}e_i w_{k+1+i}.$$

This is the canonical skew expansion with lowest nonzero digit $d=r+1$. Each legal digit string specifies a level and a column, and the interval partition proves existence and uniqueness. All children in a family share the upper digits. Their lowest nonzero digits run from 1 to $b$.

For $b=2$ we have $w_k=2^k-1$. Swapping siblings replaces $d$ by $3-d$, a distance of $2^k-1$ between labels. This proves the digit rule in A361198 and explains the fixed-point-free involution.

## The next letter tells the direction

Mark leaves by 0 and all other nodes by 1. The resulting word is [A308187](https://oeis.org/A308187). Iterating $0\mapsto001,\quad 1\mapsto1$ from 0 gives finite words, each consisting of two copies of its predecessor followed by 1. This matches the tree recursion.

Each right child is followed by its parent, and every internal node is preceded by its right child. With the entry’s stated offset of 1 for A308187, we obtain

$$a(n)<n\quad\Longleftrightarrow\quad \mathrm{A308187}(n+1)=1.$$

## Verification

Extract the project and run lake update. Then run lake build. Theorem family identifies the digits for any branching factor, canonical proves uniqueness, and sigrist and direction formalize the two observations for the binary tree.

## Source and scope

Rémy Sigrist · 2025-03-02 · [OEIS A361198](https://oeis.org/A361198) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361198.seq). The entry dates to March 4, 2023. The digit rule was added on March 2, 2025. A related complementary word appears in Section 2 of [Jackson and Ruskey](https://doi.org/10.37236/1052). Only A361198 is counted here. This note has not been peer reviewed and makes no claim of priority.
