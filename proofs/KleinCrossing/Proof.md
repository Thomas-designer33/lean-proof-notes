# One twist edge or two? The change occurs at 16 columns

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

On a Klein bottle grid with three rows and $N$ columns, are there more spanning trees with one twist edge or with two? One wins for $1\le N\le15$. Two win for every $N\ge16$. A single ratio also explains a constant in a second asymptotic observation.

## Weight the twist edges

Each column is a triangle. Corresponding vertices of successive columns are joined. The last column connects back to the first with the row order reversed. The letters at right repeat the first column, and crossings of the gold lines are not vertices. Give the three twist edges weight $y$ and every other edge weight one. Parallel edges are retained and loops contribute nothing. By the weighted matrix-tree theorem a principal Laplacian cofactor is

$$C_N(y)=c_0+c_1y+c_2y^2+c_3y^3.$$

Here $c_j$ counts trees using exactly $j$ twist edges. Write $P$ for the Laplacian of a path on $N$ vertices, $e,f$ for the first and last unit vectors, $J$ for the three by three all-ones matrix and $R$ for row reversal. The full Laplacian is

$$L=P\otimes I+I\otimes(3I-J)+y\big((ee^\top+ff^\top)\otimes I-(ef^\top+fe^\top)\otimes R\big).$$

## Three directions and two endpoints

Add $vv^\top$ to $L$, where $v$ puts mass $1/3$ on the three vertices of the first column and zero elsewhere. The resulting determinant equals $C_N(y)$. Indeed, start with a unit vector $u$ at a vertex. Expansion in that row and $\det L=0$ give $\det(L+uu^\top)=C_N(y)$. Multiply on the left by $I+(v-u)\mathbf1^\top$ and on the right by its transpose. The change has determinant one, preserves $L$ and sends $u$ to $v$.

In the row direction take $(1,1,1),(1,-2,1),(1,0,-1)$. They diagonalize $3I-J$ and $R$ simultaneously with eigenvalues $(0,3,3)$ and $(1,1,-1)$ respectively. The determinant becomes a product of three block determinants. Each block is positive definite at $y=0$. If $Ax=b$, then

$$\det(A+ybb^\top)=\det A\,(1+yb^\top x).$$

For the first block take $A=P+ee^\top/3$ and $b=f-e$. Index columns from zero. The solution $x_i=i$ gives $b^\top x=N-1$. For both other blocks take $A=P+3I$, with $b=f-e$ and $b=f+e$ respectively.

## A second-order recurrence

Define

$$U_0=0,\quad U_1=1,\quad U_{i+2}=5U_{i+1}-U_i,\qquad H_i=U_{i+1}-U_i.$$

Since $H_{i+1}-H_i=3U_{i+1}$, the vector $h=(H_0,\ldots,H_{N-1})^\top$ satisfies $(P+3I)h=3U_N f$. Reversing its entries changes the right side to $3U_N e$. Add or subtract these solutions and use $H_0=1$ to obtain

$$\frac{C_N(y)}{c_0}=(1+(N-1)y)\prod_{\sigma=\pm1}\left(1+\frac{2(H_{N-1}-\sigma)}{3U_N}y\right).$$

The recurrence also gives $H_{N-1}^2-1=3U_{N-1}U_N$. The difference between the two sides is invariant and initially zero. Set $q=U_{N-1}/U_N$. Comparing the linear and quadratic terms yields

$$\frac{c_1}{c_0}=N+\frac{1-4q}{3},\qquad\frac{3(c_1-c_2)}{c_0}=2-(N-3)(1-4q).$$

## Why the order switches here

Write $q_i=U_i/U_{i+1}$. From $q_0=0$ and $q_{i+1}=1/(5-q_i)$ the sequence increases strictly and stays below $1/4$. One more application gives $q_i<4/19$. Also $q_2=5/24$.

For $N\le3$ the difference is positive immediately. For $3<N\le15$ we have $q=q_{N-1}>5/24$, so $(N-3)(1-4q)<12/6=2$. For $N\ge16$ we have $(N-3)(1-4q)>13\cdot3/19>2$. This proves a single switch.

Finally $q_i$ tends to the smaller fixed point $(5-\sqrt{21})/2$. Thus the approximation in the entry holds in the relative sense. The additive difference has a strictly positive limit.

$$\frac{c_1}{N c_0}\longrightarrow1,\qquad \frac{c_1}{c_0}-N\longrightarrow\frac{2\sqrt{21}-9}{3}>0.$$

## Verification

Extract the project and run lake update. Then run lake build. KleinCrossing.lap and cofactor implement the matrix formulation with n+1 columns internally. Theorems factor and from_cofactor verify the factorization and coefficients. Theorems A401537_crossing, A401537_difference and A401537_relative use the actual column count N.

## Source and scope

Jean Lauro Muller · 2026-10-28 · [OEIS A401537](https://oeis.org/A401537) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A401/A401537.seq). See the observations in [A401537](https://oeis.org/A401537#COMMENTS) and the quadratic coefficient in [A401989](https://oeis.org/A401989#FORMULA). Both entries already list generating functions. We derive a common factorization directly from the Laplacian cofactor. The connection to trees uses the [weighted matrix-tree theorem](https://ocw.mit.edu/courses/18-212-algebraic-combinatorics-spring-2019/b4d0f3e6c82c73563ffaf4cb16da3960_MIT18_212S19_lec30.pdf#page=1). The Lean verification starts at the cofactor. This note has not been peer reviewed and makes no claim of priority.
