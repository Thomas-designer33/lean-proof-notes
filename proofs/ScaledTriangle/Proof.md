# One descent for three generating functions

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Let $T(b)=b(b+1)/2$. List in increasing order from index zero the nonnegative $b$ for which $27T(b)+1=y^2$. Why do the numbers 970 and 940898 occur across three generating functions? They arise from one linear transformation and its square.

## Temporarily dropping a divisibility condition

Put $v=6b+3$, giving $3v^2=8y^2+19$. Temporarily drop $3\mid v$. The transformation below preserves the equation and the first coordinate of its inverse stays positive.

$$F(v,y)=(5v+8y,3v+5y),\qquad F^{-1}(v,y)=(5v-8y,5y-3v).$$

If $5y>3v$, the inverse decreases the positive second coordinate. Otherwise let $r=3v-5y$. Substitution gives

$$(y+r)^2+8yr=57.$$

Both numbers are nonzero. Since $(y+r)^2\ge4yr$, we get $yr\le4$ and thus $5\le y+r\le yr+1\le5$. The sum is five and the product four, leaving the seeds $(v,y)=(3,1),(7,4)$.

## Returning to the original condition every third step

The first coordinate of $F^3$ is $2v$ modulo three, so divisibility by three is preserved. The equation forces $v$ odd. The first seed qualifies immediately and the second first qualifies at $F^2(7,4)=(663,406)$. This follows directly from the action of $F$ modulo three.

$$F^3(v,y)=(485v+792y,297v+485y).$$

Hence $(b_0,y_0)=(0,1)$ and $(b_1,y_1)=(110,406)$. Iteration of $F^3$ gives two strictly interlacing branches. Its matrix has trace 970 and determinant one. Thus $y_{n+4}+y_n=970y_{n+2}$ and $y_ny_{n+4}=y_{n+2}^2-558657$.

## Where the three numerators come from

Write $D_j=1-jx^2+x^4$ and $T_n=T(b_n)$. Apply the [power sums of Note 104](https://power-series-lean-notes.sparseridge256.chatgpt.site/TrianglePowers-en.html#powers) with $27T_n=y_n^2-1$. The first four roots $1,406,1376,393821$ give the boundary terms. For [A286035](https://oeis.org/A286035) we get

$$\sum_{n\ge0}3T_nx^n=\frac{495x(37+388x+37x^2)}{(1-x)D_{940898}}.$$

For [A286036](https://oeis.org/A286036), subtracting the first power from the third gives

$$\sum_{n\ge0}T_ny_nx^n=\frac{330x(1+x)(7511+284889x+108094375x^2+284889x^3+7511x^4)}{D_{912670090}D_{970}}.$$

For [A286037](https://oeis.org/A286037), reducing fourth powers to squares and constants gives

$$\sum_{n\ge0}T_n^2x^n=\frac{27225xP(x)}{(1-x)D_{940898}D_{885289046402}},$$

$$P(x)=1369(1+x^6)+179256(x+x^5)+30879367019(x^2+x^4)+168661970400x^3.$$

## Verification

Extract the project and run lake update. Then run lake build. ScaledTriangle.endpoint, descent, complete and increasing establish the seeds, descent, completeness and order. The three numbered theorems and units verify the original forms and denominator units.

## Source and scope

Vladimir Pletser · 2017-05-01 · [OEIS A286035](https://oeis.org/A286035) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A286/A286035.seq). Colin Barker recorded the three empirical formulas on May 1, 2017. Robert Israel gave a related recurrence in [A285984](https://oeis.org/A285984). The descent here starts from the square condition and proves completeness of the seeds. This note has not been peer reviewed and makes no claim of priority.
