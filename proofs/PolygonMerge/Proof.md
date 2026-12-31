# How polygonal numbers interleave

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Why should two sorted unions have recurrences of orders seven and eleven? Write each union in rows and read the common quadratic term down the columns.

## Ordering the rows

The first union combines positive squares with decagonal numbers $D_r=(r+1)(4r+1)$ for $r\ge0$. Write row $r$ as

$$\bigl(D_r,\ (2r+2)^2,\ (2r+3)^2\bigr).$$

Including the step to the next row, the gaps are $3r+3,4r+5,r+1$, all positive. The first square occurs as $D_0=1$. The remaining squares come in even–odd pairs.

The second union combines centered squares $S_j=2j(j+1)+1$ with centered nonagons $E_j=9j(j+1)/2+1$ for $j\ge0$. This time write five entries per row.

$$\bigl(E_{2r},\ S_{3r+1},\ E_{2r+1},\ S_{3r+2},\ S_{3r+3}\bigr).$$

The five gaps are $9r+4,9r+5,3r+3,12r+12,3r+3$. Again the order is strict. We use $S_0=E_0$ only once. Both arrays list their entire unions without repetition.

## Two steps down a column

Read the rows in order, starting at $a_1$. The leading term in every column is $4r^2$ in the first array and $18r^2$ in the second. With row width $h$ and second difference $c$, this gives

$$a_{n+2h}-2a_{n+h}+a_n=c,\qquad (h,c)=(3,8)\ \text{or}\ (5,36).$$

The right side does not depend on the column. Subtracting adjacent identities works even across a row boundary and gives both of Barker’s recurrences.

$$a_m=a_{m-1}+2a_{m-h}-2a_{m-h-1}-a_{m-2h}+a_{m-2h-1}\qquad(m>2h+1).$$

## Only two boundary rows

Let $P,Q$ encode the first two rows as polynomials starting in degree zero, put $t=x^h$ and write $A(x)=\sum_{n\ge1}a_nx^n$. Sum the second differences with powers of $x$ as weights. The first two rows contribute boundary terms and every later coefficient is $c$.

$$(1-t)^2 A(x)=x\left(P+t(Q-2P)+\frac{ct^2}{1-x}\right).$$

Substitution of the row formulas gives both generating functions.

$$A_3(x)=\frac{x(1+3x+5x^2-x^3-x^5+x^6)}{(1-x)^3(1+x+x^2)^2}.$$

$$A_5(x)=\frac{x(1+4x+5x^2+3x^3+12x^4+x^5+5x^6+4x^7+x^{10})}{(1-x)^3(1+x+x^2+x^3+x^4)^2}.$$

## Verification

Extract the project and run lake update. Then run lake build. PolygonMerge.increasingF, increasingG, firstUnion and secondUnion verify the ordered unions. recA and recB prove the recurrences. A272266, A272267 and denominators establish the fractions over integral formal power series. Code indices start at zero, so the series carry a factor of x.

## Source and scope

Colin Barker · 2016-04-24 · [OEIS A272266](https://oeis.org/A272266) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272266.seq). For the second question see [OEIS A272267](https://oeis.org/A272267) and [its snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A272/A272267.seq). The two entries are treated in one note. This note has not been peer reviewed and makes no claim of priority.
