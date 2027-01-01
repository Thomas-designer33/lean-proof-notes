# What is missing between two visits?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

A sequence defined by looking back through its history can be written down one column at a time. Each column has its own values and period. This arrangement gives every occurrence in A361172 and proves Neal Gersh Tolunsky’s observation about first occurrences.

## From a recurrence to a table

Start with 1. After a new value, write 1. Otherwise return to the most recent previous occurrence of the current value. The next term is the least positive integer missing from that interval, including both endpoints.

Write $T_k=k(k+1)/2$ and let $h(r)$ be the least positive $k$ with $r\le T_k$. Row $r$ has $h(r)$ entries. Rows and columns are numbered from 1. Starting at row $T_{k-1}+1$, column $k$ cycles through the integers from $T_{k-1}+1$ to $T_k$.

$$C(r,k)=T_{k-1}+1+\big((r-1-T_{k-1})\bmod k\big),\qquad 1\le k\le h(r).$$

For example, row 7 is $1,3,4,7$ and row 8 is $1,2,5,8$. We will prove that reading the rows in order gives the sequence.

## A new value ends each row

The columns occupy disjoint intervals in increasing order. The last column of row $r$ is still in its first cycle, so its entry is $r$. Every entry of every preceding row is smaller. This gives the reset at the row end, and the next row begins with 1.

If $k<h(r)$ then $r>T_k$, so column $k$ has already completed a cycle. The previous occurrence is in column $k$ of row $r-k$. It remains to examine the inclusive interval from there to column $k$ of row $r$.

## Why the next value is missing

Put $z=C(r,k+1)$. It belongs only to column $k+1$. The rows of that column inside the interval lie between $r-k$ and $r-1$. Its period is $k+1$, so $z$ is absent.

Now take any $1\le y<z$, belonging to column $j$. Since $z\le r$, the value $y$ has already appeared in row $y$. Let $m$ be its last row strictly before row $r$. Periodicity gives

$$j\le k+1,\qquad r-j\le m<r.$$

If $m>r-k$, its whole row lies inside. If $m=r-k$, then $j\ge k$ and the entry is at or after the left endpoint. The only earlier possibility is $j=k+1$ and $m=r-k-1$, which would give $y=z$ one period later. Thus every smaller positive value is present.

Every step therefore obeys the recurrence. Equal prefixes force the same reset or the same least missing value, so the recurrence determines this table uniquely.

## Locating every occurrence

Set $S(0)=0$ and $S(n)=\sum_{r=1}^n h(r)$. Each positive $k$ occurs as a row length exactly $k$ times in succession. The lengths form [A002024](https://oeis.org/A002024). Row $n$ ends with the first occurrence of $n$, at position $S(n)$ in [A060432](https://oeis.org/A060432).

More generally, for $k=h(n)$ all positions of $n$ are

$$S(n-1+kt)+k,\qquad t=0,1,2,\ldots$$

Each complete group of rows contributes a square, giving a direct formula.

$$S(T_j+u)=\frac{j(j+1)(2j+1)}6+(j+1)u,\qquad 0\le u\le j+1.$$

## Verification

Extract the project and run lake update. Then run lake build. Lean uses zero-based positions, rows and columns, and positive values. Theorems satisfies and unique establish the recurrence, firstIndex and occurrences locate the terms, and closed gives the formula.

## Source and scope

Neal Gersh Tolunsky · 2023-03-02 · [OEIS A361172](https://oeis.org/A361172) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361172.seq). This note proves the first-occurrence observation in A361172 and gives all positions. We use the partial-sum definition in A060432. Its separate conjecture on set diameters is outside the scope of this note. This note has not been peer reviewed and makes no claim of priority.
