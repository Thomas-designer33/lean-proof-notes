# One denominator and three numerator corrections for strip paths

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Stay at heights zero through three, moving one unit right with a height change of $+1,-1,+2$. Any initial distribution and any linear combination of endpoint counts give the same fourth-order recurrence. This explains two tables and corrects the generating functions in three individual entries.

## Start with the last step

Assign weights $p,q,r$ to the steps in the order above and write $a,b,c,d$ for the four endpoint counts. Splitting paths by their last edge gives the transfer

$$T(a,b,c,d)=(qb,\;pa+qc,\;ra+pb+qd,\;rb+pc).$$

Compose this linear map on an arbitrary vector and collect terms. The resulting operator identity holds over every commutative ring and applies in particular to the sum over all endpoints.

$$T^4=3pq\,T^2+2rq^2T-(pq)^2 I.$$

## Only four coefficients determine the numerator

Set every weight to one. The common denominator becomes $Q=1-3x^2-2x^3+x^4$. For a row with generating function $F$ and coefficients $u_n$, the recurrence cancels all terms of degree four or higher in $QF$.

$$QF=u_0+u_1 x+(u_2-3u_0)x^2+(u_3-3u_1-2u_0)x^3.$$

Summing the four numerators for starts at height zero and height one gives $1+2x+2x^2+x^3$ and $1+3x+2x^2$, respectively.

## Three corrections

Index the numerators by starting and ending heights. The quadratic sign for zero to zero, cubic coefficient for zero to three, and degree of the second nonzero term for one to two should be as follows.

$$P_{00}=1-2x^2-x^3,\qquad P_{03}=2x^2+2x^3,\qquad P_{12}=x+2x^2.$$

These correspond to [A247323](https://oeis.org/A247323#FORMULA), [A247326](https://oeis.org/A247326#FORMULA) and [A247355](https://oeis.org/A247355#FORMULA). The fourth-order recurrences for those rows are valid.

## Verification

Extract the project and run lake update. Then run lake build. StripTransfer.cardinality links path types to the transfer, transfer proves the weighted recurrence, and fromZero, fromOne and totals give the individual and summed numerators.

## Source and scope

Clark Kimberling · 2014-09-13 · [OEIS A247321](https://oeis.org/A247321) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A247/A247321.seq). See the tables [A247321](https://oeis.org/A247321#FORMULA) and [A247352](https://oeis.org/A247352#FORMULA). The permitted steps determine both the recurrence and the initial values. In the cited snapshot the parent tables give the correct numerators but each has a discrepancy in its initial data. Numbering rows by height from zero, row 3 of A247321 starts $0,0,2,2$ and row 1 of A247352 starts $1,0,2,2$. This note has not been peer reviewed and makes no claim of priority.
