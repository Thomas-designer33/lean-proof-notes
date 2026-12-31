# Add a row to an even triangle

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Allow an extra row to be all zero. That single choice combines two successive dimensions and explains the odd exponents in the generating function.

## A row of cells

Take upper triangular integer matrices of arbitrary dimension with no zero row. The weight is the sum of absolute values, with weight zero for the empty matrix. Let $a_d$ count matrices of weight $d$.

A cell of weight zero has one value. A cell of positive weight has a choice of two signs. The series for a cell and then a matrix of dimension $m$ are

$$B=1+2x+2x^2+\cdots=\frac{1+x}{1-x},\qquad P_m=\prod_{j=1}^m(B^j-1).$$

Subtract one for the forbidden zero row at each length. Thus $x^m$ divides $P_m$, so only finitely many dimensions contribute at any fixed weight.

## A top row that may be empty

Place a row of length $2k+1$ above a matrix of dimension $2k$, aligning the right edges. If it is zero, erase it to recover the smaller matrix. Otherwise keep the larger one. Both cases are reversible.

$$P_{2k}+P_{2k+1}=B^{2k+1}P_{2k}.$$

Extract $B^j$ from each factor. The even number of minus signs makes them cancel. The exponent is $1+\cdots+2k+(2k+1)=(k+1)(2k+1)$. This gives the proposed form.

$$\boxed{\sum_{d\ge0}a_dx^d=\sum_{k\ge0}B^{(k+1)(2k+1)}\prod_{j=1}^{2k}(B^{-j}-1).}$$

## Verification

Extract the project and run lake update. Then run lake build. FishburnRows.generated combines objects by weight and FishburnRows.matrices builds the series from cells. FishburnRows.bala proves the first $N$ terms on the right already give the complete coefficient of degree $d$ whenever $2N>d$.

## Source and scope

Peter Bala · 2017-07-02 · [OEIS A289313](https://oeis.org/A289313) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A289/A289313.seq). Rows must be nonzero. Columns may vanish. The formalization uses additive cell weights for the sum of absolute values. This note has not been peer reviewed and makes no claim of priority.
