# When does a hypergeometric sum end in nine?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The entry asks whether every term ends in one or nine. Reading the finite sum backwards locates the nines exactly. They occur at $n\equiv1\pmod5$. Every other term ends in one.

## Start with the term one

Write $x^{\underline j}=x(x-1)\cdots(x-j+1)$, with the empty product equal to one. The upper parameter $-n$ terminates the series at $k=n$. Express the rising products as factorials and cancel the signs against $(-1)^k$. Setting $j=n-k$ gives

$$a(n)=\frac{(n+2)!^2(n+1)!}{4}\,{}_1F_3(-n;2,3,3;-1)=\sum_{j=0}^n T_j(n).$$

$$T_j(n)=\binom nj (n+1)^{\underline j}\big((n+2)^{\underline j}\big)^2.$$

This proves integrality. The first term is $T_0=1$. For $j>n$ the binomial coefficient vanishes, so the sum can be padded with zeros.

## Which terms does a prime erase?

For $j\ge1$ and any prime $p\le j+2$ we have $p\mid T_j(n)$. If $p\le j$, the second factor is a multiple of $j!$. Otherwise multiply by $j!$ to turn the binomial coefficient into a falling product. Take $n+1$ and $n+2$ from the other factors.

$$(j+2)!\mid(n+2)^{\underline{j+2}}=(n+2)(n+1)n^{\underline j}\mid j!\,T_j(n).$$

Here $p>j$, so $j!$ can be cancelled. Only the constant one survives modulo two. At most three terms survive modulo five.

## A fourth power singles out the index

Work in the field of five elements and put $x=n$. Adding the three terms and reducing by $x^5=x$ leaves a shifted fourth power.

$$1+x(x+1)(x+2)^2+\frac{x(x-1)}2\,x(x+1)\big((x+1)(x+2)\big)^2=2(x-1)^4-1.$$

For $x=1$ the right side is $-1$. Otherwise Fermat’s little theorem makes the fourth power one, giving one. Parity now determines the last digit. Even after discarding any finite prefix, the least positive period is five, since every period must carry a sufficiently late nine to another nine.

There is also a property for every positive modulus $d$. If $m\equiv n\pmod d$, then $a(m)\equiv a(n)\pmod d$. Falling products preserve congruences, but a binomial coefficient alone need not. The following identity avoids division.

$$\binom mj y^{\underline j}=m^{\underline j}\binom yj.$$

Set $y=m+1$, replace $m$ by $n$ in the falling product on the right, and apply the identity backwards. Now only the other falling products need updating. Pad the two sums to equal length and compare term by term.

## Verification

Extract the project and run lake update. Then run lake build. LastDigit.integral identifies the original series with an integer sum. Theorems cut and truncate implement the prime cutoff, last and periods give the digit and all tail periods, and preserves handles arbitrary moduli.

## Source and scope

Karol A. Penson · 2014-03-04 · [OEIS A238740](https://oeis.org/A238740) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A238/A238740.seq). The [last-digit observation](https://oeis.org/A238740#COMMENTS) gives two possible values. This proof locates each of them starting at $n=0$. This note has not been peer reviewed and makes no claim of priority.
