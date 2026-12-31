# Six continued fractions from one matrix split

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Keep the number of allowed cell values as a parameter. Peeling away the bottom row gives one operator that produces both alternating families of coefficients.

## Six formulas at once

Each entry has $q$ possible values including a distinguished zero. Let $[x^n]A_q$ count upper triangular matrices of dimension $n$ with no zero row or column. The empty matrix contributes $1$. Put $d_j=q^j-1$. Define a continued fraction two levels at a time.

$$\begin{aligned}a_k&=rq^k d_{k+1},& b_k&=(rq^k-1)d_k,\\C_k(r)&=\frac{1}{1-\dfrac{a_k x}{1-b_{k+1}xC_{k+1}(r)}}.\end{aligned}$$

Use tail $1$ at the cutoff and take stable coefficients. Then

$$\boxed{A_q(x)=C_0(1)=1+(q-1)x C_0(q).}$$

Taking $q=2,3,4$ gives both fractions in each of [A005321](https://oeis.org/A005321), [A289314](https://oeis.org/A289314) and [A289315](https://oeis.org/A289315).

## Which columns may vanish?

Append $k$ optional columns on the right of the triangle. Only these columns may be zero, and every row must remain nonzero. Call the count $N_{n,k}$. Starting with an object counted by $N_{n,k+1}$, append a nonzero bottom row of length $k+1$ aligned to the right. The leftmost optional column now belongs to the triangle.

If that column vanishes, removing it and the new row leaves an object counted by $N_{n,k}$ and a nonzero row of length $k$. Reinserting the zero column reverses the construction. Thus

$$N_{n+1,k}=d_{k+1}N_{n,k+1}-d_kN_{n,k},\qquad N_{0,k}=1.$$

## A shift becomes two neighboring levels

Define $Mf(t)=(1-t)f(t)+(qt-1)f(qt)$ and $\mathcal L_r(f)=\sum_{n\ge0}(M^nf)(r)x^n$. Then $N_{n,k}=(M^n1)(q^k)$ and $\mathcal L_r(f)=f(r)+x\mathcal L_r(Mf)$.

Take $p_k(t)=\prod_{j=0}^{k-1}(t-rq^j)$ and $y_k(t)=tp_k(t)$. These polynomials satisfy $p_{k+1}(qt)=q^k(qt-r)p_k(t)$. Substitution gives

$$Mp_{k+1}=d_{k+2}y_{k+1}+b_{k+1}y_k,\qquad y_k=rq^kp_k+p_{k+1}.$$

Write $U_k=\mathcal L_r(p_k)$, $Y_k=\mathcal L_r(y_k)$ and $T_k=U_k-xd_{k+1}Y_k$. Since $p_{k+1}(r)=0$, we obtain

$$T_0=1,\qquad T_{k+1}=xb_{k+1}Y_k,\qquad Y_k=rq^kU_k+U_{k+1}.$$

## No division by a vanishing series

Let $C_k^{(m)}$ end after $m$ pairs. We prove $U_k-C_k^{(m)}T_k$ is divisible by $x^{m+1}$. The base case is $U_k-T_k=xd_{k+1}Y_k$. Assuming the result one level deeper gives

$$(1-xb_{k+1}C_{k+1}^{(m)})Y_k\equiv rq^k U_k\pmod{x^{m+1}}.$$

The factor in parentheses has constant term one. Substitution into $T_k$ gains a power of $x$. At $k=0$ we get $\mathcal L_r(1)=C_0(r)$. Finally $(Mf)(1)=(q-1)f(q)$ gives the second fraction.

## Verification

Extract the project and run lake update. Then run lake build. FishburnCF.splitBoards gives the bijection. FishburnCF.counting verifies the matrix counts. FishburnCF.depth and FishburnCF.bala prove the coefficient formulas for every finite alphabet, including the empty matrix term.

## Source and scope

Peter Bala · 2017-07-03 · [OEIS A289314](https://oeis.org/A289314) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A289/A289314.seq). See also the formulas for [A005321](https://oeis.org/A005321) and [A289315](https://oeis.org/A289315). Throughout, the index measures matrix dimension. Counting by total entry weight gives a different sequence. This note has not been peer reviewed and makes no claim of priority.
