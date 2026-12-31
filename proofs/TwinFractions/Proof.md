# Why do two continued fractions agree?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

One fraction changes at every level. The other repeats a two-level pattern. Shifting one parameter controls the difference between their truncations.

## Two truncations

Start both tails at $1$. Add one level to the first fraction and two to the second. Bala conjectured that their limits agree as formal series.

$$\begin{aligned}L_{n+1}(t,u)&=\frac{1}{1-tx(1+ux)L_n(tx,ux)},\\R_{n+1}(t,u)&=\frac{1}{1+u-\dfrac{u+tx}{1-tx^2R_n(tx^2,u)}}.\end{aligned}$$

In fact for any $n,m\ge d$ we have

$$\boxed{[x^d]L_n(t,u)=[x^d]R_m(t,u).}$$

## Move one parameter

Treat $a=t$ and $b=tu$ as independent parameters. Write $L_n=V_n/F_n$ with initial numerator and denominator both $1$. Then

$$\begin{aligned}V_{n+1}(a,b)&=F_n(ax,bx^2),\\F_{n+1}(a,b)&=V_{n+1}(a,b)-(ax+bx^2)V_n(ax,bx^2).\end{aligned}$$

Compare the denominator with the one obtained by shifting only $a$ to $ax$. Keep the following correction term.

$$W_n(a,b)=F_n(a,b)-F_n(ax,b)+axV_n(ax,b).$$

Two substitutions give the next relation, with $W_0=ax$ and $W_1=ax^2$.

$$W_{n+2}(a,b)=W_{n+1}(ax,bx^2)-(ax+bx^2)W_n(ax^2,bx^4).$$

Induction gives $ax^{n+1}\mid W_n$. The extra power of $x$ comes from shifting the first parameter.

## Pair the levels

Write $f_n(t)=F_n(t,tu)$ and $v_n(t)=V_n(t,tu)$. Insert these into the numerator and denominator recursions of the second fraction. The two residuals are

$$\begin{aligned}v_{n+1}(t)-f_n(tx^2)+tx^2v_n(tx^2)&=W_n(tx,tux^2),\\f_{n+1}(t)-(1+u)v_{n+1}(t)+(u+tx)f_n(tx^2)&=-uW_n(tx,tux^2)-Z_n,\end{aligned}$$

Here $Z_0=0$ and $Z_n=(tx+tux^2)W_{n-1}(tx^2,tux^4)$ for $n\ge1$. Both errors are divisible by $tx^{n+2}$. Replacing $t$ by $tx^2$ in the preceding step raises the precision further. Induction gives agreement of the respective numerators and denominators modulo $x^{n+1}$.

Each extra level of the first fraction contributes a further factor of $x$ to the change. Its degree-$d$ coefficient therefore stabilizes at depth $d$. Both denominators have constant term $1$, so taking quotients preserves precision. The original one-variable identity is $t=u=1$.

## Verification

Extract the project and run lake update. Then run lake build. TwinFractions.cross proves divisibility after cross multiplication over a commutative ring. TwinFractions.bala verifies coefficient equality over any field, even when the two parameters are themselves formal series.

## Source and scope

Ilya Gutkovskiy · 2019-06-21 · Peter Bala · 2020-12-18 · [OEIS A308745](https://oeis.org/A308745) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A308/A308745.seq). This covers the continued fraction and its two-parameter extension in the entry. The result concerns formal series. No analytic convergence domain is asserted. This note has not been peer reviewed and makes no claim of priority.
