# Why odd squares appear in the fraction

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

How does the derivative in the propagator equation produce $3^2,5^2,7^2,\ldots$? Substituting a finite fraction into the equation and tracking its error explains the entire sequence.

## Remove the constant term

Use the squared coupling as variable and write $\theta=x\,d/dx$. The equation in the entry is $A=1+2x\theta A+xA^2$. Set $A=1+xY$ to get

$$Y=1+4xY+2x\theta Y+x^2Y^2.$$

Replace $4,2,1$ by $a,u,b$. For a candidate $p/d$, clear the denominator with $d^2$. The left side minus the right becomes

$$R_{a,b}(p,d)=pd-d^2-axpd-ux(d\theta p-p\theta d)-bx^2p^2.$$

## One level changes two parameters

Set $c=b+ua$. The product rule gives

$$R_{a,b}(d,d-axd-cx^2p)=cx^2R_{a+2u,c}(p,d).$$

The left side wraps $p/d$ in $1/(1-ax-cx^2p/d)$. The right side gives the next parameters. Starting at $u=2,a_0=4,b_0=1$ gives

$$a_j=4(j+1),\qquad b_{j+1}-b_j=8(j+1),\qquad b_j=(2j+1)^2.$$

This yields the proposed fraction

$$A=1+\cfrac{x}{1-4x-\cfrac{3^2 x^2}{1-8x-\cfrac{5^2x^2}{1-12x-\cdots}}}.$$

## The first error term

Starting at $0/1$, wrap $h$ levels to get $P_h/D_h$. The initial residual is $-1$, so the final residual is exactly $-x^{2h}\prod_{k=1}^h(2k+1)^2$.

Put $E=dY-p$. Since $d(0)=1$, substituting the exact equation makes every term of $E+R_{a,b}$ a multiple of $xE$ or $x\theta E$. If $x^k$ divides $E$, both are divisible by $x^{k+1}$. Iteration and the initial factor $x$ give

$$A-\left(1+x\frac{P_h}{D_h}\right)\equiv x^{2h+1}\prod_{k=1}^h(2k+1)^2\pmod{x^{2h+2}}.$$

Each level determines exactly two more coefficients. This is a formal series statement.

## Verification

Extract the project and run lake update. Then run lake build. OddSquares.propagator constructs the solution by coefficient recursion. The declarations move, conjecture and firstMissed check the shift, accuracy and leading error.

## Source and scope

Peter Bala · 2011-03-07 · [OEIS A005411](https://oeis.org/A005411) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A005/A005411.seq). We start from [equation 3.53 of Cvitanović, Lautrup and Pearson](https://cns.gatech.edu/~predrag/papers/PRD18-78.pdf). [Stokes](https://doi.org/10.1017/S0004972700005219) studied continued fractions for Riccati equations. We check Bala's Jacobi fraction and its leading error. The physical derivation and asymptotics lie outside the scope. This note has not been peer reviewed and makes no claim of priority.
