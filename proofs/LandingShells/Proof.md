# How many states are exactly n steps from landing?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

At each fixed velocity, the integer altitudes from which a landing is possible in a given time form an interval. Tracking the endpoints lets us count the starting states in the entire integer plane whose shortest landing time is exactly $n$.

## Velocity changes first

Let $v$ be upward velocity and $h$ altitude. Choose an integer acceleration $r$ and move from $(v,h)$ to $(v+r,h+v+r)$. The target is $(0,0)$, with negative altitudes allowed along the way. The original choices are $r=-1,0,1$.

More generally, allow $-a\le r\le b$ with nonnegative integers $a,b$ and $m=a+b>0$. We prove that the number of starts requiring exactly $n\ge1$ steps is

$$E_n=m+m^2\frac{n(n-1)}2.$$

At $m=2$ the formula gives $2(n^2-n+1)$, the full-plane count [A051890](https://oeis.org/A051890) proposed by Rémy Sigrist in a comment on A361070. The sequence A361070 itself counts only the nonnegative quadrant.

## Working back from the target

Write $D_c(n)=cn(n-1)/2$. For a route of length $n$, use coordinates

$$x=an-v,\qquad z=h+D_a(n).$$

Start at $(0,0)$ with zero steps. Given an $n$-step route with coordinates $(t,y)$, prepend a move. The coordinates become $(t+r+a,y+t)$. This change of coordinates is reversible. For prescribed new $x$, the possible previous totals $t$ lie in

$$\max(0,x-m)\le t\le\min(x,mn).$$

Let column $t$ at step $n$ be the integer interval $[L_n(t),U_n(t)]$. Prepending a step shifts it up by $t$. If these intervals leave no gaps, their lower and upper extremes come from the smallest and largest $t$ respectively.

## Adjacent columns leave no gaps

First define $L,U$ by the endpoint recursions. Start with $L_0=U_0=0$ and put $s=\max(0,x-m)$.

$$L_{n+1}(x)=L_n(s)+s,\qquad U_{n+1}(x)=U_n(x)+\min(x,mn).$$

Both functions are nondecreasing, and $U_n$ is constant from $mn$ onward. This explains the argument $x$ in the first term of the second formula. The inequality $L_n\le U_n$ on the valid range follows by induction using $s\le\min(x,mn)$.

The key inequality is $L_n(t+1)\le U_n(t)$ for $0\le t<mn$. Go back one level in the recursions and use $\max(0,t+1-m)\le\min(t,m(n-1))$. Adjacent shifted columns therefore satisfy

$$L_n(t+1)+t+1\le U_n(t)+t+1.$$

The next interval starts at most one integer above the preceding endpoint. For any integer between the extremes, take the first interval whose upper endpoint reaches it. This proves that every integer in the claimed interval is attainable.

## Only boundary terms survive

Let $B_n$ count states that can land within $n$ steps. Waiting at the origin identifies this set with the states admitting a route of length $n$. Each column contributes $U_n-L_n+1$.

For $B_{n+1}$ the upper endpoints use $U_n(t)+t$ once for $0\le t\le mn$ and repeat the last value $m$ more times. The lower endpoints use $L_n(t)+t$ once and repeat the initial zero $m$ more times. The terms $t$ cancel. The last upper value is $U_n(mn)+mn=D_m(n+1)$ and there are $m$ additional columns. Thus

$$B_{n+1}-B_n=m+mD_m(n+1),\qquad B_n=1+mn+m^2\frac{n^3-n}{6}.$$

The difference counts states whose minimum time is exactly $n+1$. Only the width $m$ of the acceleration interval enters the count.

## The rightmost column in the quadrant

Return to $a=b=1$ and put $Q(t)=\lfloor t^2/4\rfloor$. The endpoint formula gives $U_{t+1}(x+2)=U_t(x)+2t$. Thus $U_t(t)-D_1(t)$ and $Q(t)$ agree at 0 and 1 and both increase by $t+1$ when advancing two steps.

Hold $x=t$ fixed for another $v$ steps. The upper endpoint increases by $t$ each time. The lower bound $L_n(n)\le D_1(n)$ follows by induction. Hence for $v,h\ge0$, landing within $n$ steps is equivalent to

$$n=v+t,\quad t\ge0,\qquad h+\frac{v(v-1)}2\le Q(t).$$

Thus $h\le Q(n)$. For $n\ge2$, the state $(0,Q(n))$ needs exactly $n$ steps since $Q(n)>Q(n-1)$. At one step take $(1,0)$. This proves the other observation in A361070, identifying the largest column index as [A002620](https://oeis.org/A002620).

## Verification

Extract the project and run lake update. Then run lake build. Theorem strips proves there are no gaps, mem_shell identifies minimum time, and shell_card and ball_size give the counts. Theorems sigrist and largest address the two observations. Parameter n in shell denotes distance n+1.

## Source and scope

Rémy Sigrist · 2023-03-01 · [OEIS A361070](https://oeis.org/A361070) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A361/A361070.seq). The model comes from [A360923](https://oeis.org/A360923). For minimum time and feasible trajectory lengths at unit acceleration, see [Casteigts, Raffinot and Schoeters](https://arxiv.org/abs/2006.03666) and [Casteigts, De Francesco and Leone](https://arxiv.org/abs/2602.21964). We count A361070 as one problem. This note has not been peer reviewed and makes no claim of priority.
