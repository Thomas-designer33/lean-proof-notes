# Can a shortest route go underground?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

If one landing route stays at nonnegative altitude, every shortest route does. The proof replaces the first move that leaves too little braking distance. We also identify the only neighboring pair in the time table differing by more than three steps.

## The unrestricted model

In A360923 the velocity $v$ is positive upward and the altitude is $h$. At each step change velocity by $-1,0$ or $1$, then add the new velocity to the altitude. The goal is to have both quantities zero. The unrestricted model permits negative altitude. A safe route requires $h\ge0$ throughout.

Put $B_s=s(s-1)/2$ for nonnegative $s$. At downward speed $s$, even maximum braking loses $(s-1)+(s-2)+\cdots+1=B_s$ units of altitude. A necessary condition for safe landing is therefore

$$h\ge B_{\max(0,-v)}.$$

The condition is sufficient as well. Brake to rest, leaving a nonnegative altitude whether the initial motion is downward or upward. From rest, descend any positive integer height at velocity $-1$, then stop. At zero height no move is needed.

## One coasting step absorbs the surplus

Suppose a shortest route begins in an admissible state but first violates the condition at some move. Write $(v,h)$ for the state just before that move. Its new velocity must be negative, say $-k$. Then

$$h-k<B_k,\qquad h<B_{k+1}.$$

Even maximum braking for the next $k$ steps would leave the altitude negative. A shorter successful route could wait at the target until step $k$, so the remaining route must be longer than $k$ steps.

Choose instead the new velocity $-s$, where $s$ is the largest nonnegative integer with $B_{s+1}\le h$. Then $s<k$ and

$$h=B_{s+1}+i,\qquad 0\le i\le s.$$

The move is legal. The original move gives $-s>-k\ge v-1$. Admissibility of the old state gives $B_{\max(0,-v)}\le h<B_{s+2}$, hence $-s\le v+1$.

After the move, the altitude is $B_s+i$. Braking consumes $B_s$. Hold downward speed $i$ for one extra step to spend exactly the surplus, waiting at the target if $i=0$. The new suffix takes only $s+1\le k$ steps, contradicting optimality.

## Minimum times in both directions

Write $Q(t)=\lfloor t^2/4\rfloor$. The minimum time from rest at height $x$ is the least nonnegative integer $t$ with $Q(t)\ge x$. Since squares are 0 or 1 modulo 4 we can write

$$F(0)=0,\qquad F(x)=1+\lfloor\sqrt{4x-3}\rfloor\quad(x>0).$$

Using the [landing intervals](https://power-series-lean-notes.sparseridge256.chatgpt.site/LandingShells-en.html), for upward initial velocity $v\ge0$ and $h\ge0$ we recover Sloane’s formula

$$T(v,h)=v+F(h+B_v).$$

At initial velocity $-s$ and height $h\ge B_s$ the corresponding minimum time is

$$T(-s,h)=F(h+B_{s+1})-s.$$

To see the second identity, take $n\ge s$ and use the normalized coordinates $x=n+s,z=h+B_n$. The lower endpoint satisfies $L_n(n+s)\le B_n+B_s$ by induction decreasing both $n$ and $s$ by one. The upper endpoint satisfies

$$U_n(n+s)+B_{s+1}=B_n+Q(n+s).$$

Indeed, holding $x=n+s$ fixed for another $s$ steps increases the upper endpoint by $n+s$ at each step and reaches the central column. Landing within $n$ steps therefore requires and suffices that $Q(n+s)\ge h+B_{s+1}$. The right side is at least $s^2$, which already forces $n\ge s$.

## The only exceptional neighbors

Within the nonnegative quadrant, take a neighbor $(w,j)$, so $w\le v+1,j\le h+1$. Let $t=F(h+B_v)$. If the time increases by more than 3, the rest-time term of the neighbor exceeds $t+2$, giving

$$h+B_v+v+1\ge j+B_w>Q(t+2)=Q(t)+t+1\ge h+B_v+t+1.$$

Hence $t<v$. For $v\ge2$ this contradicts $Q(v-1)<B_v$. Thus $v=1$ and $t=h=0$. The strict inequality forces $w=2,j=1$. The two times are 1 and 5. Reversing the pair handles decreases.

This disproves the proposed uniform bound of 3 and confirms that M. F. Hasler’s exceptional pair is unique. Along altitude zero, every difference after the first is 2 or 3. The code rederives this known consequence.

## Verification

Extract the project and run lake update. Then run lake build. The project includes LandingShells. Theorem possible characterizes safe feasibility, optimal proves safety of every shortest route under that condition, descending gives the downward formula, and hasler isolates the exception.

## Source and scope

Allan C. Wechsler · 2023-02-25 · [OEIS A360923](https://oeis.org/A360923) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A360/A360923.seq). Allan C. Wechsler submitted the entry. N. J. A. Sloane proposed the neighbor bound and the quadrant formula. M. F. Hasler noted the exception on February 27, 2023. See the earlier [Lean proof of Conjecture 2 for A360923](https://github.com/lefttosolve2/open-math-agents/blob/0983524039a8cbfa631e0bbdf8036bb1fbe3bb36/proofs/oeis-a360923.lean) and [3e3dev’s solution for A360925](https://lefttosolve.com/p/oeis-a360925). Safety and the exception classification are counted together. The known formulas and the zero-altitude differences receive no separate count. This note has not been peer reviewed and makes no claim of priority.
