# When does zero need its own state?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Start with $a_0=1$. At each step take the least larger integer not forbidden by $p a_i+q a_{i+1}$ from two terms already chosen. For arbitrary positive integers $p,q$, how many states are needed to recognize membership while reading digits in base $s=p+q$ from left to right?

## Read two neighboring positions

$$M(p,q)=\begin{cases}3& p=q,\\4& p\ne q.\end{cases}$$

Leading zeros are allowed and the empty word denotes zero. Let $\chi$ indicate membership, with $\chi(0)=0$. Consecutive forbidden values differ by at least $s\ge2$. Conversely, each omitted positive integer was already forbidden when the greedy rule passed it. Hence holes are isolated, and $\chi(n)\chi(n+1)$ can be only $11,10,01$.

At a selected $x$, the pair $11$ forbids $sx+q$. A pair $10$ makes $x+2$ the next selected integer, forbidding $sx+2q$.

## Across a carry

For $0\le t\le s$, a positive $sn+t$ is missing exactly when one of these rows applies.

$$\begin{array}{c|c}t&\chi(n)\chi(n+1)\\ \hline q&11\\2q&10\\2q-s&01\quad(n>0)\end{array}$$

The first two rows use $x=n$. The last uses $x=n-1$, since every positive hole $n$ has a selected predecessor. Each offset lies strictly between $0$ and $2s$, so there are no other sources.

On reading a digit $d$, apply the rule at $t=d,d+1$ to produce the new pair. This includes $d=s-1$. When $p=q$, the last row has offset zero, so extending it to $n=0$ accounts for the missing integer zero exactly. Otherwise mark the origin separately and declare a hole at $n=t=0$. This gives the upper bound.

## One digit separates the states

Let $b=p+2q$ be the first positive hole. The prefixes $1,b-1,b$ reach the three ordinary states, and zero reaches the initial state. Current output separates $01$ from $11$ and $10$. Appending the digit $q$ distinguishes $11$ from $10$.

It remains to compare zero with a positive hole. If $p>q$, append $0$. Zero remains missing, while the positive hole becomes selected. If $p<q$, append $q-p$ and the outputs reverse. Thus no two required states can be merged.

## Verification

Extract the project and run lake update. Then run lake build. Neighbors.minimum_states proves the exact minimum for the greedy construction. Neighbors.exact_size turns single-digit separation into a lower bound against every finite machine. The project includes its dependency MixedScales.lean.

## Source and scope

Hoang Xuan Thanh, [Volume II](https://doi.org/10.5281/zenodo.25557017). Observation (d) in Chapter 3, Single forms, reports the pattern for $1\le p,q\le8$. This establishes it for all positive coefficients, answering the adjacent family $d=1$ within Chapter 12, question 3. The theorem does not address the other lags or longer forms. This note has not been peer reviewed and makes no claim of priority.
