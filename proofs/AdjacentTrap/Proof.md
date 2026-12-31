# When do adjacent lags become periodic?

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

One term decides whether the greedy sequence ever settles into a repeating pattern. The key is to pull a translation of the tail back to the first term.

## The question and the answer

Start at $a_0=1$. Choose the smallest integer above the last choice that avoids both $a_i+a_{i+d}$ and $a_i+a_{i+d+1}$ for all available pairs, where $d\ge 1$. Color each positive integer according to whether it is selected or skipped. A trap means that the coloring becomes periodic from some point on.

Put $p=2d+1$. Then

$$\text{eventual periodicity}\quad\Longleftrightarrow\quad a_p=2p+1\quad\Longleftrightarrow\quad d+1=2^e.$$

When this happens, the colors repeat from $1$ with least period $2p$. The book uses one-based indices, so our test uses its term number $2d+2$.

## Why the differences come in pairs

Every forbidden sum is larger than its two summands, so both are available by the time that sum could be selected. Every skipped integer must in turn be forbidden. The two lists of sums interlace strictly. In increasing order the holes are therefore

$$h_{2i}=a_i+a_{i+d},\qquad h_{2i+1}=a_i+a_{i+d+1}.$$

Shift the index by $p$ and a summand cancels. This gives the key identity

$$h_{j+p}-h_j=a_{\lfloor j/2\rfloor+p}-a_{\lfloor j/2\rfloor}.$$

In particular the left side has the same value at $2i$ and $2i+1$.

## Every tail period forces the same translation

Suppose a period $M$ of the tail contains $r$ selected integers and $s$ holes. Moving $r$ steps in the selected list or $s$ in the hole list increases the value by $M$. The formulas for holes also give $h_{j+2r}=h_j+2M$. Strict increase forces $2s=2r$, hence $M=2r$.

If $r=2t$, compare $h_{2i+2}-h_{2i+1}=a_{i+1}-a_i$ with the same difference $2t$ holes later. It follows that $a_{i+t}-a_i$ is constant on the tail. Two such steps add $4t$, so each adds $2t$. Repeated halving produces a translation with odd step $r$.

Now the tail of $h_{j+p}-h_j$ has odd period $r$ and equal values on each even-odd pair. Translating these pairs by an odd number gives equality on all the intervening pairs as well. Thus $a_{i+p}-a_i$ is eventually constant. Evaluating $a_{i+rp}-a_i$ in steps of $r$ and in steps of $p$ shows that the constant is $2p$.

## Returning to the first term

Exactly $a_i-i-1$ holes lie below $a_i$. The symmetric formula counts selected integers below a hole. These two counts transfer translations between the lists.

If $a_{i+p}=a_i+2p$ holds for all $i\ge n+1$, the holes beyond $a_{n+1}$ satisfy $h_{j+p}=h_j+2p$. Take $j=2n+1$, since $h_{2n+1}>a_{n+1}$. The key identity extends the translation to $i=n$. Descending to zero gives $a_p=a_0+2p$.

Conversely, suppose $a_p=2p+1$ and the selected list translates through index $n$. The identity translates the holes through index $2n+1$. This suffices to determine the next selected term, since $a_{n+1}<h_{2n+1}$. Indeed the first period contains $p$ holes, and the count of selected integers below each translated hole increases by $p$. Hence the count of holes before the translated term also increases by $p$. Induction gives the translation everywhere.

## Intervals that double in length

The first $d+1$ terms are $1$ through $d+1$. For each power of two $P\le d+1$ we have

$$a_{d+P+u}=d+3P+u,\qquad 0\le u<P.$$

Starting at $P=1$, suppose the preceding block ends at $a_{d+P-1}=d+2P-1$. Then $h_{2P-2}=d+3P-1$ has exactly $d+P$ selected integers below it. The next hole is $P+a_{d+P}$, so the $P$ integers immediately following $h_{2P-2}$ are selected. The last one supplies the hypothesis for $2P$.

Choose $P\le d+1<2P$. Taking $u=d+1-P$ yields $a_p=2d+1+2P$. This equals $2p+1$ precisely when $P=d+1$.

## Residue recursion and minimality

When $d+1=2^e$, use representatives $1$ through $2p$. Begin with $B_0=\{1,\ldots,d+1\}$ and append one interval per step.

$$B_{k+1}=B_k\cup [d+3\cdot2^k,\ d+4\cdot2^k-1]_{\mathbb Z},\qquad 0\le k<e.$$

The result $B_e$ has $d+1+(2^e-1)=p$ representatives. For $d=7$ start with $1$ through $8$, then add $10$, $13$ through $14$, and $19$ through $22$. The pattern repeats every $30$ places.

Finally a shorter tail period $2r$ would give $a_r=1+2r$ by translating back along the already established full periods. But the initial blocks give $a_r\le 2r$ for every $0<r<p$, a contradiction.

## Verification

Extract the project, run lake update in its directory and then use the build command below. Adjacent.adjacent_trap includes existence and uniqueness, the classification, term translation, the recursive residue formula and minimality among tail periods. Adjacent.Run.detect and Adjacent.Run.pure give the single-term test.

## Source and scope

The question is from Hoang Xuan Thanh, [Greedy sequences avoiding linear expressions, volume I, version 2.1](https://doi.org/10.5281/zenodo.25410610), chapter 2, open question 1. The book gives the alternating holes and observations of periodic patterns. The proof here treats all parameters. The largest gap in the nonperiodic case is a separate question. This note has not been peer reviewed and makes no claim of priority.
