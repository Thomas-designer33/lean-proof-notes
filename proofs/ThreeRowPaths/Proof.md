# When a path turns back on a three-row grid

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

An induced path that turns back in a three-row strip must follow a straight corridor. That observation proves the three-row recurrence of A213106. It holds from width 9 onward and misses by two at width 8.

## What survives a turn

Consider directed paths along the edges of a grid with three rows and n columns of vertices. There are no repeated vertices and no edges between nonconsecutive vertices. Only the terminal end must be blocked. Write Tₙ for half their total number. Gribble proposed

$$T_n-3T_{n-1}+2T_{n-2}-T_{n-4}+T_{n-5}=8(n-4)\qquad(n\ge9).$$

After arriving horizontally on an outer row, a path can turn back only by crossing the middle to the opposite row. A shorter turn would repeat a vertex or create a chord. Traversing the column cuts off the region ahead. All we need from the region behind is a number c, the count of continuations through the opposite row. A closed return gives c=0.

Going one column farther on the same rail extends a possible return by a forced step. The middle row is blocked by the outgoing path. If there were continuations behind, their count is unchanged. Otherwise the path can stop here. The new return count is max(1,c).

## Counting by the next column

With j fresh columns ahead, let Oⱼ(c) count arrivals on an outer row with a free crossing of the current column. Set Fⱼ=Oⱼ(0) and Gⱼ=Oⱼ(1). Use M and H for middle arrivals with two or one vertical exits. For outer arrivals with the middle blocked, use P if the opposite row is free and D if it too is blocked. In these last two situations the rear is closed.

At the last column O₀(c)=max(1,c). With another column available, the path may continue straight, advance after one vertical step, advance after two, or turn back. Thus

$$O_{j+1}(c)=O_j(\max(1,c))+H_j+D_j+c.$$

Consequently Oⱼ(c)=Gⱼ+(j+1)(c−1) for c≥1. The other relations depend on which rows were visited before leaving the column. For example, turning from the middle to an outside row before moving forward blocks the next middle vertex but leaves the opposite rail free, giving P.

$$(F_0,G_0,M_0,H_0,P_0,D_0)=(1,1,2,1,1,1).$$

$$F_{j+1}=G_j+H_j+D_j,\qquad G_{j+1}=F_{j+1}+1.$$

$$M_{j+1}=M_j+2P_j,\qquad H_{j+1}=M_j+P_j.$$

$$P_{j+1}=G_j,\qquad D_{j+1}=F_j.$$

## Joining the two sides of the start

Fix a starting column with a columns on its left and b on its right. Every complete path has a first horizontal step for n≥2. Over all starting columns reflection exchanges the two directions. Counting only the rightward group accounts for division by two.

When a path starts straight along an outer row and returns past the starting column, the vertex facing the original start in the next column is blocked. It can advance straight or move to the middle before advancing. Denote this count by R and the return count at the starting column by C.

$$R_0=C_0=1,\qquad R_{j+1}=F_j+H_j,\qquad C_{a+1}=R_a.$$

For b≥1 the two outer starts contribute O(b−1,Cₐ)+H(b−1)+D(b−1) each, and a middle start contributes M(b). This gives the following total for that column, with zero contribution when b=0.

$$B(a,b)=2F_b+M_b+2b(C_a-1),\qquad T_n=\sum_{a+b=n-1}B(a,b).$$

## Why the threshold is nine

Separate the terms depending on b alone from the weighted terms. Taking one difference raises each old weight b by one. Write Δᵢ=Tᵢ₊₁−Tᵢ.

$$\Delta_i=2F_i+M_i+2\sum_{a=0}^{i-1}(C_a-1).$$

Since Rⱼ₊₂=Fⱼ₊₂−Fⱼ−1, the sum telescopes. For i≥3 this yields

$$\Delta_i=2F_i+M_i+2F_{i-2}+2F_{i-3}-4i+6.$$

Define L as below. Substitution of the column recurrences and collection of terms give LF=2 and LM=0 at j≥1. At j=0 we have G₀=F₀, giving (LF)₀=1.

$$(LX)_j=X_{j+4}-2X_{j+3}-X_j.$$

Hence (LΔ)ᵢ=8(i+1) for i≥4. Taking n=i+5 gives the proposed recurrence. At i=3 the term 2Fᵢ₋₃ lowers the result by two, giving 30 on the left against 32 on the right.

## Verification

Extract the project and run lake update. Then run lake build. Theorem plays_iff checks induced paths and terminal blocking. Theorems port_shift and port_turn handle returns, exits gives the column induction, start_port handles the far side of the start and total justifies halving. Theorems telescope, A213106_three and sharp give the recurrence and sharp threshold.

## Source and scope

Christopher Hunt Gribble · 2012-06-05 · [OEIS A213106](https://oeis.org/A213106) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213106.seq). The convention for directions follows [Gribble's definition](https://oeis.org/wiki/Complete_non-self-adjacent_paths). This note addresses the three-row conjecture in A213106. The [starting-vertex note](https://power-series-lean-notes.sparseridge256.chatgpt.site/LadderEndpoints-en.html) covers two rows. No claim is made for taller strips. This note has not been peer reviewed and makes no claim of priority.
