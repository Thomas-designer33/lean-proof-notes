# Why the rotation recurrence misses by four

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

The proposed three-row law in A213249 fails at its first stated width. Counting translations and rotations separately shows that the discrepancy is exactly four at every width n≥7.

## Three entries from the table

Walk along grid edges in three rows and n columns without repeating vertices or creating adjacencies between nonconsecutive vertices. No step can be added at the terminal. Paths are directed. Two paths represent one shape if translation and rotation superimpose their ordered vertices. There is no extra identification by reflection or reversal. Let Sₙ count the shapes.

The table gives S₃=16, S₆=398 and S₇=880. The left side is 68 while the proposed right side is 72. Replacing 11 by 10 corrects the law throughout its range.

$$880-2\cdot398-16=68,\qquad 4(7+11)=72.$$

## Keep the rightmost placement for each orientation

Let Tₙ be half the total number of directed paths and Bₙ half the number ending on either end column. Let Uₙ consist of ordered shapes up to translation alone. If a terminal is extreme in a coordinate direction, it has to touch the corresponding wall. Otherwise another step outward would create neither a repetition nor a chord.

No two vertical placements are possible. If a path could move up, it originally occupied only the lower two rows. A terminal in the middle could step upward before translation. A terminal on the bottom could step downward after translation. Both contradict completeness.

Placements with another copy farther right are exactly the paths on the first n−1 columns with an interior terminal column. Each remains complete in place and shifted one step right. Conversely, a placement with another copy farther right avoids the last column. Its terminal cannot be on the original left side or the narrower strip's right side. Keeping the rightmost copy gives

$$|U_n|=2T_n-2T_{n-1}+2B_{n-1}.$$

## The quarter-turn intersection

A half-turn preserves Uₙ. Write ρ for a quarter-turn. If a shape fits three rows in both orientations, it spans at most three columns. Cropping to a three-column window inside the original board preserves completeness. Conversely, a complete path in a three-by-three square fits a wider strip by keeping it against the right side when its terminal is on the right, and against the left side otherwise.

$$U_n\cap\rho U_n=U_3,\qquad |U_3|=64.$$

Each rotation class has exactly four orientations, distinguished by the first step. Inclusion-exclusion divides the overlap of 64 by four, accounting for the constant 16.

$$4S_n=2|U_n|-64,\qquad S_n=T_n-T_{n-1}+B_{n-1}-16\quad(n\ge3).$$

## Weighting terminal vertices

Use the column recurrence from the [three-row path proof](https://power-series-lean-notes.sparseridge256.chatgpt.site/ThreeRowPaths-en.html). Vector A counts all terminals and vector J counts only those on an end column. Their first six entries record an outer arrival without or with a return, a middle arrival with two or one exits, and a forced forward move with the opposite rail free or blocked. The final entry R describes the position after passing the starting column on a return.

$$A_0=(1,1,2,1,1,1,1),\qquad J_0=(1,0,2,1,1,1,1).$$

A straight step extends the return corridor. A forced stop inside the strip counts once for A and zero times for J. Their update differs only in ε, equal to 1 for A and 0 for J. Write W=G+H+D.

$$(F,G,M,H,P,D,R)\longmapsto(W,W+\varepsilon,M+2P,M+P,G,F,F+H).$$

Let the starting column have a≥0 columns to its left and b≥1 to its right. Over the entire board, paths going right at their first horizontal step account for half by symmetry. Put C₀=1 and Cⱼ₊₁=Rⱼ. From an outer start there are b possible turning positions. For A a single stop on return is included in the base count. For J an internal stop contributes zero. The rightward contribution is therefore

$$2F_b+M_b+2b(C_a-\varepsilon).$$

## Eliminating the column counts

Sum over a+b=n−1 and take a first difference. The return sum telescopes by Rⱼ₊₁=Fⱼ+Hⱼ. For A and J respectively,

$$\sum_{a=0}^{k+1}(C_a-1)=G_k+D_k-2k-2,\qquad \sum_{a=0}^{k+1}C_a=G_k+D_k+1.$$

Define two linear forms. Substitute the column updates in the differences and use induction from B₂=10 for the second equation.

$$p=2F+6G+3M+2H+4P+4D,\qquad q=-F+6G+4M+3H+7P+D.$$

$$T_{k+3}-T_{k+2}=p(A_k)-4k-2,\qquad B_{k+2}=q(J_k)+2k-8.$$

Thus Sₖ₊₃=p(Aₖ)+q(Jₖ)−2k−26. Apply the operator L below. Four substitutions of the column update leave a combined residual of 12 from p and q. The cancellation uses that the values of G−F in the two vectors always differ by one, while P and D are the preceding G and F. The initial vectors satisfy the same residual identity.

$$(Lv)_k=v_{k+4}-2v_{k+3}-v_k,\qquad L(-2k-26)=4k+56.$$

Setting n=k+7 gives the corrected recurrence.

$$S_n-2S_{n-1}-S_{n-4}=4(n+10)\qquad(n\ge7).$$

## Verification

Extract the project and run lake update. Then run lake build. Theorems marked_edges, mark_sum and edge_form count terminals on end columns. Theorem translation_count removes translations. Theorems overlap and four_headings justify rotation counting. A213249_three and A213249_refuted establish the corrected law and disprove the printed one throughout its range.

## Source and scope

Christopher Hunt Gribble · 2012-06-07 · [OEIS A213249](https://oeis.org/A213249) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A213/A213249.seq). We use [Gribble's convention for directed paths and rotated shapes](https://oeis.org/wiki/Complete_non-self-adjacent_paths). Only the three-row conjecture in A213249 is addressed. The correction is consistent with the table. The bundled ThreeRowPaths module supplies the directed path counts. This note has not been peer reviewed and makes no claim of priority.
