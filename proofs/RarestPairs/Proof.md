# Two columns, one order of first appearances

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Append the rarest number and its multiplicity. The two columns look quite different, yet keeping only the first occurrence of each value gives the same permutation in both. After the initial one, the right column introduces every new value one pair earlier.

## Start with a tie

Following [A324078](https://oeis.org/A324078), start with a single one. Choose a number already present with the fewest occurrences, breaking ties by the smaller value. Append that number and its previous count as a pair. Both entries contribute to subsequent counts, even when equal.

$$(1,1),\ (1,3),\ (3,1),\ (3,2),\ (2,1),\ (2,2),\ (3,3),\ (2,4),\ldots$$

The right column introduces 3, which is selected on the left one pair later. The same happens with 2. We will prove that the order of first appearances in both columns is

$$1,3,2,\quad 4,6,5,\quad 7,9,8,\quad 10,12,11,\ldots$$

## A single threshold describes the counts

Index the blocks from t=0 and set m=3t+1 and r=t+1. At the start of block t, precisely the numbers from one through m are present. The new number m occurs once. A threshold r determines the counts of all older values.

$$c(x)=\begin{cases}m+2&1\le x<r,\\m+1&r\le x<m,\\1&x=m.\end{cases}$$

Initially m=r=1, so both ranges of older numbers are empty. A single round will increase m by three and r by one while restoring exactly this profile.

Write a run of pairs as

$$R(v,L)=(v,1),(v,2),\ldots,(v,L).$$

Suppose v occurs once, every other count in use exceeds L, all values from one through L−1 are present, and v≥L. The next L pairs form this run. Before pair i, the count of v is i and every competitor has a higher count. No new value enters through the right column before the last pair.

## One block moves the threshold

First write R(m,m). Now the counts from r to m are all m+2, and each smaller value has one more occurrence. The tie rule gives (r,m+2) next. The right column introduces m+2 and r joins the higher group.

The next two runs and the final two pairs are

$$R(m+2,m+1),\quad R(m+1,m+1),\quad (m+2,m+2),\quad (m+1,m+3).$$

The first run introduces m+1 at its last pair. After the second, the counts of m+2 and m+1 are m+2 and m+3 respectively. The older values have counts at least m+4. Thus m+2 receives two more occurrences and then m+1 introduces m+3. Now values one through r have count m+5, values r+1 through m+2 have count m+4, and m+3 occurs once. This is exactly the next initial state.

## Exact first appearances

There are 3m+5=9t+8 pairs in the block. With the first pair indexed by zero, block t starts at

$$B_t=\frac{t(9t+7)}{2}.$$

The first left-column occurrences of m, m+2 and m+1 have indices

$$B_t,\qquad B_t+m+1,\qquad B_t+2m+2.$$

Subtract one for the right column, except that the first one stays at zero. The times are strictly increasing in each column, and the triples cover all positive integers. Lean also verifies the original recurrence defining [A080782](https://oeis.org/A080782).

## Verification

Extract the project and run lake update. Then run lake build. Theorem counts checks the tally, cycle proves the block recurrence, and base_formula and first_pairs locate the first appearances. Theorems A324080 and A324081 verify the two columns.

## Source and scope

Joerg Arndt · 2019-02-15 · [OEIS A324080](https://oeis.org/A324080) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A324/A324080.seq). The right column is [A324081](https://oeis.org/A324081) from the same date. Both observations follow from the same count profile and count as one problem. Add one to each zero-based pair index to recover the pair number in the entries. This note has not been peer reviewed and makes no claim of priority.
