# Erase one color and halve the period

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

How long can a cycle last when a colored deck repeats one move? We prove both of Pontus von Brömssen’s conjectures about the periods and the maximum, and determine the fewest cards needed for each period.

## Which periods occur?

The top is on the left and cards of one color are identical. Remove the top card, find the last remaining card of its color, skip one further card and insert it. If the old bottom card matches, insert at the bottom. With no other match move the card down just one place. A lone card stays put.

The colors and deck size are fixed, so every trajectory eventually cycles. The period is the least positive return time on that cycle. For $n\ge1$ the full list of possible periods is

$$1,\qquad 2\ \ (n\ge2),\qquad 2^k\ \ (k\ge2,\ n\ge2k+1).$$

The maximum is therefore 2 when $n=2$, and otherwise

$$M(n)=2^{\lfloor(n-1)/2\rfloor}.$$

## A pattern that cannot be created

Call three consecutive cards $A,A,B$ with $A\ne B$ a bad triple. Removing the first card cannot increase the count. Neither can inserting it again.

If the inserted card were first or second in a new bad triple, it would need an identical neighbor. It comes after the last match with one card in between, except when appended beside a matching bottom card, where there is no third card. If it were third, one of the two cards just before it would match it, since the rule skips only one. With no match it has at most one predecessor.

The count must be constant on a cycle. A bad triple can never be at the very front, because the next move would remove it.

## Which color returns every other turn?

Consider a cycle of period greater than 1. Among all colors and all states on the cycle, let $r$ be the smallest position of the last card of a color, counting from 1. There are at least two colors, so $r<n$. Start the cycle when some color $X$ has its last card at $r$.

Each move rotates a prefix of at least $r+1$ cards one place to the left. The first $r+1$ cards therefore give the next $r+1$ top colors. The top card must now be $X$, since otherwise the last $X$ would move up to $r-1$.

The second card cannot be $X$ as well. Otherwise the third must also be $X$, since a bad triple cannot start at the top. Removing the first would still leave two copies at the front, forcing the top color to stay fixed forever. Yet card $r+1$ has a different color.

After moving $X$, its last position becomes $r+1$. A different color takes the next turn and shifts that position back to $r$. The argument repeats. Thus $X$ takes precisely every other turn and the period is even. On each of its turns its positions are exactly $1,3,\ldots,r$.

## The same rule on a smaller deck

Suppose the period exceeds 2. Let $Y$ be the top color just after a turn by $X$. If the last $Y$ were at $r$, it too would return every other turn. The first $r+1$ cards would alternate between these colors. Each move would rotate exactly this prefix, leaving the suffix untouched and returning in two moves. Hence the last $Y$ lies beyond $r$. Position $r+1$ holds $X$, so the last $Y$ is deeper than every $X$.

Delete every $X$. A turn by $X$ has no effect on the remaining order. The turn by $Y$ is preserved exactly because the last $Y$ and all cards below it survive. Two original moves become one move on the smaller deck.

At each even time the positions of $X$ are known, so the original deck is uniquely recoverable. Any earlier return of the reduced deck would give an earlier return of the original one. The least period is exactly halved. Moreover, every color that takes a turn in the smaller deck has at least two copies, since its last card lay beyond all the copies of $X$.

## Counting the necessary cards

Repeated halving reaches period 2, so every nontrivial period is a power of two. If every color taking a turn occurs at least twice, period 2 needs at least four cards, and each deletion removes at least two. By induction such decks require at least $2k+2$ cards for period $2^k$, where $k\ge1$.

For a general deck only the first deletion might remove just one card. Thus at least $1+2(k-1)+2=2k+1$ cards are necessary when $k\ge2$.

## Building every period in reverse

Start with $A,B,A,B$, followed by any number of cards in other colors. The first four rotate with period 2. On every turn the top color has a copy in position three or later.

For any deck with this property write its current state as $a,b,L$, where the remaining list $L$ contains an $a$. Insert a fresh color $X$ in positions one and three. Two moves give

$$X,a,X,b,L\ \longrightarrow\ a,X,b,X,L\ \longrightarrow\ X,b,X,P_a(L).$$

Here $P_a(L)$ inserts the removed $a$ into $L$ by the original rule. Erasing $X$ gives the original one-step transition. The new deck retains the stated property. Odd steps never have $X$ on top, so the least period doubles. Finally add a fresh singleton at the top. It swaps with the second card. The former top card then passes it and reinserts as before, again simulating one old move in two.

For $2^k$ with $k\ge2$, insert $k-2$ fresh pairs and then a fresh singleton. This uses $4+2(k-2)+1=2k+1$ cards, with extra cards allowed in the original suffix. A monochromatic deck realizes period 1. Two different singleton colors at the front suffice for period 2.

## Verification

Extract the project and run lake update. Then run lake build. Theorem rule checks the move, eventual and unique_period account for transients, Anchor.halve proves exact halving, and spectrum and maximum classify the periods and their maximum.

## Source and scope

Pontus von Brömssen · 2023-02-04 · [OEIS A360360](https://oeis.org/A360360) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A360/A360360.seq). The two conjectures in [A360360](https://oeis.org/A360360) are counted as one classification problem. The maximum transient [A360361](https://oeis.org/A360361) and the longest time to a repeated configuration [A360362](https://oeis.org/A360362) are outside the scope of this result. This note has not been peer reviewed and makes no claim of priority.
