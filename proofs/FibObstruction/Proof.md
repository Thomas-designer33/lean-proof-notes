# A three-square obstruction for Fibonacci numbers

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Robert Israel observed that at indices $(84+96k)4^j$, dividing the Fibonacci number by $4^{j+2}$ gives an integer congruent to seven modulo eight. Doubling the index while tracking the next term gives a formula for all multiples of twelve.

## Advance by twelve

The Fibonacci addition formula gives

$$F_{n+12}=89F_n+144F_{n+1},\qquad F_{n+13}=144F_n+233F_{n+1}.$$

Induction from $(0,1)$ gives $F_{12m}=16(m+8a)$ and $F_{12m+1}=1+8b$ for integers $a,b$. In the first equation after division by 16, both 89 and 9 are one modulo eight, so each twelve-step advance increases the quotient by one modulo eight.

## Remove a factor of two on doubling

Whenever $12\mid n$, we have $2F_{n+1}-F_n=2(1+8c)$. In $F_{2n}=F_n(2F_{n+1}-F_n)$ the new factor is one modulo eight after removing a two. Hence for all $m,h\ge0$ there is an integer $u$ with

$$F_{12m\cdot2^h}=16\cdot2^h(m+8u).$$

Set $m=7+8k,h=2j$ to get the proposed formula

$$F_{(84+96k)4^j}=4^{j+2}(7+8v).$$

## Three squares cannot suffice

If four divides a sum of three squares, all three bases are even. After removing the fours, a sum congruent to seven modulo eight would be three modulo four, forcing all three bases odd. But each odd square is one modulo eight, giving three instead of seven. The same twelve-step relation also gives $F_{10+12k}\equiv7\pmod8$.

## Verification

Extract the project and run lake update. Then run lake build. FibObstruction.lift proves the general congruence, israel specializes it, notThree proves the obstruction directly, and scaled and unscaled cover the two index families.

## Source and scope

Altug Alkan · 2016-01-14 · [OEIS A267424](https://oeis.org/A267424) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A267/A267424.seq). See the 2016 observation in [A267424](https://oeis.org/A267424#COMMENTS). The earlier [Problem B-226](https://www.fq.math.ca/Scanned/11-1/elementary11-1.pdf#page=2) asks for the smallest example. This note proves two sufficient conditions and does not classify all indices. This note has not been peer reviewed and makes no claim of priority.
