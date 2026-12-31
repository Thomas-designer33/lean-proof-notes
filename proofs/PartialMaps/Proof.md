# Why differences count partial maps

**James Junhao Zhang** · Project initiator and publisher

Proof development and Lean 4 formalization by OpenAI Codex.

Draw a partial map as arrows. Inclusion–exclusion removes labels where no arrow starts or ends. Its alternating signs turn out to be exactly those of a forward difference.

## One extra value for a missing arrow

Geoffrey Critzer suggested that the order $n$ forward difference of $x^{x-1}$ at $x=1$ counts partial endomaps on $n$ labels whose domain and image together cover the labels. Loops are allowed, and so is membership in both sets.

On $j$ labels each input has $j$ possible targets and the extra option of sending no arrow. The unrestricted count $(j+1)^j$ is the original sequence shifted by one.

## Delete inputs and outputs together

Require every point of a chosen set $S$ to be isolated. Deleting them leaves an arbitrary partial map on the complement. To invert the deletion, restore them without assigning any outgoing arrow. The complement may still contain other isolated points.

Group the inclusion–exclusion sum by the number $j$ of remaining labels. Maps with isolated labels have net weight zero. Each covering map contributes once.

$$\#\{f\mid \operatorname{dom} f\cup\operatorname{im} f=[n]\}=\sum_{j=0}^{n}(-1)^{n-j}\binom nj (j+1)^j=\left.\Delta^n x^{x-1}\right|_{x=1}.$$

## Verification

Extract the project and run lake update. Then run lake build. PartialMaps.deletion verifies the deletion bijection. The right side of firstColumn is the iterated forward difference itself.

## Source and scope

Harri Aaltonen · 2024-10-31 / Geoffrey Critzer · 2024-11-06 · [OEIS A377535](https://oeis.org/A377535) · [OEIS Foundation snapshot](https://github.com/oeis/oeisdata/blob/4f8efae55eb242bd19daf23c3c935f98e3160dcd/seq/A377/A377535.seq). The related triangle [A377763](https://oeis.org/A377763) refines the count by the number of isolated labels. This proof treats zero isolated labels, including the empty ground set. This note has not been peer reviewed and makes no claim of priority.
