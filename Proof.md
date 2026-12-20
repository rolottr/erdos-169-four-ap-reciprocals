# A finite reciprocal sum for length four (Erdős Problem #169)

## Prior work and provenance

Erdős Problem #169 asks about the supremum $f(k)$ of $\sum_{n \in A} 1/n$ over sets $A \subseteq \mathbb{Z}_{\ge 1}$ containing no nonconstant $k$-term arithmetic progression, and in particular whether $\lim_{k \to \infty} f(k)/\log W(k) = \infty$ (where $W(k)$ is the two-colour van der Waerden number).

For $k = 4$, this construction builds directly on three prior results:

- **Base-55 Kempner construction (A. Walker, 2025):** A. Walker (*Integer Sets of Large Harmonic Sum Which Avoid Long Arithmetic Progressions*, `arXiv:2203.06045v2`, September 2025; building on A. Walker & A. Walker, `arXiv:1809.02430`) introduced the 21-digit base-55 alphabet
  $$D = \{0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47\}$$
  which is 4-AP-free modulo 55 and gives the base Kempner set $1 + K(D, 55)$ with harmonic sum $4.439753369\dots$ (further improved in September 2026 to a Lean-verified bound of $4.4397534742$).
- **Simultaneous multi-cone self-similar surgery (Shlok Bendkule / aiXiv, December 2026):** Applied 13 simultaneous self-similar cones on Walker's base-55 set (`l4rp7/formal-conjectures-proofs`, `erdos-169-f4-surgery`), establishing $f(4) \ge 4.441002127480 > 4.441$.
- **Carry-automaton finite augmentation (`toomasb/erdos-169-records`, December 2026):** Applied finite additions and deletions to Walker's base-55 Kempner set (commit `9d393393c4`), establishing $f(4) \ge 4.441075091460076244364487357080$. That finite edit set served as the starting point for greedy refinement to the 960 additions (`greedyA.txt`) and 1,231 deletions (`greedyB.txt`) certified here.

## Statement and scope

Let $D = \{0,1,2,4,5,9,10,11,14,16,17,18,21,24,30,37,39,41,42,45,47\}$. Let $K(n)$ consist of all integers with $n$ base-55 digits from $D$, with initial zero digits allowed (so $|K(96)| = 21^{96}$). Let $A$ be the set of **960** positive integers in `greedyA.txt` (all $\le 2{,}948{,}888$, disjoint from $1 + K(96)$) and let $B$ be the set of **1,231** positive integers in `greedyB.txt` (all $\le 4{,}121{,}086$, all belonging to $1 + K(4) \subseteq 1 + K(96)$). Define the finite set

$$S = \bigl((1 + K(96)) \setminus B\bigr) \cup A, \qquad |S| = 21^{96} - 271.$$

We prove and kernel-verify in Lean 4 that $S$ consists of positive integers, contains no four-term arithmetic progression with positive difference, and satisfies

$$\frac{4441121944348}{1000000000000} < \sum_{x \in S} \frac{1}{x} \le f(4).$$

The independent 62-digit Python interval verifier (`check.py`) certifies the tighter finite lower endpoint

$$\sum_{x \in S} \frac{1}{x} > 4.441121944348811491565853202876\dots,$$

while Lean 4 certifies the strict rational lower bound `Record.precise` ($4.441121944348 = 4441121944348/10^{12}$, leaving a strict margin of $\approx 2.94 \times 10^{-13}$ under the polynomial potential) as well as the shorter corollaries `Record.target` ($444112194/10^8$) and `Record.shorter` ($444112/10^5$). None of these rationals denotes the exact full sum. Here $f$ is the `ENNReal` supremum of reciprocal sums of subsets of $\mathbb{N}$ that exclude zero and contain no nontrivial four-term progression, matching `Erdos169.f` from `google-deepmind/formal-conjectures` (commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`).

**Scope:** This work certifies only a strict lower bound for fixed $k = 4$. No statement about the asymptotic behaviour of $f(k)$ as $k \to \infty$ follows from the estimate at $k = 4$; the general open question `Erdos169.erdos_169` does not enter the proof and remains open.

## Progression certificate

Work with offsets $x$ equal to the positive integers minus one. Write $H = 3025 = 55^2$, $M = H^2 = 55^4 = 9{,}150{,}625$. Each pair of digits represents a number $55i + j$. A check over $D$ and all 55 differences shows that four digits in $D$ in arithmetic progression modulo 55 have difference zero modulo 55. A progression in $K(n)$ therefore has step divisible by 55 and equal last digits. Remove those digits and proceed by induction. The base case $K(0) = \{0\}$ forces step zero.

All 960 exceptional offsets in $A - 1$ lie below $M/3 = 3{,}050{,}208$ (maximum offset $2{,}948{,}887$). First consider four offsets below $M$ with at least one exception $x$. Reverse the order if necessary. The other three offsets then have the form $x + d$, $x + 2d$, and either $x + 3d$ or $x - d$, where $d$ may have either sign. Set $t = M + d = Hk + r$, with $0 \le r < H$. For each of the two cases, a packed integer codes the candidate values of $r$ in base 4096. The code need not be trusted. The low mask starts with every candidate allowed by membership of the three low residues in the projection of the set. The scan toggles bit $6r$ after the high check and requires an empty mask at the end. Any bit initially present must therefore have undergone a high check.

Each column at residue $j$ contains the permitted high parts $\lfloor y/H \rfloor$, with integer division. The column starts with all legal digit pairs if $j$ is legal, and with none otherwise. It toggles the deletions and adds the insertions by bitwise union. For soundness it suffices to cover all actual points. The list of deletions comes from a traversal of every node of the column tree. Every deletion that a lookup can return occurs in this list. Each inserted point must pass the lookup test. No completeness or order assumption on the tree enters the proof.

For high part $i$, the four masks for the first, second, third, and reverse positions have bits at $6(H + i)$, $3(2H + i)$, $2(3H + i)$, and $6(2H - i)$. For each forward position $j$, shift its column right by $(6/j)\lfloor (x + jr)/H \rfloor$. For the reverse position, shift by $6(2H - \lfloor (x + M - r)/H \rfloor)$. An actual progression puts a bit at $6k$ in all three shifted columns. Their intersection must be empty or consist only of bit $6H$ with $r = 0$. The latter case forces $d = 0$.

If a progression reaches $M$, no exception can occur after the first position: if $x + d < M/3$, then $x + 3d \le 3(x + d) < M$, a contradiction. Thus the only case left starts at an exception $x$ and uses three points of $K(96)$. Test their low four digits modulo $M$. Write $r = d \bmod H$ and $k = \lfloor d/H \rfloor \bmod H$. The low mask now uses only legal digit pairs. For $j = 1, 2, 3$ the high digit pair must be

$$(\lfloor (x + jr)/H \rfloor + jk) \bmod H.$$

The unreduced expression lies below $4H$. Four copies of the mask suffice. The high masks must have empty intersection. This excludes every high continuation, even with arbitrarily large $d$.

## Reciprocal certificate

Write $w(x) = 1/(x + 1)$. The potential $P(x)$ is

$$P(x) = \frac{55}{34} w(x) + \frac{38555}{102136} w(x)^2 + \frac{2370755365}{8495366072} w(x)^3.$$

Use $G(x) = 0$ below 55 and $G(x) = P(x)$ elsewhere. Define

$$F(x) = w(x) + \sum_{i \in D} G(55x + i) - G(x).$$

For $x \ge 55$, write $r = w(x)/55$, $t = w(55x + i)$, $k = 54 - i$. The identity $t = r + krt$ gives $t \ge r + kr^2 + k^2 r^3$, $t^2 \ge r^2 + 2kr^3$, and $t^3 \ge r^3$. The sums of $k$ and $k^2$ over $D$ equal 701 and 28,371. The coefficients above give $F(x) \ge 0$ after substitution. For $x < 55$ nonnegativity follows directly. Each child has a unique parent by division by 55. The sets $K(n)$ increase with $n$. Summation over $K(96)$ leaves a boundary term on $K(97) \setminus K(96)$. Each point there is at least $55^{96}$ and $G(x) \le 3w(x)$. Consequently

$$\operatorname{mass} K(96) \ge \sum_{x \in K(2)} F(x) - 3 \cdot \frac{21^{97}}{55^{96}}.$$

The sum on the right before the boundary correction equals $\operatorname{mass} K(2)$ plus the sum of $G$ on $K(3)$ minus the sum of $G$ on $K(2)$. Multiply by $10^{20}$. Round each positive contribution down by integer division. Charge one extra unit for each reciprocal in the deletion list and three extra units for each subtracted $G$. Repeated deletions can only weaken this lower bound. The insertion list must be strictly increasing and disjoint from the base. Divide back by the positive scale after the comparison.

The independent Python checker (`check.py`) uses a different estimate. It sums the first 20 geometric terms of $1/(V - Y)$, with $V = (u + 1)55^L$, leading pair $u \ge 55$, and $Y = 55^L - 1 - X$ for the remaining $L$ digits $X$. The recursion $Y \mapsto 55Y + 54 - i$ gives integer moments. The discarded terms are nonnegative and total at most $1/(55^L u (u + 1)^{20})$ per word. The upper endpoint allows even further levels. Only the finite lower endpoint enters the claim.

## Transfer

A finite set of offsets gives a set of positive integers by $x \mapsto x + 1$. The cardinality condition in `Set.IsAPOfLengthWith` excludes zero difference for length four. The four indices $0$ through $3$ produce the four terms used by `NoFour`. The injection into the subtype sum and `Erdos169.reciprocalSum_le_f` then give the upper inequality in the statement. The definitions and the elementary supremum lemma come verbatim from the pinned `google-deepmind/formal-conjectures` commit `ecc6eb8fff91580c0a16ad135adae1d1323b2c35`. The open asymptotic theorem `Erdos169.erdos_169` does not enter the proof.

## Formal layout

`Challenge.lean` states `Record.precise` and `Record.strict_lower` against the definitions copied verbatim from the pinned formal-conjectures commit. `Solution.lean` proves them: `Record.strict_lower` from `Record.transfer`, and `Record.precise` from `Record.strict_lower`, `Record.no_four` (the progression certificate) and `Record.finite_bound` (the reciprocal certificate), together with the corollaries `Record.target` and `Record.shorter`. The thirteen `Record/` modules hold the certificates. `bash verify.sh` replays every module with `leanchecker`, audits the axioms of the eleven primary theorems out of band, and runs `lake comparator` on the Challenge/Solution pair.
