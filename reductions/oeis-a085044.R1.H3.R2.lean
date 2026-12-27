import OMAReductions.R_oeis_a085044_R1

-- Reduction oeis-a085044.R1.H3.R2 of step oeis-a085044.R1.H3
-- Credit: @Cameron-Lyons

namespace OMA.R_oeis_a085044_R1_H3_R2

/-
## Scope of the formal verification

This file includes a written proof of both inputs H1 and H2. They are the
two independent mathematical tasks in this reduction. The Lean proof below
checks the deduction from those inputs, including the positive correctors,
consecutive factors, coprimality, divisor identities, and the witness for
all positive shifts. Formal proofs of the inputs themselves remain open.

To match H1 exactly, use Sections 2–10. The roles are center, left, right
in the order 0, 1, 2. Enumerate the product alphabet without repetitions.
The two large parameters mW and V tend to infinity. For any fixed C, any
integer μ between floor(log₂ V) and four times that number works in
Section 9, since the proof uses only μ of order mK. The bounds there are
uniform over that interval and over all the allowed arrays R. Apply the
cover separately for each μ and R, fixing s before the array c. The
mean square condition makes at most a fraction C log₂ V / J² = o(1)
of the counts blanks. The letter values in a retained triple give the
three equations with h and t. Every prime of n divides t, so n is
coprime to each of its neighbors.

For H2 use Sections 11–15 on any given positive, injectively enumerated
alphabet. Enlarge both small-prime cutoffs to exceed n and all letters.
This is a fixed finite enlargement before the corresponding sieve. Use
the prescribed types for letter factors, role 0 for central word factors,
and every nonzero role for outer word factors, with the extra B correction
only at role 1. Take μ = floor(log(V⁴/10)), with the natural logarithm,
which lies in the displayed interval for large V. The absolute mean square
bound of Lemma 3 still holds after rounding and changing the logarithm
base on its right, by increasing the absolute integer C. Choose L to
cover both size thresholds. The first sieve supplies R before s is fixed.
The second supplies c after s is fixed. In the notation of Section 15 put
G(v,j) = A_{j,i} U_v with i the value of the j-th letter. The enlarged
cutoffs give the two coprimalities. The quantity i(G(v,j)−1) depends
only on j and the frozen letters. The count formulas apply whenever the
role and letter type match. Activations in other coordinates are at
disjoint primes, irrespective of the types there. Clearing the overlap
denominators gives precisely the two formulas in H2.

---

# Prescribed differences of divisor counts at a fixed shift

Let $\tau(a)$ count the positive divisors of $a$. The question in OEIS A085044 asks whether for every positive integer $n$ at least one positive integer $k$ satisfies $\tau(n+k)=\tau(n)+\tau(k)$. We give a construction in which the larger argument is $n$ times a square.

## 1. The result

**Theorem.** For every integer $n\geq 1$ and every odd integer $r$, there are fixed positive integers $D_0,D_1$ with $D_1-D_0=r\tau(n)$ and infinitely many integers $u>1$ such that
$$ \tau(n(u^2-1))=D_0,\qquad \tau(nu^2)=D_1. $$

Taking $r=1$ and $k=n(u^2-1)$ gives the requested identity, in fact for infinitely many $k$. The proof is an existence argument. The auxiliary integers can be very large even for a small shift.

**Outline.** We prescribe an even $u$ divisible by every prime dividing $n$. This separates the factors $n,u-1,u+1$ pairwise. It remains to control two quantities
$$ \frac{\tau(nu^2)}{\tau(n)},\qquad \tau(u-1)\tau(u+1). $$
We construct many triples of linear forms for $u-1,u,u+1$. After small prime powers have been fixed, the leftover squarefree factors contribute powers of $3$ in the first quantity and powers of $2$ in the second. We arrange that for at least one triple both exponents cancel against preassigned corrections.

The shared-factor and finite covering ideas build on work of Qi-Yang Zheng [3]. Two issues arise for an additive difference. We need to guess two counts simultaneously, and the corrections change the exponents in steps of two. Sections 2-7 force both parities in a finite configuration. Sections 8-10 provide enough choices for the two simultaneous guesses. Sections 11-15 realize the guesses with integers using an elementary sieve and the Chinese remainder theorem.

**Notation.** We write $\nu_p$ for prime exponents, $\omega$ for the number of distinct prime factors, and $\Omega$ for their number with multiplicities. A positive integer is $K$-smooth if all its prime divisors are at most $K$. All logarithms are natural. A bit is an element of $\mathbb{F}_2$. Implied constants can depend on $n$ and on the fixed finite configuration.

---

## 2. A finite parity condition

Fix $n$ and write $N=\tau(n)$. The following lemma will supply the local pattern. In a triple we call the first position left, the second central and the last right. Each position in the finite set has just one of these roles, even when it belongs to several triples.

**Lemma 1.** There exist a fixed finite system of triples, a constant $\epsilon$ with $0<\epsilon<1/10$ and $d=32$ with the following property. For every sufficiently large integer $K$, put $X=K^{1+\epsilon}$. There are $\gg X$ integer parameters $T$ giving distinct translates of this system. Each position is $T$ plus a fixed integer. The positions in one translate are positive, pairwise distinct, $K$-smooth and at most $3X$. Every triple $e$ takes the form
$$ (x_-,x_0,x_+) = (x-h_e,x,x+h_e),\qquad t_e=x/h_e\in\mathbb{Z},\quad t_e>1, $$
where $h_e>0$ is fixed. The number $t_e$ is even and is divisible by every prime divisor of $n$. There are nonnegative integers $a_e,b_e=O(\log X)$ such that
$$ \frac{\tau(nt_e^2)}{N}=5^{d-1}3^{a_e},\qquad \tau(t_e-1)\tau(t_e+1)=2^{b_e}. $$
For every assignment of a bit $z_v$ to each position $v$ in a translate, at least one triple in it satisfies both
$$ a_e\equiv z_{x_0},\qquad b_e\equiv z_{x_-}+z_{x_+}\pmod 2. $$

**Choosing signs.** Take an integer $s$ sufficiently large. The left and right index sets are separate copies of the $s$-subsets of a $3s$-set. The centers are indexed by the $2s$-subsets. Each part has $L=\binom{3s}{s}$ indices. A possible edge is $(A,C,B)$ with $C=A\sqcup B$. We use $A$ only for a left index and $B$ only for a right index. We will keep at least $L/2$ centers with exactly $d$ edges each, dropping the other centers.

On any such collection there are bits $\alpha_e,\delta_e$ forcing a simultaneous match to any vertex bits $w$, in the sense that some edge has
$$ \alpha_e=w_C,\qquad \delta_e=w_A+w_B. $$
Indeed, choose the two bits independently and uniformly at each edge. The probability that some assignment has no match is at most $2^{3L}(3/4)^{dL/2}<1$. Adding any central bit to each incident $\alpha_e$ and any endpoint bit to each incident $\delta_e$ preserves this property. We will realize the desired parities up to exactly these changes.

---

## 3. Choosing the incidences

For an edge $e=(A,C,B)$, let $A_1,\ldots,A_a$ be the other left neighbors of $B$, and let $B_1,\ldots,B_b$ be the other right neighbors of $A$. Write $D$ for the complement of $A\cup B$. We require the following three conditions at every retained edge.

1. On $D$, every zero-one pattern of membership in $A_1,\ldots,A_a,B_1,\ldots,B_b$ occurs.
2. On $A$, every pattern of membership in the $A_i$ occurs.
3. On $B$, every pattern of membership in the $B_j$ occurs.

In particular, $A_i$ and $B_j$ always intersect. There is no edge joining them. We refer to the edges at $A$ or $B$, including $e$, as the two stars of $e$. The lists include every neighbor in the selected system. They exclude the unused decompositions of the same centers.

**Existence.** First choose $d$ distinct decompositions independently at each center, uniformly without replacement from the $D_s=\binom{2s}{s}$ possibilities. Fix an edge and condition on it being selected. Each possible other neighbor of $A$ corresponds to a different center, and the same holds for $B$. These two lists of centers are disjoint, since any center containing both $A$ and $B$ must be $C$. Each candidate is therefore independently selected with probability $d/D_s$. In particular the expected total $a+b$ is less than $2d$.

Condition on bounded values of $a,b$. Each list of neighbors is a uniform sample of distinct $s$-subsets of the corresponding $2s$-set, $A\cup D$ or $B\cup D$, excluding the original neighbor. The two samples are independent. To see that all three conditions hold with probability tending to one, first take independent fair membership bits for the permitted elements of each sampled set. For any of the required patterns on a block of $s$ elements, the probability it is missing is at most $(1-2^{-(a+b)})^s$. There are boundedly many patterns. Conditioning on set sizes, distinctness and avoidance of the original neighbor costs only a polynomial factor in $s$, by the central binomial coefficient estimate.

By Markov's inequality the probability of $a+b$ exceeding a fixed bound $J$ is at most $2d/J$. First taking $J$ large and then $s$ large shows that the conditional probability of failure at a selected edge tends to zero. The expected number of bad selected edges is thus $o(dL)$. Choose a realization with fewer than $L/2$ bad edges and discard all centers of such edges. Deleting neighbors preserves the three pattern conditions by projecting patterns onto the remaining coordinates.

Fix this incidence system and choose the forcing bits of Section 2. Indices with no surviving edge can be omitted.

---

## 4. Separating the linear forms

Use independent coordinates $T,H,Z_1,\ldots,Z_{3s}$ and write $Z_S=\sum_{i\in S} Z_i$. Associate the following position forms and steps to the selected indices and edges.
$$ X_A=T-H+2Z_A,\quad M_C=T+Z_C,\quad Y_B=T+H+2Z_B, $$
$$ h_e=H+Z_B-Z_A,\qquad X_A=M_C-h_e,\quad Y_B=M_C+h_e. $$
Steps are pairwise nonproportional. Their coefficients of $H$ equal one and their signed supports recover $A,B$.

**Separation claim.** At a fixed edge the endpoint forms for the two stars are linearly independent over $\mathbb{Q}$. Their span contains no further endpoint forms. Among the center and step forms it contains exactly the centers and steps of the two stars.

To prove independence, restrict the $Z$-coordinates of a relation to $D$. The patterns with exactly one membership force the coefficients at all neighbors other than $A,B$ to be zero. Then $X_A,Y_B$ are independent. For the span assertion test an endpoint, twice a center, or twice a step. In this order the required sums of coefficients on the left and on the right are $(1,0)$ or $(0,1)$, then $(1,1)$, then $(-1,1)$, by the $T,H$ coordinates.

Divide the $Z$-coordinates by two. On $D$ every subset sum of the coefficients at the extra neighbors occurs. For an endpoint or twice a center all these sums must belong to $\{0,1\}$. Hence at most one extra coefficient is nonzero and it is $1$. On each of $A,B$ the all-zero membership pattern shows that its original coefficient is also in $\{0,1\}$. Thus the only possibilities are a listed endpoint or the sum of a left and a right endpoint in the stars with at most one extra neighbor.

For twice a step, all subset sums on $D$ lie in $\{-1,0,1\}$. There is at most one $+1$ and at most one $-1$ among the extra coefficients. On $A$, if the sum of the extra left coefficients is positive, the coefficient at $A$ is at most $-2$. If both a positive and a negative extra left coefficient occur, their sum is zero. The pattern on $A$ selecting just the negative gives $-2$. Both are impossible. Thus only a negative extra left coefficient is allowed. The same reasoning on $B$ allows only a positive extra right coefficient. This gives a right endpoint minus a left endpoint. Two extra neighbors would intersect on $D$, leaving fewer than $s$ positive coordinates. This proves the claim.

All these finite rank assertions persist modulo sufficiently large primes by nonvanishing of finitely many minors.

---

## 5. Forcing the outer parity

Choose $P_0$ larger than $2n$ and than 100 times the number of forms. Choose the extra primes in this section large enough for all the rank assertions and larger than $P_0$. For each $p\leq P_0$, put $f=\nu_p(n)$ and impose
$$ H\equiv1,\quad Z_i\equiv0,\quad T\equiv p^{f+1}\pmod {p^{f+2}}. $$
Thus $h_e,X_A,Y_B$ are units and every $M_C$ has valuation $f+1$.

For each edge $e$ take its own sufficiently large new prime $p$. At this prime prescribe the following endpoint valuations in its two stars, with the notation of Section 3.

| Edge bit | $X_A$ | $Y_B$ | $X_{A_i}$ | $Y_{B_j}$ |
| --- | --- | --- | --- | --- |
| $\delta_e=0$ | 2 | 2 | 1 | 1 |
| $\delta_e=1$ | 2 | 3 | 0 | 1 |

Here and below level means valuation at the prime in question. Every endpoint, center or step outside the span in Section 4 is to be a unit.

**Realizing the levels.** Use the kernel modulo $p$ of just the positive-level endpoint forms. Each outside form cuts out a proper subspace of this kernel. The same holds for the zero-level endpoints among the listed forms, by independence. The union of these subspaces has proportion at most the number of forms divided by $p$. Choose a point avoiding that union. It gives all the prescribed units, including $X_{A_i}$ in the second row.

The matrix of the positive-level forms has a square minor of full row size invertible modulo $p$. We can therefore lift the chosen point modulo $p^4$ while prescribing all positive-level values freely subject to their reductions modulo $p$. When the two original endpoints have equal positive valuation, choose leading units $1$ and $2$ so both their sum and difference have that same valuation. Every other star edge has different endpoint valuations.

**Effect on the steps.** The step and midpoint at a star edge therefore both have valuation equal to the smaller endpoint level. In particular $h_e$ has valuation two and other star steps have valuation at most one. Star midpoints are distinct, since the only $2s$-set containing both $A,B$ is their union. At any edge $g$ the quotient $M_{C_g}/h_g$ has valuation two precisely when $g\ne e$ has the center of $e$. The other possible valuations are zero and one. Each center has $d$ incident edges. In the quotient for one such edge, exactly the primes of the other $d-1$ edges give exponent two.

---

## 6. Forcing the central parity

At the prime of $e$, for any retained edge $g$, the two endpoint quotients $X_{A_g}/h_g,Y_{B_g}/h_g$ have exponents in $\{0,1,3\}$. To see the effect on the exponent of $2$ in their divisor counts, give an endpoint bit $1$ precisely at level one. For an edge outside the two stars, its endpoints have levels zero or one and its step is a unit. The exponent contributed modulo two is the sum of their bits. On a star edge other than $e$, the two levels are $2,1$ or $3,0$ in either order. After division by the step the positive exponent is $1$ or $3$, contributing a factor $2$ or $4$ respectively. Its base-two logarithm gives the sum of the bits modulo two. At $e$ the levels are $2,2$ or $2,3$. They give an extra bit $\delta_e$. This verifies the required change at just one edge, up to endpoint bits.

We next arrange $\Omega(h_e)\equiv\alpha_e\pmod2$. Each step will have one further prime factor from the simultaneous prime theorem below. Counting this factor and the valuations already imposed, whenever the parity needs changing introduce one private prime $q$ for that edge. Require $h_e,M_C,X_A,Y_B$ to have valuation one and all other steps, centers and endpoint forms to be units. Indeed the span of $h_e,M_C$ equals that of $X_A,Y_B$ and contains only these four forms from our lists. This follows directly from their coefficients. Use the same kernel argument as above, lifting $X_A,Y_B$ to $q,3q$ modulo $q^2$.

**Simultaneous prime factors.** Combine all prescriptions by the Chinese remainder theorem. Write $D_e$ for the product of the prescribed prime powers of $h_e$. Substitute the resulting progressions for $H,Z_i$, using a common modulus divisible by the next prime power above every prescribed step valuation. The affine forms $h_e/D_e$ have integer coefficients and pairwise independent linear parts. At primes of the modulus they are units for all arguments. At other primes, each step has a unit coefficient after normalization, and the prime exceeds the number of forms. The union bound gives local admissibility.

Use the finite-complexity linear equations in primes theorem [1, 2]. We may choose all $h_e/D_e$ to be distinct large primes, with positive $H,Z_i$, all subset sums distinct, and
$$ 100(1+\max_e D_e)\sum_i Z_i < H. $$
Indeed these strict conditions, together with distinct normalized step values, contain an open box of directions. Subset sums can first be separated by choosing the $Z_i$ in geometric progression, and the remaining finitely many equality hyperplanes may be avoided. The fixed progressions allow arbitrarily large dilates of a smaller such box.

---

## 7. Smooth translates and the proof of Lemma 1

For clarity, Theorem 1.6 of [2] applies to the fixed affine forms of Section 6 on convex boxes scaled by a large number $Y$. On the chosen box the forms are positive and of order $Y$. The local factors are positive by admissibility and are $1+O(p^{-2})$ for large $p$ by pairwise independence modulo all but finitely many primes. Their product is positive. The von Mangoldt weighted count therefore has a positive main term of order the box volume. Higher prime powers contribute negligibly. In dimension $l$ there are $O(Y^{l-1})$ points for a fixed value of any one form, and $O(\sqrt{Y}\log Y)$ higher prime powers of size $O(Y)$. Even with the fixed power of $\log Y$ from the weights, their contribution is $o(Y^l)$.

Write $P_e=h_e/D_e$ for the new primes. Each exceeds every within-part difference of positions in absolute value, by the size condition on $H$. For each $P_e$, impose $M_C\equiv 2h_e\;\mathrm{mod}\ P_e^2$ on $T$ for the corresponding center. This makes $M_C,X_A,Y_B$ of valuation one and the other positions units. The new primes were chosen larger than all previous primes. At each new or private prime the exponent contributed to the outer divisor counts, modulo two, is the sum of the endpoint valuations modulo two. In each case the step subtracts its valuation twice. Together with Section 6 this gives the prescribed outer bits up to endpoint changes.

**Many smooth choices.** The remaining parameter $T$ lies in one fixed progression. For $T\in[X,2X]$, exclude a translate if any position is divisible by $p^2$ at an unprescribed prime $p>P_0$. For a single position the excluded proportion is at most $\sum_{p>P_0}p^{-2}+o(1)$ by counting residues, since there are $O(\sqrt{X})$ candidate primes. Also exclude prime divisors above $K$. Eventually these are outside the modulus. Per position this costs at most
$$ \sum_{K<p\leq 3X}\frac{1}{p}+o(1)=\log(1+\epsilon)+o(1) $$
by Mertens' estimate. The rounding errors are negligible since the progression is fixed and $\pi(3X)=o(X)$. First take $P_0$ large and then $\epsilon>0$ small relative to the finite number of positions. The total loss is less than half for large $K$.

The positions are distinct by the subset sums and the size of $H$. They exceed the fixed steps for large $K$. All step divisibilities now hold. The small primes contribute $3$ each to the central quotient since $(f+2(f+1)+1)/(f+1)=3$. All remaining central exponents in $t_e$ are one or two when positive, with exactly $d-1$ twos. Hence $a_e\equiv\Omega(M_C)-\Omega(h_e)+\Omega(n)\;\mathrm{mod}\ 2$. All remaining outer exponents are one or three when positive. Unprescribed primes contribute endpoint bits. Section 2 now gives both required parities, proving Lemma 1.

---

## 8. A supply of triples sharing their factors

Fix the data from Lemma 1. From now on $K$ is a sufficiently large integer. Write $m=K^2$ and let $I$ be the set of products of primes at most $K$ with exponents from zero through $K^2$. Put
$$ W=|I|,\qquad V=W^m,\qquad \log W=\pi(K)\log(K^2+1)\asymp K. $$
We use the elementary Chebyshev estimates for the last comparison. The vertices are the $V$ words in $I^m$. A copy of our finite system in the words is specified as follows.

1. Choose one coordinate $j$ and freeze all the other letters.
2. Choose a good translate from Lemma 1. Multiply all its positions by the same $b\in I$ whose prime exponents are at most $K^2-\lceil\log_2(3X)\rceil$.
3. Insert the resulting integers as the letters in coordinate $j$. These are all in $I$ by smoothness and the exponent bound.

There are $(1-o(1))W$ choices for $b$, since the proportion lost is at most $\pi(K)\lceil\log_2(3X)\rceil/(K^2+1)$. Thus there are $\gg mVX$ copies, counted with parameters. For a fixed vertex and a specified varying coordinate, there are $O(X)$ copies through it. For a chosen template position and translate, the letter determines $b$.

Give each word one of three roles, left, center or right, independently and uniformly. Independently give each pair $(j,i)$ of a coordinate and a possible letter a type, central or outer, with equal probabilities. Keep a whole copy if every word has its required role and every inserted letter in that coordinate has its required type. Within one copy the words and inserted letters are distinct. The probability of retention is a positive constant independent of $K$. Fix a choice retaining $\gg mVX$ copies. For some fixed $c,C>0$ we have at least $c m V X$ copies, and each word meets at most $C m X$. Take $0<\eta<c/(2C)$. Deleting any $\eta V$ words and all copies meeting them leaves $\gg mVX$ copies.

In a retained edge the inserted letters are $i_-=i_0-h$, $i_0$, $i_+=i_0+h$ with $h=bh_e$ and $i_0/h=t_e$. A given ordered word triple has bounded multiplicity. It determines the varying coordinate and $t_e$. For each possible template edge, the identity $t_e=(T+Z_C)/h_e$ recovers $T$, then the scale $b$ is fixed. When two occurrences give the same ordered triple their $a_e,b_e$ agree by definition.

---

## 9. Guessing two exponents

Set $\mu=\log(V^4/10)$, $J=\lceil(mK)^{1/2+\epsilon/20}\rceil$ and $F=(10mW)^6$. Suppose each coordinate-letter pair has a fixed integer $0\leq r_{j,i}\leq 2(mW)^4$. We will choose integers $0\leq k_{v,j}\leq F$ before learning any counts $c_v$. Each count will be an integer within $J$ of $\mu$ or a blank, with at most $\eta V$ blanks.

**Lemma 2.** There is a single choice of labels $k_{v,j}$ such that every such assignment has a retained edge $(v_-,v_0,v_+)$ without blanks satisfying the two equations below. Here $i_\sigma$ is the letter of the word $v_\sigma$ in the varying coordinate $j$, and $r_\sigma=r_{j,i_\sigma}$, $k_\sigma=k_{v_\sigma,j}$.
$$ 2k_0=a_e+r_0+c_{v_0},\qquad 2(k_-+k_+)=b_e+r_-+r_++c_{v_-}+c_{v_+}. $$

**Proof.** Choose each $k_{v,j}$ independently and uniformly among the integers within $4J$ of $(\mu+r_{j,v_j})/2$. The intervals lie in $[0,F]$ for large $K$ since $\mu\asymp mK$ and $J=o(\mu)$. Fix one assignment of the counts and discard copies touching blanks. In each remaining copy apply Lemma 1 with vertex bits $r_{j,v_j}+c_v$ modulo two. The two right sides are thus even on $\gg mVX$ distinct ordered triples by Section 8.

For each such triple let $E$ be the event that both equalities hold. Its probability is between $c/J^2$ and $C/J^2$ for positive fixed constants. Indeed $a_e,b_e=O(\log X)=o(J)$. The central target lies inside its interval, and the target for the sum of the two outer labels differs by at most $J+o(J)$ from the sum of the interval centers. For instance, take the left label within $J$ of its interval center. The required right label is then within $2J+o(J)$ of its interval center. Thus $\gg J$ pairs give this sum, and there are at most $8J+1$ such pairs. Each of the three intervals contains $8J$ or $8J+1$ integers.

Two events are neighbors if they share a label variable. Each has $O(X)$ neighbors. Distinct triples sharing a variable have the same varying coordinate and cannot share a second word, since two entries with their roles determine an arithmetic progression. For neighbors the joint probability is $O(J^{-3})$. If they share the central label, the two outer sums are independent. If they share an outer label, both central labels and, conditionally, the remaining outer labels are prescribed.

The two scales needed to use these estimates are $X/J=o(1)$ and $mX/J^2$ growing faster than $\log J$. The first bounds the loss from intersecting events. The second makes the probability of missing even one assignment small. We give the estimates explicitly.

---

## 10. Avoidance and the sieve input

**End of the proof of Lemma 2.** Put $p_E=\Pr(E)$. Given avoidance of any set of other events, the probability of $E$ lies between $p_E/2$ and $2p_E$ for large $K$.

For the upper bound induct on the number of conditioning events. Separate the nonneighbors $S$ of $E$ from the neighbors $B$ among them. Conditioning on avoidance of $S$ alone leaves $p_E$ unchanged. If $B$ is nonempty, the conditional probability of avoiding $B$ given avoidance of $S$ is at least $1-\sum_{G\in B}2p_G\geq 1/2$ by induction, since $X/J^2=o(1)$. Dividing by this probability gives the upper bound. All the conditional probabilities exist by induction, since adjoining one event with conditional probability at most $2p_G<1$ preserves positivity of avoidance.

For the lower bound, still conditioning on avoidance of $S$, subtract from $p_E$ the probabilities of $E\cap G$ for $G\in B$. Each is at most $2\Pr(E\cap G)$, by first conditioning only on avoidance of the events in $S$ disjoint in variables from both, then using the proved upper bound to avoid the remaining neighbors of $G$ with conditional probability at least $1/2$. The total subtraction is $O(X/J^3)=o(J^{-2})$, since $X=o(J)$. Further division by the conditional probability of avoiding $B$ can only increase the lower bound.

Multiplying successive avoidance probabilities gives a bound $\exp(-c' mVX/J^2)$ for missing this assignment. There are at most $(2J+3)^V$ assignments. As
$$ \frac{mX}{J^2}\asymp K^{7\epsilon/10}\gg\log J,\qquad \frac{\log J}{K^{7\epsilon/10}}\longrightarrow0, $$
their union has probability less than one. This proves Lemma 2.

**Lemma 3.** Let $R$ be sufficiently large and take $R$ positive-slope affine linear polynomials $F_i$ in one variable with integer coefficients and distinct rational roots. Assume admissibility, meaning that for each prime some residue makes all values units. For arbitrarily large arguments their values are positive, squarefree and pairwise coprime, each with at most $2R^4$ prime factors. Moreover one can require
$$ \frac{1}{R}\sum_{i=1}^R\left(\omega(F_i(y))-\log(R^4/10)\right)^2\leq C\log R $$
with an absolute $C$. The threshold for the arguments may depend on the entire system.

---

## 11. An elementary proof of Lemma 3

First restrict to a progression on which the values are units at every prime up to $2R$ and every prime dividing a slope or a nonzero pairwise determinant. Admissibility and the Chinese remainder theorem permit this. Use the product of these primes as modulus. Outside this finite set the forbidden residues are the $R$ distinct roots. In the new variable take integers in $(Y,2Y]$ and sift out these roots for primes at most $z=Y^{1/R^4}$. Write $\rho(p)$ for the number of forbidden residues, either $0$ or $R$, and let
$$ D=\prod_{p\leq z}\left(1-\frac{\rho(p)}{p}\right)\gg_R(\log Y)^{-R}. $$
This follows from Mertens' estimate and $\rho(p)/p<1/2$.

We claim that even with one additional prescribed residue modulo $b$, where $b=1$ or a product of one or two distinct primes above $z$, the count is
$$ \frac{YD}{b}\left(1+O(R^{-10})\right)+O(Y^{1/4}\log Y). $$
The constants in the errors are absolute for sufficiently large $Y$. Split the primes into blocks $(z^{2^{-j-1}},z^{2^{-j}}]$ for $j\geq0$, ending once the upper endpoint is below two. In the model of independent uniform residues the sum of forbidden probabilities in each block is at most $C_0 R$ by Mertens' estimate. Its probability $d_j$ of no hit is at least $\exp(-2C_0R)$.

Truncate inclusion-exclusion in each block at an even integer $l_j$ just above $C_1(R+j+1)$ for an upper bound $U_j$, and at $l_j-1$ for a lower bound $L_j$. These are the pointwise Bonferroni bounds. In the model the mean of $U_j-L_j$ is at most $(C_0R)^{l_j}/l_j!$. Choose the absolute $C_1$ so large that this is at most $2^{-j-1}R^{-10}d_j$ by the factorial bound $l!\geq(l/e)^l$.

For the full indicator the product $\prod U_j$ is an upper bound and subtracting $\sum_j(U_j-L_j)\prod_{i\ne j}U_i$ gives a lower bound. Telescope the difference between the upper product and the product of the true indicators, using nonnegative upper bounds on all the other factors.

In the model, the mean of the upper bound lies between $D$ and $D\prod_j(1+2^{-j-1}R^{-10})$ by independence between blocks. The mean of the subtracted sum is at most $R^{-10}$ times that of the upper bound. Both model bounds are therefore $D(1+O(R^{-10}))$.

---

## 12. From the sieve to counts in a short interval

In the expanded bounds, each squarefree modulus $q$ built from block primes satisfies
$$ q\leq z^{\sum_j l_j2^{-j}}\leq z^{O(R)}\leq Y^{1/8} $$
for sufficiently large $R$. Each product expansion includes that modulus at most once, with at most $q$ allowed residue classes for the intersection of the specified bad events. Counting each class together with the extra condition modulo $b$ gives the model main term times $Y/b$ with an error of at most one per class. Summing over $q$ and the $O(\log Y)$ products gives the claimed error.

The sifted set therefore has size $\gg_R Y/(\log Y)^R$. For fixed $R$ and fixed coefficients it contains a proportion $1-o(1)$ on which the values are squarefree. Indeed the exceptional count from prime squares above $z$ is $O_{F_1,\ldots,F_R}(Y/z+\sqrt{Y})$ by counting residues modulo $p^2$ up to $p\ll_{F_1,\ldots,F_R}\sqrt{Y}$. The values are pairwise coprime by the disjoint root condition and the initial progression. For large $Y$ they are positive and below $Y^2$, giving the bound $2R^4$.

For one polynomial let $B$ count prime divisors in $(z,Y^{1/10}]$ and put $S=\sum_{z<p\leq Y^{1/10}}1/p$. For large $Y$ these primes have a unique root. Apply the count of Section 11 with one or two such primes. On the sifted set we get
$$ \mathbb{E} B=S+O(R^{-10}S)+o(1), $$
$$ \mathbb{E}[B(B-1)]\leq S^2+O(R^{-10}S^2)+o(1). $$
The total additive errors before division are $O(Y^{1/4+1/5}\log Y)$, negligible for fixed $R$. By Mertens' estimate $S=\log(R^4/10)+o(1)$. Use $B^2=B(B-1)+B$. On expanding the squared deviation the terms of order $S^2$ cancel up to $O(R^{-10}S^2)+o(1)$. Thus $\mathbb{E}[(B-\log(R^4/10))^2]=O(\log R)$. Larger prime factors contribute at most 20 to the count. Average over the $R$ indices and restrict to the squarefree set, costing a factor at most two for large $Y$. Some argument attains this bound on the mean square, proving Lemma 3.

The order of choices matters. We fix the system before sending $Y$ to infinity, while the constant in the resulting mean square bound is absolute. Thus the lemma applies even when the coefficients have been chosen by large Chinese remainder constructions.

---

## 13. Assigning a factor to each letter

Keep the word system and roles from Section 8. Put $P=FW^{m-1}$. We now choose positive integers $B_1,\ldots,B_m$ divisible by every letter $i\in I$. Define
$$ A_{j,i}=1+B_j/i,\qquad Q_v=\prod_{\ell=1}^m(B_\ell+v_\ell). $$
For each $(j,i)$ reserve $P$ distinct large primes, all disjoint between pairs. Partition its primes into groups of size $F$, one group for each word $v$ with $v_j=i$. The exponent $\lambda$ prescribed in $A_{j,i}$ is $5$ for a central letter and $7$ for an outer letter.

For a reserved prime $q$ impose $B_j+i\equiv q^\lambda\;\mathrm{mod}\ q^{\lambda+1}$. Take $q$ larger than every letter. No other letter in coordinate $j$ then gives a factor divisible by $q$. Choose the other $B_\ell$ modulo $q$ so that all products
$$ \prod_{\ell\ne j}(B_\ell+v_\ell)\qquad(v_j=i) $$
are nonzero and pairwise distinct modulo $q$. Indeed the corresponding polynomials are distinct products of monic linear factors in separate variables. Each equality or vanishing excludes at most its degree times $q^{m-2}$ choices, by the polynomial root bound over a finite field. The number and degrees are fixed before choosing $q$, so primes sufficiently large work.

At all primes up to $\max(2mW,K)$ require the $B_j$ to be divisible by a power greater in exponent than any in a letter. Take all reserved primes above this cutoff. Thus $A_{j,i}$ is a unit at all these small primes. Combine the progressions with a common modulus $M_0$ involving only the designated primes. Write $B_j=b_j+M_0 y$ with one common variable $y$. Choose representatives $b_j$ so the integers $b_j+i$ are distinct over all pairs, by separating the finite sets with multiples of $M_0$.

Divide each $A_{j,i}$ by its reserved prime powers. The resulting $mW$ polynomials have integral coefficients, positive slopes and distinct roots. At primes of $M_0$ every residual is a unit for every argument. At other primes every slope is a unit and the number of forms is less than the prime. Apply Lemma 3 to fix the $B_j$ so the residuals are squarefree and pairwise coprime with counts $r_{j,i}\leq 2(mW)^4$. The $Q_v$ are distinct. If two words differ in one or more coordinates, choose a reserved prime of the first word in a differing coordinate. It divides the corresponding factor of that word and no factor of the second. With these counts now fixed choose the labels $k_{v,j}$ by Lemma 2.

---

## 14. Assigning factors to the words

Put
$$ A_*=5^{d-1}11^P45^{mF},\qquad B_*=8^{2P}7^{2mF}. $$
These numbers are coprime. Choose positive integers $a,b$ with $A_*a-B_*b=r$ by solving modulo $B_*$ and increasing $a$ if necessary. The integer $a$ is odd because $A_*$ is odd, $B_*$ even and $r$ odd.

Choose a common multiple $M$ of all the $Q_v$ and put
$$ U_v=1+(M/Q_v)y. $$
At any reserved prime its exponent in $M$ is exactly the reserved exponent. For every other prime dividing any $Q_v$, any nonzero $Q_v-Q_w$, or at most $\max(K,2V)$, give $M$ a positive exponent strictly larger than the maximum exponent in the $Q_v$. Thus at each such nonreserved prime all $U_v$ are units. We now prescribe the following powers by congruences on a new variable $y$.

**Shared primes.** For each word $v$ and coordinate $j$ activate $k_{v,j}$ primes of its own group. Require each to have exponent $22$ in $U_v$ for a central word or $6$ for an outer word. Types of letters and roles of words agree in each varying coordinate of a retained copy. No agreement is needed in the other coordinates. Require it to be absent from all other $U_w$. Indeed for words with that letter the coefficients $M/Q_w$ are units and are pairwise distinct modulo the prime by Section 13, after cancelling the common coordinate factor. For all other words the coefficients vanish there. For exponent $l$, solve $U_v\equiv q^l\;\mathrm{mod}\ q^{l+1}$ for $y$. No other word then has a root at the chosen residue. For every unused reserved prime take $y$ zero modulo that prime.

**Private primes.** Supplement the active primes at each word to a total of $mF$ primes with the same exponent, using fresh primes specific to that word. At each central word also impose an extra exponent $(a-1)/2$ at a fresh prime, and at each left word an extra exponent $b-1$ at a fresh prime. Omit zero exponents. Choose these primes larger than $2V$, coprime to $M$, the $Q_v$ and their nonzero differences. The roots of the $U_v$ are then distinct there, so these conditions are possible independently.

Combine all conditions by the Chinese remainder theorem, taking for each prescribed power a modulus with one extra prime digit. Use just the reserved and private primes in this last progression. After division by all prescribed powers, the resulting forms have integer coefficients, positive slopes and distinct roots.

---

## 15. Completion of the proof

The residual forms are units at every reserved or private prime. At other primes dividing $M$ they remain units by construction. At every remaining prime the slopes are units and the prime exceeds $V$. Thus Lemma 3 applies with $R=V$. At arbitrarily large $y$ we obtain squarefree residual factors with prime counts $c_v$. The fraction for which $|c_v-\mu|>J$ is at most $C\log V/J^2=o(1)$. Choose $K$ large enough that this is less than $\eta$, and treat those words as blanks. All choices before this application were fixed independently of the resulting counts.

Take the edge furnished by Lemma 2, using the notation of Sections 8 and 9. The quantities $(B_j+i_\sigma)U_{v_\sigma}$ differ from $B_j+i_\sigma$ by the same number
$$ My\,/\!\prod_{\ell\ne j}(B_\ell+(v_0)_\ell). $$
Each $i_\sigma$ is a multiple of $h$ and divides $B_j$. Dividing the three quantities by $h$ gives consecutive integers
$$ u+\sigma=(t_e+\sigma) A_{j,i_\sigma} U_{v_\sigma}\qquad(\sigma=-1,0,1). $$
Here $u$ is even and divisible by every prime divisor of $n$. All primes of $t_e$ and $t_e\pm1$ are at most $K$. On each line the only overlaps among the three factors are the activated primes of the displayed coordinate in $A$ and $U$. This follows from the unit conditions, the disjoint prime groups, and the fact that $M$ includes all nonreserved primes of every $A_{j,i}$.

For the central word, the prime powers $q^5$ and $q^{22}$ are multiplied and then squared. This changes the divisor-count factor from $11\cdot45$ to $55$. For either outer word the correction concerns ordinary divisor counts. The two corrections are
$$ \frac{2(5+22)+1}{(2\cdot5+1)(2\cdot22+1)}=\frac{1}{9},\qquad \frac{7+6+1}{(7+1)(6+1)}=\frac{1}{4}. $$
Using Lemma 1 and multiplying all factors therefore gives
$$ \frac{\tau(nu^2)}{N}=A_*a\,3^{a_e+r_0+c_{v_0}-2k_0}, $$
$$ \frac{\tau(n(u^2-1))}{N}=B_*b\,2^{b_e+r_-+r_++c_{v_-}+c_{v_+}-2(k_-+k_+)}. $$
The second line uses pairwise coprimality of $n,u-1,u+1$. Both exponents vanish by Lemma 2. This gives the fixed counts $D_1=NA_*a$ and $D_0=NB_*b$ and their claimed difference. The successful edge may vary with $y$, but all finitely many candidate central values increase without bound. This proves the theorem.

---

## 16. Checks on the construction and references

**Fixed parameters.** The incidence system is chosen first. Only finitely many independent prime conditions are used to fix the steps. Once these are fixed, a positive $\epsilon$ is chosen for the smooth translates. Only then does $K$ grow. In each use of the sieve the coefficients are fixed before its interval grows. The mean square bound, with an absolute constant, is what permits the last application to have very large coefficients.

**Sources of the constants.** The first six rows give the separate factors. The last corrects for overlap. The outer column includes both neighbors together.

| Source | Central quotient | Outer quotient |
| --- | --- | --- |
| Template positions | $5^{d-1}3^{a_e}$ | $2^{b_e}$ |
| Reserved parts of letters | $11^P$ | $8^{2P}$ |
| Residuals of letters | $3^{r_0}$ | $2^{r_-+r_+}$ |
| Active and supplementary powers | $45^{mF}$ | $7^{2mF}$ |
| Extra private powers | $a$ | $b$ |
| Residuals of words | $3^{c_{v_0}}$ | $2^{c_{v_-}+c_{v_+}}$ |
| Overlap correction | $3^{-2k_0}$ | $2^{-2(k_-+k_+)}$ |

**References and attribution.** The question is OEIS A085044 [4], in the formulation on LeftToSolve [5]. The proof uses the finite-complexity prime patterns theorem of Green and Tao and its subsequent unconditional development. The version invoked directly is [2, Theorem 1.6]. The shared factors, finite covering and concentration method in [3], especially the split case and Appendix A, inspired our approach. Here the two parity constraints are handled by the labeled incidence system, and the extra density of smooth translates supplies the two simultaneous exponent guesses.

[1] Ben Green and Terence Tao. Linear equations in primes. Annals of Mathematics 171 (2010), 1753-1850. [Paper](https://arxiv.org/abs/math/0606088)

[2] Terence Tao and Joni Teräväinen. Quantitative bounds for Gowers uniformity of the Möbius and von Mangoldt functions. Theorem 1.6. [Paper](https://arxiv.org/abs/2107.02158)

[3] Qi-Yang Zheng. Equal divisor counts at an integer and a quadratic polynomial value. Hexagon Math 2612.04318v1 (2026). [Preprint](https://hexagonmath.org/pdf/2612.04318v1)

[4] OEIS Foundation. [Sequence A085044](https://oeis.org/A085044)

[5] LeftToSolve. [Problem statement and contributions](https://lefttosolve.com/p/oeis-a085044)
-/

/-- Finite covering. The word roles are 0 (center), 1 (left) and 2 (right).
A true type indicates a central letter. The assignments s precede the counts c. -/
def H1 : Prop :=
  ∀ n C L : ℕ, 0 < n →
  ∃ m W : ℕ, 2 ≤ m ∧ 2 ≤ W ∧ L ≤ m * W ∧ L ≤ W^m ∧
  ∃ (I : Fin W → ℕ) (ρ : (Fin m → Fin W) → ℕ) (κ : Fin m → Fin W → Bool),
    Function.Injective I ∧ (∀ i, 0 < I i) ∧
  ∀ μ : ℕ, Nat.log2 (W^m) ≤ μ → μ ≤ 4 * Nat.log2 (W^m) →
  ∀ R : Fin m → Fin W → ℕ, (∀ j i, R j i ≤ 2 * (m * W)^4) →
  ∃ s : (Fin m → Fin W) → Fin m → ℕ, (∀ v j, s v j ≤ (10 * m * W)^6) ∧
  ∀ c : (Fin m → Fin W) → ℕ,
    (∑ v, (Nat.dist (c v) μ)^2) ≤ C * W^m * Nat.log2 (W^m) →
  ∃ (j : Fin m) (x y z : Fin m → Fin W) (h t a b : ℕ),
    0 < h ∧ 2 ≤ t ∧ (∀ i, i ≠ j → x i = y i) ∧ (∀ i, i ≠ j → y i = z i) ∧
    I (x j) = h * (t - 1) ∧ I (y j) = h * t ∧ I (z j) = h * (t + 1) ∧
    ρ x = 1 ∧ ρ y = 0 ∧ ρ z = 2 ∧
    κ j (x j) = false ∧ κ j (y j) = true ∧ κ j (z j) = false ∧
    Nat.Coprime n (t - 1) ∧ Nat.Coprime n (t + 1) ∧ Even t ∧
    (n * t^2).divisors.card = n.divisors.card * 5^31 * 3^a ∧
    (t - 1).divisors.card * (t + 1).divisors.card = 2^b ∧
    2 * s y j = a + R j (y j) + c y ∧
    2 * (s x j + s z j) = b + R j (x j) + R j (z j) + c x + c z

/-- Arithmetic realization. The shared-increment identity and the two count
formulas hold on an arbitrary finite alphabet, for any assignment of roles. -/
def H2 : Prop :=
  ∃ C L : ℕ, ∀ m W n : ℕ, 2 ≤ m → 2 ≤ W → L ≤ m * W → L ≤ W^m → 0 < n →
  ∀ (I : Fin W → ℕ) (ρ : (Fin m → Fin W) → ℕ) (κ : Fin m → Fin W → Bool),
    Function.Injective I → (∀ i, 0 < I i) →
  ∀ A B : ℕ, Odd A → 0 < B →
  ∃ μ : ℕ, Nat.log2 (W^m) ≤ μ ∧ μ ≤ 4 * Nat.log2 (W^m) ∧
  ∃ R : Fin m → Fin W → ℕ, (∀ j i, R j i ≤ 2 * (m * W)^4) ∧
  ∀ s : (Fin m → Fin W) → Fin m → ℕ, (∀ v j, s v j ≤ (10 * m * W)^6) →
  ∃ c : (Fin m → Fin W) → ℕ,
    (∑ v, (Nat.dist (c v) μ)^2) ≤ C * W^m * Nat.log2 (W^m) ∧
  ∃ G : (Fin m → Fin W) → Fin m → ℕ, (∀ v j, 0 < G v j) ∧
    (∀ v w j, (∀ i, i ≠ j → v i = w i) →
      I (v j) * G v j + I (w j) = I (w j) * G w j + I (v j)) ∧
    (∀ v j, Nat.Coprime (G v j) n ∧ Nat.Coprime (G v j) (I (v j))) ∧
    (∀ v j, ρ v = 0 → κ j (v j) = true →
      ((G v j)^2).divisors.card * 3^(2 * s v j) =
        (11^((10 * m * W)^6 * W^(m-1)) * 45^(m * (10 * m * W)^6)) * A *
          3^(R j (v j) + c v)) ∧
    (∀ v j, ρ v ≠ 0 → κ j (v j) = false →
      (G v j).divisors.card * 2^(2 * s v j) =
        (8^((10 * m * W)^6 * W^(m-1)) * 7^(m * (10 * m * W)^6)) *
          (if ρ v = 1 then B else 1) * 2^(R j (v j) + c v))

/-- The positive coefficients can be fixed before seeing any residual count. -/
lemma positive_pair {X Y : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (hc : Nat.Coprime X (2 * Y)) :
    ∃ A B : ℕ, Odd A ∧ 0 < B ∧ X * A = Y * B + 1 := by
  obtain ⟨a, _, ha⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc (by omega)
  have hh := Nat.mod_add_div (X * a) (2 * Y)
  rw [ha] at hh
  have he : X * (a + 2 * Y) = Y * (2 * (X * a / (2 * Y) + X)) + 1 := by
    calc
      _ = X * a + X * (2 * Y) := mul_add _ _ _
      _ = 1 + 2 * Y * (X * a / (2 * Y)) + X * (2 * Y) := by rw [hh]
      _ = _ := by ring
  have ho : Odd (X * (a + 2 * Y)) := by
    rw [he]
    exact ⟨Y * (X * a / (2 * Y) + X), by ring⟩
  exact ⟨_, _, (Nat.odd_mul.mp ho).2, by positivity, he⟩

/-- The two bases governing the counts have disjoint prime supports. -/
lemma correctors (P D : ℕ) :
    ∃ A B : ℕ, Odd A ∧ 0 < B ∧
      5^31 * (11^P * 45^D) * A = (8^P * 7^D)^2 * B + 1 := by
  apply positive_pair (by positivity) (by positivity)
  apply Nat.Coprime.mul_right
  · exact (Nat.Coprime.pow_left 31 (by decide : Nat.Coprime 5 2)).mul_left
      (((by decide : Nat.Coprime 11 2).pow_left P).mul_left
        ((by decide : Nat.Coprime 45 2).pow_left D))
  · apply Nat.Coprime.pow_right
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.pow_left
      exact ((by decide : Nat.Coprime 5 8).pow_right P).mul_right
        ((by decide : Nat.Coprime 5 7).pow_right D)
    · apply Nat.Coprime.mul_left
      · apply Nat.Coprime.pow_left
        exact ((by decide : Nat.Coprime 11 8).pow_right P).mul_right
          ((by decide : Nat.Coprime 11 7).pow_right D)
      · apply Nat.Coprime.pow_left
        exact ((by decide : Nat.Coprime 45 8).pow_right P).mul_right
          ((by decide : Nat.Coprime 45 7).pow_right D)

lemma consecutive {h t X Y Z : ℕ} (hh : 0 < h) (ht : 2 ≤ t)
    (hxy : h * (t - 1) * X + h * t = h * t * Y + h * (t - 1))
    (hyz : h * t * Y + h * (t + 1) = h * (t + 1) * Z + h * t) :
    (t - 1) * X + 1 = t * Y ∧ t * Y + 1 = (t + 1) * Z := by
  have hx : (t - 1) * X + t = t * Y + (t - 1) := by
    apply Nat.mul_left_cancel hh
    simpa only [mul_add, mul_assoc] using hxy
  have hz : t * Y + (t + 1) = (t + 1) * Z + t := by
    apply Nat.mul_left_cancel hh
    rw [mul_add, mul_add h (_ * Z), ← mul_assoc, ← mul_assoc]
    exact hyz
  omega

lemma center_count {n t Y T A a s r : ℕ}
    (hc : Nat.Coprime (n * t^2) (Y^2))
    (ht : (n * t^2).divisors.card = n.divisors.card * 5^31 * 3^a)
    (hg : (Y^2).divisors.card * 3^(2 * s) = T * A * 3^r)
    (hs : 2 * s = a + r) :
    (n * (t * Y)^2).divisors.card = n.divisors.card * (5^31 * T * A) := by
  rw [mul_pow, ← mul_assoc, hc.card_divisors_mul, ht]
  apply Nat.mul_right_cancel (pow_pos (by decide : 0 < (3 : ℕ)) (2 * s))
  rw [mul_assoc _ (Y^2).divisors.card, hg, hs, pow_add]
  ac_rfl

lemma outer_count {p q X Z T B b s d r w : ℕ}
    (hp : Nat.Coprime p X) (hq : Nat.Coprime q Z)
    (ht : p.divisors.card * q.divisors.card = 2^b)
    (hx : X.divisors.card * 2^(2 * s) = T * B * 2^r)
    (hz : Z.divisors.card * 2^(2 * d) = T * 2^w)
    (hs : 2 * (s + d) = b + r + w) :
    (p * X).divisors.card * (q * Z).divisors.card = T^2 * B := by
  rw [hp.card_divisors_mul, hq.card_divisors_mul]
  apply Nat.mul_right_cancel (pow_pos (by decide : 0 < (2 : ℕ)) (2 * (s + d)))
  calc
    _ = (p.divisors.card * q.divisors.card) *
          (X.divisors.card * 2^(2 * s)) * (Z.divisors.card * 2^(2 * d)) := by
      rw [mul_add, pow_add]
      ac_rfl
    _ = _ := by
      rw [ht, hx, hz, hs, pow_add, pow_add, sq]
      ac_rfl

lemma finish_counts {n l u r D E : ℕ} (hn : 0 < n) (hl : 0 < l)
    (hu : Even u) (hl' : l + 1 = u) (hr' : u + 1 = r)
    (cl : Nat.Coprime n l) (cr : Nat.Coprime n r)
    (dc : (n * u^2).divisors.card = n.divisors.card * D)
    (do' : l.divisors.card * r.divisors.card = E) (de : D = E + 1) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  have hodd : Odd l := by
    obtain ⟨a, ha⟩ := hu
    exact ⟨a - 1, by omega⟩
  have clr : Nat.Coprime l r := by
    rw [show r = 2 + l by omega, Nat.coprime_add_self_right, Nat.coprime_two_right]
    exact hodd
  have heq : n + n * (l * r) = n * u^2 := by
    rw [← hr', ← hl']
    ring
  have hr : 0 < r := by omega
  refine ⟨n * (l * r), Nat.succ_le_of_lt (by positivity), ?_⟩
  rw [heq, dc, (cl.mul_right cr).card_divisors_mul, clr.card_divisors_mul, do', de]
  ring

/-- The argument actually handles every positive n. The mathematical proofs
of the two hypotheses are in the accompanying text. -/
theorem all_positive (cover : H1) (realize : H2) (n : ℕ) (hn : 1 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  obtain ⟨C, L, hreal⟩ := realize
  obtain ⟨m, W, hm, hW, hL, hV, I, ρ, κ, hi, hp, hc⟩ := cover n C L hn
  let F := (10 * m * W)^6
  let P := F * W^(m-1)
  let D := m * F
  obtain ⟨A, B, hA, hB, hAB⟩ := correctors P D
  obtain ⟨μ, hμ, hμ', R, hR, hgs⟩ := hreal m W n hm hW hL hV hn I ρ κ hi hp A B hA hB
  obtain ⟨s, hs, hgood⟩ := hc μ hμ hμ' R hR
  obtain ⟨c, hcb, G, hg, hstep, hgcd, hctr, hout⟩ := hgs s hs
  obtain ⟨j, x, y, z, h, t, a, b, hh, ht, hxy, hyz, hix, hiy, hiz, rx, ry, rz,
    kx, ky, kz, cnx, cnz, het, hta, htb, hec, heo⟩ := hgood c hcb
  have ex := hstep x y j hxy
  have ez := hstep y z j hyz
  rw [hix, hiy] at ex
  rw [hiy, hiz] at ez
  obtain ⟨hl, hr⟩ := consecutive hh ht ex ez
  have cx : Nat.Coprime (t - 1) (G x j) := by
    apply Nat.Coprime.of_dvd_left _ (hgcd x j).2.symm
    rw [hix]
    exact dvd_mul_left _ _
  have cy : Nat.Coprime t (G y j) := by
    apply Nat.Coprime.of_dvd_left _ (hgcd y j).2.symm
    rw [hiy]
    exact dvd_mul_left _ _
  have cz : Nat.Coprime (t + 1) (G z j) := by
    apply Nat.Coprime.of_dvd_left _ (hgcd z j).2.symm
    rw [hiz]
    exact dvd_mul_left _ _
  have cc : Nat.Coprime (n * t^2) ((G y j)^2) :=
    ((hgcd y j).1.symm.mul_left (cy.pow_left 2)).pow_right 2
  have hx := hout x j (by omega) kx
  have hz := hout z j (by omega) kz
  rw [if_pos rx] at hx
  rw [if_neg (show ρ z ≠ 1 by omega), mul_one] at hz
  have dc := center_count cc hta (hctr y j ry ky) (by
    rw [hec, add_assoc])
  have do' := outer_count cx cz htb hx hz (by
    rw [heo]
    ac_rfl)
  exact finish_counts hn (Nat.mul_pos (by omega) (hg x j)) (het.mul_right _)
    hl hr (cnx.mul_right (hgcd x j).1.symm) (cnz.mul_right (hgcd z j).1.symm) dc do' hAB

theorem main : H1 → H2 → OMA.R_oeis_a085044_R1.H3 := by
  intro cover realize n hn _
  exact all_positive cover realize n hn

end OMA.R_oeis_a085044_R1_H3_R2
