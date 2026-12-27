import OMAStatements.S_oeis_a086550

-- Reduction oeis-a086550.R2 of A086550: Smallest k such that tau(k) - tau(k-1) = n, where tau(k) = number of divisors of k, or 0 if no such number exists.
-- Credit: @Cameron-Lyons
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a086550_R2

-- Source: https://oeis.org/A086550 (Amarnath Murthy)
-- Credit: @JeremyDevs for the Lean statement.
-- Source: https://lefttosolve.com/p/oeis-a086550 for the earlier approaches.
-- Source: https://hexagonmath.org/pdf/2612.03710v1 and https://hexagonmath.org/pdf/2612.04318v1
-- Credit: Qi-Yang Zheng for the earlier shared-factor and finite covering methods.
-- Source: https://arxiv.org/abs/2107.02158 (Tao and Teräväinen, Theorem 1.6)

/-
This is a reduction with a proposed written proof of both hypotheses.
The hypotheses H1 and H2 are open as Lean problems. See Sections 25 and
26 for the precise interface with the formal code. The formal deduction
includes the bounded-to-unbounded matching argument, both directions of
nonzero difference with fixed divisor counts and the original zero case.
The separate cubic_identity lemma checks the identity underlying H1.

# Every integer as a difference of consecutive divisor counts

Write $\tau(x)$ for the number of positive divisors of a positive integer $x$. Amarnath Murthy’s sequence A086550 [5] asks for the first occurrence of each nonnegative difference $\tau(k)-\tau(k-1)$, recording zero if the difference is absent.

## 1. The result

**Theorem.** For every nonzero integer $n$ there are fixed positive integers $D_+,D_-$ with $D_+-D_-=n$ and infinitely many integers $k>1$ such that
$$ \tau(k)=D_+,\qquad \tau(k-1)=D_-. $$

The difference zero occurs at $k=3$. This suffices for the existence question, including the zero case in the formal statement. Heath-Brown [4] proved infinitude for the zero difference.

**Stronger form.** For each integer $h\geq0$ there are positive integers $A,B$ with $\gcd(A,2B)=1$ and $B$ even. For every positive odd $a$ and positive $b$, infinitely many $k$ have the two counts $2^h Aa,2^h Bb$ in that order.

**Idea.** Take $k$ to be a fixed prime power times a square. A cubic identity makes the preceding integer a product of three simple quotients. We construct a finite family of such identities. A sieve leaves counts of distinct prime divisors to determine, one for each factor. Shared factors let us adjust the predicted counts separately on many representations. The construction guarantees a representation with both predictions correct.

The delicate point is parity. One type of overlap changes a divisor count by a factor of four. A different prescription, in which a denominator cancels two powers of a prime, gives a separate bit at each chosen triple. Sections 4–12 construct the incidence system and these bits. Sections 13–18 fix the prime powers. Sections 19–23 prove the sieve estimate and combine the counts.

This is a proposed proof, subject to independent review. It uses the theorem on simultaneous primes in finite systems of linear forms [1]. Section 24 discusses earlier work. Sections 25–26 explain the accompanying Lean reduction.

---

## 2. A cubic identity

Write $n=2^h r$ with $h\geq0$ and $r$ odd, allowing $r<0$. We will choose an odd prime $l$ and use $C=l^{2^h-1}$. Thus $C=1$ when $n$ is odd. Only $h$ is needed until we choose $a,b$ in Section 19. All logarithms are natural unless a base is specified.

For nonzero integers $R,S,T$ with $T=R+S$, let
$$ Q=R^2+RS+S^2. $$
The sum of $R^2,S^2,T^2$ is $2Q$, and the sum of their pairwise products is $Q^2$. It follows that
$$ (H-R^2)(H-S^2)(H-T^2)=H(H-Q)^2-(RST)^2. $$

For positive integers $G,y$, take
$$ H=CG^2 y^2,\qquad U=\frac{G(H-Q)}{RST},\qquad k=C(yU)^2. $$
We will ensure that $U$ is an integer, that $l$ does not divide $yU$ if $h>0$, and that $y$ is sufficiently large. The identity then gives
$$ k-1=\prod_{V\in\{R,S,T\}}\frac{H-V^2}{V^2}. $$
Here the three positions are counted individually. Their absolute values in our application are distinct. Only the product of the quotients needs to be integral.

**Two kinds of factor counts.** For a prime $q$, write $\nu_q$ for the exponent of $q$, using the absolute value for negative integers and subtraction for quotients. A prime appearing once in $yU$ supplies a factor $3$ in the divisor count of its square. A prime appearing once in $k-1$ supplies a factor $2$. In $k$ the fixed coefficient contributes $2^h$. Our aim is to arrange the two counts, after division by $2^h$, as $Aa$ and $Bb$ with $A$ a product of powers of $3,5$ and $B$ an even product of powers of $2,7$. Then $Aa-Bb=r$ has solutions with positive $a,b$ and $a$ odd.

---

## 3. The finite system we need

Use a sufficiently large integer $d$ and put
$$ L=\lfloor d^{3/4}\rfloor,\qquad m=d^2,\qquad J=\lceil d^{5/8}\rceil. $$
All vector spans are rational unless a finite field is specified. We work with integral rows. A row vector $v$ denotes the linear form $v(X)=v\cdot X$. We call the selected rows vertices. Each vertex has one of three roles and one index $i$ between 1 and $m$.

A plane consists of $m$ triples $(R_i,S_i,T_i)$ of vertices, one at each index, with $T_i=R_i+S_i$. The first two rows are independent and span the same two-dimensional space for all $i$. The polynomial $Q=R_i^2+R_iS_i+S_i^2$ is also independent of $i$. The $3m$ vertices in one plane are distinct. A triple will be called an edge. Different planes can share vertices.

**Separation property.** Fix an edge $(R,S,T)$. Look at all other edges containing $R$ or $S$. In an edge containing $R$ take its second row, and in an edge containing $S$ take its first row. Together with $R,S$ these rows are independent. The only vertices in their span are those from the planes of the listed edges and the original edge, including all their rotations. No other selected plane has two of its vertices in this span.

If there are $t$ planes, $E=mt$ edges and $V$ vertices, we need
$$ V\ll E/L,\qquad \log(E+V)=O(d\log^2 d). $$
All constants implied by these estimates are absolute. We will also require two coordinates in which every plane projects injectively and the entries in those coordinates are bounded by $\exp(O(\log^2 d))$. Two other coordinates, called tags, control the small primes. We next prove existence with all these properties.

**Why use planes?** The factor $H-Q$ is shared across the $m$ triples of a plane. The factors $H-V^2$ can instead be shared across planes, through common rows. The estimate for $V$ makes a union bound over vertex labels possible. The separation property lets a congruence at a special prime affect only a prescribed configuration of edges, apart from changes we can charge to single vertices.

---

## 4. Many rotations with integral coordinates

Put $\zeta=\exp(i\pi/3)$. The ring $\mathbb{Z}[\zeta]$ has norm $|r+s\zeta|^2=r^2+rs+s^2$. It is Euclidean for this norm, by rounding both coordinates of a quotient with errors at most $1/2$. Each prime $p\equiv1$ modulo $3$ splits into two distinct conjugate factors of norm $p$. Indeed the polynomial $X^2-X+1$ has two distinct roots over $\mathbb{F}_p$ by cyclicity of the multiplicative group. The two evaluation kernels in the ring have index $p$ and are principal. Conjugation interchanges them.

Choose $s=\lceil 40\log_2 d\rceil$ such primes in $[d^{10},d^{11}]$, possible by the prime number theorem in fixed progressions. Let $P$ be their product. For each prime take one of the two conjugate factors. The $2^s$ possible products $\lambda$ have norm $P$, and no two are associates by unique factorization.

Each lattice $\lambda\mathbb{Z}[\zeta]$ has index $P$. At every $p\mid P$ it reduces to a line $s'=a_pr'$ in coordinates $(r',s')$, with $a_p$ a root of $1+a_p+a_p^2=0$. Neither coordinate nor their sum vanishes on a nonzero point of this line. These line conditions describe the whole lattice by equality of indices. Hence fixing any one of $r',s',r'+s'$ leaves the other coordinate in one class modulo $P$.

Given any column parameter $z\in\mathbb{Z}[\zeta]$, write $\lambda z=r_\lambda+s_\lambda\zeta$. The three entries are $r_\lambda,s_\lambda,r_\lambda+s_\lambda$. Changing $\lambda$ rotates the first two entries by a rational map preserving the norm. Applying the same change in each column gives precisely the row identities in Section 3. We will select $m$ rotations with angles very close to one another.

Explicitly, write $\lambda_j/\lambda_i=a+b\zeta$ with $a,b$ rational. Multiplication takes a column $(r,s)$ to
$$ (ar-bs,\ br+(a+b)s). $$
The determinant is $a^2+ab+b^2=1$. These formulas hold simultaneously in every column. Thus they relate the rows as linear forms in the same vector of variables. The rotations preserve the entire polynomial $Q$, which is essential when we later substitute integers satisfying congruences.

---

## 5. Two fixed columns

We can choose a single $z_0$ so that for a positive absolute fraction of the $\lambda$ the three entries at $z_0$ are nonzero and squarefree in absolute value, and
$$ Q_0=P|z_0|^2>1 $$
is squarefree. The entries in each such triple are pairwise coprime, since any shared prime would divide both coordinates and its square would divide $Q_0$.

To prove the assertion, fix $\lambda$ and take $z_0$ in a disk of radius tending to infinity, with $d$ fixed. At $q\nmid P$ the change of coordinates modulo $q^2$ is invertible. Requiring all three entries and the norm to avoid divisibility by $q^2$ has density $1-O(q^{-2})$. For the norm this follows by factoring in the ring of Section 4. Divisibility by $q^2$ puts a point in $q\mathbb{Z}[\zeta]$ or in one of at most two lattices given by the square of a prime factor above $q$. Each has index $q^2$. The local density is positive even at $2,3$, as $(1,1)$ shows.

At $q\mid P$ take $z_0$ a unit modulo $q$ in the ring. The density is $(1-1/q)^2$ and then no entry is divisible by $q$, while $q$ divides the norm exactly once. The product of all these local densities is bounded below by an absolute positive constant, since $\sum_{q\mid P}1/q=o(1)$.

For any finite set of primes the density follows by the Chinese remainder theorem. For the tail, let $X$ bound $|\lambda z_0|$. With $P$ fixed the number of points is of order $X^2/P$. For each linear entry the excluded proportion for primes above $W$ is $O_P(1/W+X^{-1/2})$ by counting multiples of $q^2$ in a box, excluding the zero lines. For the norm each lattice above has spacing $q$, hence $O(X^2/q^2)$ nonzero points for $q\leq X$, and none beyond. Let $X$ and then $W$ tend to infinity.

The lower bound for the density is uniform in large $d$. Outside a fixed finite set of primes the factors for $q\nmid P$ are bounded below by $1-c/q^2$ with an absolute $c$. The finite exceptional factors are positive constants. The error in the tail estimate may depend on $P$, since the density limit is taken for fixed $d$.

---

## 6. Tags and random columns

Averaging Section 5 over $\lambda$ proves the assertion. We may avoid any fixed finite set of lines in choosing $z_0$. In particular all absolute first entries, taken over the three roles and all selected indices, may be assumed distinct. Indeed each of the three coordinate functionals is the first-coordinate functional composed with multiplication by a unit, up to sign. An identity between two such functionals after rotation would make the two products associates or give the same role and index.

Partition the circle into $O(d^{10})$ arcs of length at most $d^{-10}$. Since $2^s\geq d^{40}$, some arc contains at least $m$ good choices. Keep $m$ and index them by $i$. Use $z_0,\zeta z_0$ as the first two columns. For $\lambda_i z_0=r_i+s_i\zeta$ the tags for the three roles are
$$ (r_i,-s_i),\qquad (s_i,r_i+s_i),\qquad (r_i+s_i,r_i). $$
They are primitive, pairwise nonproportional over all $3m$ labels, and the first two in a triple have determinant $Q_0$. All planes project bijectively onto the rational tag space. On any one plane a given tag determines exactly one vector. Distinct vertices in the whole system are nonproportional, since any proportional tags must coincide and the scalar must then equal one.

Set $M=P^3 d^{100}$ and $N=(2M+1)^d$. The remaining $d$ columns are sampled independently. In each, take $(u,v)$ the coordinates of $\lambda_1 z$, with probability proportional to
$$ D(u,v)=\max(|u|,|v|,|u+v|) $$
on its lattice with $D\leq M$. The same $z$ gives all other indices in the column. We require that every rotated entry be in $[-M,M]$. We also require that the first two random columns give a nonzero determinant for the first and second rows. This determinant condition is invariant under the rotations. We call these requirements the range conditions.

More formally a sample consists of $d$ choices of $z$ together with the two fixed columns. Reading across all columns at a given rotation produces the three rows of the edge. Two occurrences of the same row, including the tags, are a single vertex throughout. The first two random columns serve later to distinguish the enlarged planes in Section 14.

---

## 7. Distribution of the sampled planes

For any fixed $u$ with $|u|\leq M$, the integral of $D(u,v)$ in $v$ over $D\leq M$ is $M^2$. For $u\geq0$ this is $u^2+2\int_u^M t\,dt$, and reflection handles negative $u$. By symmetry the same holds fixing any one of the three entries. Summing along a lattice line of step $P$ gives $M^2/P+O(M)$ by the piecewise linear formula. Thus the normalizing sum for a column is
$$ (2M+1)(M^2/P+O(M)). $$

Changing the index changes $D$ by $O(d^{-10} M)$ in the box. A boundary strip of that width has probability $O(d^{-10}+P/M)$, by summing over one of the three entries near its extremal values. This one strip controls all rotations. For any index and role, the probability of a specified entry together with staying in range is at most
$$ (1+O(d^{-10}+P/M))/(2M+1). $$
Indeed in the rotated lattice the line sum is bounded by the previous sum plus the weight error on $O(M/P+1)$ points. Two specified entries at one index determine the column, with probability at most $cP/M^2$ for an absolute $c$. The first column is nonzero since the weight at zero is zero. There are $O(M)$ collinear choices for the second, so the determinant fails with probability $O(P/M)$.

Consequently the range conditions hold with probability $1-o(1)$. With these conditions imposed as events, the probability of a specified vertex at a fixed label is at most $(1+o(1))/N$. The probability of a specified pair of rows at one index is at most
$$ \Delta=(cP/M^2)^d. $$
All these estimates refer to the sampling before imposing any additional conditions. We use the marginal bound for neighbors sharing one vertex and the much smaller pair bound to control unwanted linear relations.

The power $d$ in these bounds matters. For example the relative cost of imposing all $d$ entries at one vertex is at most $(1+O(d^{-10}+P/M))^d=1+o(1)$ times the cost for a uniform random row in the box. Using an arbitrary distribution with a constant loss in each column would not suffice.

---

## 8. Selecting planes by a quadratic form

Take a prime $\ell$ between $M^{1000L}$ and $2M^{1000L}$. Independently of the samples, choose one uniform quadratic form $\mathcal{B}$ in the $d$ random coordinates over $\mathbb{F}_\ell$. We use the same form for all planes. A plane is retained provisionally if the range conditions hold and the form vanishes identically on the span of its first two rows in the random coordinates. We always omit the tags when applying $\mathcal{B}$.

For sets of at most $40L+10$ bounded random rows, rank over $\mathbb{F}_\ell$ equals rank over the rationals, since $j!M^j$ bounds every minor of order $j$ and is smaller than $\ell$. The determinant condition gives rank two. In a basis starting with those two directions, vanishing of the restricted form fixes exactly three coefficients to zero. The probability is $\ell^{-3}$.

Sample independently with replacement
$$ K_*=\lfloor L N \ell^2\rfloor $$
planes before the test. One has $\log M=O(\log^2 d)$ and $\log\ell=o(\log N)$. The expected number retained is $(1-o(1))LN/\ell$. Every possible vertex on these planes has a nonzero random part and satisfies $\mathcal{B}=0$. The expected total number of such available tagged vertices is at most $3mN/\ell$ by linearity of expectation.

**Neighbors of a root.** Fix one sample passing the test, its rows, and an index $i$ of its distinguished edge $(R,S,T)$. Expose further samples meeting $R$ or $S$ at this same index. The tag condition makes other indices impossible. Each meeting specifies one vertex of the new sample. Take its companion, the other one of the first two rows, as a new direction if independent of the preceding random rows. We next show that, with high probability, all the required directions are independent and their span contains only the intended vertices.

At the root the two directions cost three zero coefficients. Each independent companion will cost two more. This difference explains the factor $\ell^2$ in $K_*$. The relations that we do not impose leave enough free coefficients to exclude accidental vertices, as shown in Section 10.

---

## 9. Counting the neighboring planes

We count ordered lists of distinct additional sample indices in the provisional system. The root is fixed as in Section 8. In estimating any specified list, condition only on the sampled rows so far and on the stated restrictions of the quadratic form. Do not condition on failures of other samples. In a basis beginning with the two original rows and the independent companions, the required zero coefficients are the diagonal coefficients and those cross terms joining the two original rows or joining a companion to its specified original row.

For an independent addition, specifying which original row to meet costs a probability at most $(1+o(1))/N$ for the match, by Section 7. Exactly two more coefficients must vanish, at cost $\ell^{-2}$. Including the choices of row and sample index, the expected number of ordered independent lists of length $j$ is at most $(3L)^j$ for $j\leq30L$. Any such collection can be ordered in $j!$ ways, since a companion is required to be independent of the root and of all others. In particular, an independent addition never meets both original rows. The probability of a collection of size $30L$ is at most $(3L)^{30L}/(30L)!$, exponentially small in $L$.

A span of dimension $b$ contains at most $(2M+1)^b$ bounded random rows by projection to $b$ independent coordinates. After at most $30L$ independent additions, a dependent companion, even ignoring its quadratic test, costs in total at most
$$ 2 K_* (2M+1)^{30L+2}\Delta. $$
Here the matched row and the candidate companion specify a pair. This bound times $\sum_{j\leq30L}(3L)^j$ is $o(1/m)$, since its logarithm is at most
$$ -d\log(M/P)+O(d+L\log M+L\log L). $$
Any dependent family admits an ordering with an independent initial segment followed by a dependent addition. A repeated root plane is included in this estimate. Thus, outside the stated exceptional events, all neighboring planes give an independent family, and the span of the full tagged rows maps injectively onto the span of their random parts.

---

## 10. Excluding extra vertices

Consider an independent list from Section 9. Its basis in the random coordinates has the two root directions and at most $30L$ companions. The constrained cross terms of $\mathcal{B}$ form the edges of a tree, consisting of the two root directions joined together, with each companion attached to one of them.

For a vector in the span outside the planes corresponding to these edges, some two nonzero coordinates belong to a pair with a free cross term. Otherwise its support is a clique of this tree, contained in a single edge. The conditional probability that such a vector is a zero of $\mathcal{B}$ is exactly $1/\ell$, by varying that free coefficient. Membership in each of these spans agrees over the rationals and the finite field by the minor bound in Section 8. Thus the probability of an extra bounded nonzero isotropic vector outside the indicated planes in any such span is at most
$$ \sum_{j\leq30L} (3L)^j(2M+1)^{30L+2}/\ell=o(1/m). $$

For the full tagged rows, a vertex in the span whose random part lies on a listed plane must belong to that plane by injectivity. Its tag determines one of the designated $3m$ rows. Finally, an unlisted sampled plane with two vertices in the full span would have both independent random rows there. The bound for this event is
$$ \sum_{j\leq30L}(3L)^j K_* (2M+1)^{2(30L+2)}\Delta=o(1/m). $$
This follows as in Section 9, allowing two freely chosen bounded rows.

Take a union bound over the $m$ indices at each root. Discard roots failing any test. When a neighbor is removed, its plane intersects the remaining span only along the shared row, by independence. The only vertex there is that row. Thus removal preserves separation. The expected remaining number is $(1-o(1))LN/\ell$. Subtract $L/(6m)$ times the number of available vertices in Section 8. The expectation stays positive, so a realization has $t>0$ planes and $V\leq6mt/L$. The upper bound $t\leq K_*$ gives the size estimate in Section 3.

---

## 11. Assigning the center weights and parity bits

Give the $m$ indices fixed weights $w_i$ spread as evenly as possible over the integers $0,\ldots,4J$. Give each vertex of first role the weight of its index and all others weight zero. We use the notation $w_v$ for these vertex weights. Each edge at index $i$ has total weight $w_i$.

There exist bits $\epsilon_e$ on the base edges with the following property. Give every vertex a bit $b_v$, and give every plane an integer $u$ in $[0,4J]$. At least $c_1 E/J$ edges have both
$$ w_i=u,\qquad \epsilon_e=b_R+b_S+b_T\quad\mathrm{in}\ \mathbb{F}_2, $$
where $u$ is the label of the plane of the edge and $c_1>0$ is an absolute constant.

Indeed for fixed labels there are at least $E/(6J)$ eligible weights for large $d$, counting the edges with these weights. Choose the bits of the edges independently and uniformly. The probability of fewer than a quarter of those edges matching is at most $\exp(-cE/J)$ by the elementary binomial lower tail bound. The logarithm of the number of assignments is at most
$$ V\log 2+t\log(4J+1)=o(E/J), $$
using $L/J\to\infty$ and $m/(J\log J)\to\infty$. The union bound proves the assertion.

The exponential estimate is effective here because $V/(E/J)\ll J/L$ and $t\log(4J+1)/(E/J)=O(J\log J/m)$. Both vanish as $d$ grows. We now realize the edge bits in the divisor counts. It is harmless to add a bit at a vertex to all incident edge bits. Such changes can always be included in the arbitrary assignment $b_v$. Section 12 constructs the independent edge bits before these vertex changes.

At an edge $e$ we will arrange for the actual parity of the correction to be $\epsilon_e$ plus the three vertex bits. A later enlargement will preserve this equality, even though the labels on the new vertices can vary between copies.

---

## 12. A prime for each selected bit

For every base edge $e=(R,S,T)$ with $\epsilon_e=1$ reserve a different sufficiently large prime $q$. We describe a local prescription for the vector $X$ and for $H$. Actual primes will be chosen in Section 15. At this prime require $H\equiv1$ modulo $q^3$. Give the following values to the rows modulo $q^3$.
$$ R=q,\qquad S=1+q^2,\qquad T=1+q+q^2. $$
At all other edges containing $R$ take $S'=1+q$, so $T'=1+2q$. At all other edges containing $S$ take $R'=1+q$, so $T'=2+q+q^2$. Section 3 gives independence of the specified rows.

At each plane containing $R$, the norm at these values is $1$ modulo $q$ and differs from $1$ by $q$ or $3q$ modulo $q^2$. At the remaining planes containing $S$ the norm is $3$ modulo $q$. In the other representations on these planes no row is $0,1,-1$ modulo $q$ for all sufficiently large $q$. To see this over the rationals, the starting pairs modulo $q$ correspond to $(0,1)$ or $(1,1)$. At norm $1$ the pairs having a component or sum $0,\pm1$ are exactly the unit rotations of $(0,1)$. At norm $3$ they are the unit rotations of $(1,1)$, since $\sqrt{3}$ is irrational. The list follows by substitution. The quotient of distinct chosen rotations cannot be a unit of the ring, by nonassociation. The finitely many rational inequalities persist at large primes.

We can avoid $0,\pm1$ at every vertex outside the specified span and avoid norm $1$ at all remaining planes. On the affine space of the prescriptions modulo $q$, each outside row is nonconstant. A norm is nonconstant over the rationals if its plane is outside the span, by positivity of the quadratic part in some free direction. These assertions persist at sufficiently large primes. Each forbidden polynomial removes at most its degree divided by $q$ of the space, by the polynomial root bound. Lift an allowed point to the full prescriptions by fixing the other coordinates and solving on an invertible minor. This works because the specified rows are independent.

---

## 13. Accounting at the parity primes

Assume $q\nmid CGy$ at the prime of Section 12. The exponent in $k-1$ is the sum of the exponents of $H-V^2$ at the three rows, less twice the sum of the exponents in the rows themselves. Only the specified vertex $R$ has positive row exponent, namely one.

| Edge at this prime | Numerator levels | Net exponent |
| --- | --- | --- |
| Distinguished edge | $0,2,1$ | $1$ |
| Other edge at $R$ | $0,1,1$ | $0$ |
| Other edge at $S$ | $1,2,0$ | $3$ |
| Another rotation there | $0,0,0$ | $0$ |

Any edge in a remaining plane has at most one vertex in the span of Section 12. It cannot contain $R$ or $S$. Thus at most one numerator has positive level and that level is one. All exponents of $k-1$ here are nonnegative and give divisor-count factors $1,2,4$.

Give a vertex a bit one at this prime if its numerator level is positive. The logarithm to base two of the divisor-count factor, modulo two, is the sum of the three bits plus an extra one exactly at the distinguished edge. This follows row by row from the table and the isolated-vertex observation. Summing over parity primes, write $\delta_e$ for the actual nonnegative base-two exponent contributed to the count at any edge $e$, and $z_v$ for the sum of the bits at $v$ modulo two. We have
$$ \delta_e\equiv\epsilon_e+z_R+z_S+z_T\pmod 2. $$

Let $\rho_v$ count primes having $v$ as the distinguished first row, and let $h_\pi$ count those whose distinguished first row is in plane $\pi$, with multiplicity. By the norm calculation, the contributions to $\tau((yU)^2)$ at an edge in $\pi$ multiply to $3^{h_\pi-\rho_R}$. Indeed $\nu_q(H-Q)=1$ on precisely the planes containing that first row. The denominator cancels it when the edge itself contains that row.

For example, at the distinguished edge $H-S^2$ has valuation two and $H-T^2$ valuation one. The denominator $R^2$ removes two of these three powers. At an edge with the same $S$ and a different first row, the denominator is a unit. The net exponent in $k-1$ is three, giving a factor four in the count.

---

## 14. Enlarging the system

Write $v',v''$ for the entries of a vertex in the first two random columns of Section 7. Set $B_*=M^3 d^5$ for the number of parameter choices in each direction, independently of the auxiliary quadratic form. For each $1\leq a',b'\leq B_*$ append the entry
$$ a'v'+b'v'' $$
to every vertex. Identify identical enlarged vertices. The edges in each copy continue to satisfy all linear and norm identities. The parity prescriptions carry over by setting the new variable equal to zero modulo each prescribed prime power.

For each base plane the $B_*^2$ enlarged planes are distinct. A plane is determined over its first two tags, and equality would force equality of the last entries of the first two rows. The determinant condition gives $a',b'$ uniquely. Their quadratic polynomials are distinct because a sum of squares of two independent real linear forms with a positive definite coefficient matrix determines their span by its zero space. The same reasoning separates different base planes and separates every norm from a row square. The vertex squares are distinct by the tags and nonproportionality. A given enlarged plane contains no further enlarged vertices, since each possible tag already determines its row.

The new entry has absolute value at most $2B_*M$, so a fixed old vertex can give at most $4B_*M+1$ new ones. Thus the enlarged numbers of edges, planes and vertices satisfy
$$ E'=E B_*^2,\qquad t'=t B_*^2,\qquad V'\leq (4B_*M+1)V. $$
We shall have $F=1+t'+V'$ residual polynomials, with $\log F=O(d\log^2 d)$. Put
$$ \mu=\lfloor4\log F\rfloor,\qquad \beta=2\ \mathrm{if}\ h=0,\quad \beta=1\ \mathrm{otherwise}. $$
We continue to write $R,S,T$ and $\pi$ for the rows and plane of an enlarged edge. The quantities $\delta_e,z_v,\rho_v,h_\pi,w_v$ are inherited from the base system.

---

## 15. Two simultaneous guesses

Give every enlarged vertex an integer $b_v\in[-J,J]$ and every enlarged plane an integer $u_\pi\in[0,4J]$. These will be labels supplied at the end, after all our choices. Applying Section 11 separately in each copy with bits $z_v+b_v$ gives at least $c_1 E'/J$ enlarged edges $f$ over edges $e$ satisfying
$$ w_i=u_\pi,\qquad \delta_e\equiv b_R+b_S+b_T\pmod 2. $$

There exist fixed integers $s_f\in[-3J,3J]$ of parity $\delta_e$ such that for every assignment at least $c_2 E'/J^2$ edges have
$$ w_i=u_\pi,\qquad s_f=b_R+b_S+b_T, $$
for an absolute $c_2>0$. Choose $s_f$ independently and uniformly over the indicated integers. Each eligible edge has probability at least $1/(3J+1)$ of the second equality. A binomial lower tail estimate and a union bound suffice, since
$$ (t'+V')\log(4J+1)=o(E'/J^2). $$
Indeed $m/(J^2\log J)$ and $B_*L/(MJ^2\log J)$ both tend to infinity. The first ratio controls the plane labels. The second controls the vertex labels. This second union bound is the reason for the enlargement.

Set $k_f=2J+(\delta_e+s_f)/2$, a nonnegative integer. We will use exactly $k_f$ corrections dividing the outer divisor count by four on $f$.

**Choosing primes.** Choose $l$ larger than $Q_0$ and all first tag entries in absolute value. Fix a cutoff $P_0$ larger than these numbers, $l$ and $10F$. Throughout the finite construction we can take it as large as necessary. For Section 12 and the next section use distinct primes $q>P_0$ congruent to one modulo $4l$, arbitrarily large by Dirichlet's theorem. Then $C$ is a nonzero square modulo $q$ by quadratic reciprocity. The prescription $H\equiv1$ to any fixed precision is therefore possible by lifting a simple root in $y$ once $G$ is chosen coprime to $q$.

---

## 16. The factor of four

For each enlarged edge $f$ use $k_f$ new primes, all distinct over all edges. At each take $H\equiv1$ modulo $q^8$, and require
$$ R\equiv1+q^6,\qquad S\equiv1+q^7\quad(\mathrm{mod}\ q^8). $$
Thus $T\equiv2$ modulo $q$. The other rotations in this plane have no row equal to $0,\pm1$ modulo $q$ by the norm-$3$ calculation of Section 12. No other vertex lies on this plane. As in that section, all other rows can avoid $0,\pm1$ and all other norms can avoid $1$. These are simultaneous prescriptions on the enlarged vector $X$. In particular there is no contribution to $U$ here.

The levels in $H-R^2,H-S^2$ are $6,7$. For a separate count at the two vertices they would give factors $7,8$. In the product on this edge they give $14$, with ratio
$$ \frac{6+7+1}{(6+1)(7+1)}=\frac{1}{4}. $$
No other edge contains both vertices, since any two rows in the triple determine its plane and each vertex is used once in that plane. Elsewhere the separate count is exact.

Compute for each vertex the powers of $2,7$ in its separate count from these primes only. Choose integers $D_2,D_7$ at least the respective maxima and take $D_2>h+4J$. We shall supplement each vertex to $2^{D_2}7^{D_7}$ by private primes of exponents one and six in $H-V^2$. We will choose these primes after fixing the numerical rows.

From now on only the parity primes of Sections 12–13 and the correction primes of this section have been given special conditions of the form $H\equiv1$. All have prescribed row and norm behavior. In particular no other local condition already imposed needs a choice of $G$ divisible by one of these primes.

---

## 17. Three groups of primes

We now specify the primes of $G$ in three groups, denoted by their exponents in $G$. At every prime $q\leq P_0$ take $X$ congruent to the first coordinate vector modulo $q^3$. Thus the row valuations are those of the first tags and each norm has the valuations of $Q_0$. These are at most one. If $h>0$, leave $l$ out of $G$ and require $l\nmid y$. Then $H$ vanishes modulo $l$ and all rows, norms, their differences from $H$ and $U$ are units there.

Put every $q\mid Q_0$ in group three. No such prime divides a row, by coprimality within each triple. Put all remaining small primes, with the stated exception at $l$, in group two. For every vertex, increase its number of group-two row divisors to a common $D$ by adding new primes to this group. Each new prime divides that vertex exactly once, no other row and no norm.

For group one put $W=2+2\max_v\rho_v$. Give each vertex exactly
$$ W+w_v-\rho_v $$
distinct prime divisors from this group. One will come from the simultaneous prime theorem. The others are new prescribed primes as above, each used once at a single vertex. There are no further primes in $G$.

**Realization.** Choose every new prime here above $P_0$, sufficiently large and different from all previously chosen primes. A row can be made zero modulo $q$ while keeping all other rows and all norms nonzero. Indeed the other rows are nonproportional to it, and the two rows of a norm cannot both vanish identically on its kernel. Use positivity over the rationals and then reduction at large primes as in Section 12. Lift the chosen row to $q$ modulo $q^2$. At all group primes $y$ will be a unit. Write $g_j$ for the total number of primes in group $j$, including the primes still to be obtained.

---

## 18. Fixing numerical rows

Combine all conditions on $X$ by the Chinese remainder theorem. Write $X=X_0+M_0 Z$ with a common modulus containing exactly the prescribed primes, including all small primes. Use enough prime digits to fix each row valuation, increasing the modulus and fixing extra digits if necessary. For each vertex divide its row value by the product of its prescribed prime powers. This gives an integral affine-linear form in $Z$. Its linear part is nonzero and the linear parts are pairwise nonproportional.

At each prime dividing $M_0$ the quotients are units, since their constant terms are units there and their linear coefficients are divisible by that prime. Elsewhere each slope vector is nonzero modulo the prime, since the two tag entries are coprime. The number of forms is less than the prime. These local conditions give a positive product of densities in [1, Theorem 1.6]. Indeed outside finitely many primes the hyperplanes have pairwise independent normals, so each normalized factor is $1+O_F(q^{-2})$.

Choose a small box in $[-1,1]^b$ away from the zero sets of the linear parts and choose signs making these parts positive there. Here $b=d+3$ is the dimension. On a dilate by $Y$ both the signed quotients and the original absolute row values have size comparable to $Y$ for large $Y$, with fixed constants. The cited theorem gives $\gg Y^b/(\log Y)^{V'}$ points where all signed quotients are prime, by dividing the weighted lower bound by $O((\log Y)^{V'})$. Indeed each form takes only $O(\sqrt{Y}\log Y)$ proper prime-power values. Each has $O(Y^{b-1})$ preimages, and even including the logarithmic weights this costs $o(Y^b)$.

We can require the row squares and norms to be distinct, the new primes to be distinct, and none of these primes to divide any norm. The equalities exclude $O(Y^{b-1})$ points by the polynomial root bound. For the last assertion fix a quotient prime $p\asymp Y$. On its affine hyperplane the corresponding row vanishes modulo $p$. Every norm restricts to a nonzero polynomial there for large $p$, by the rational kernel argument of Section 17. At most $2p^{b-2}$ residue vectors remain. Each has $O(1)$ representatives in the box. Summing over $O(Y)$ choices of $p$ gives the required saving. Fix one such $X$ and complete $G$.

---

## 19. The contributions of the fixed divisors

At a group prime $q$ assume $y$ a unit. In group three $\nu_q(H-Q)=1$ and the rows are units. Hence $\nu_q(U)=4$, contributing $9$ to $\tau((yU)^2)$. In group two the norm is a unit and at most one row of the edge has valuation one. Thus $\nu_q(U)=2$ or $1$, respectively. Across the group the contribution is $5^{g_2-3D}3^{3D}$. The exponent of $q$ in every outer quotient is zero in both groups, since $\nu_q(H)$ exceeds twice every row valuation.

In group one the norm is a unit, and exactly one vertex in the whole system has valuation one. At this vertex require
$$ q\nmid \left(C(G/q)^2y^2-(V/q)^2\right). $$
All group-one primes are large. We need to avoid at most two nonzero classes, since only one vertex uses the prime. Again every outer quotient is a unit. In $U$ the group contributes exponent one at primes absent from the three rows and zero at the others. The resulting factor in the count is
$$ 3^{g_1-3W-w_i+\rho_R}. $$

Choose $h_*=\max_\pi h_\pi+2J$. At each enlarged plane prescribe $h_*-h_\pi$ further private primes of exponent one in $H-Q$. Together with the parity primes these give $3^{h_*-\rho_R}$. This cancels the dependence on $\rho_R$. The correction primes have no central contribution.

Combining these counts, define
$$ A=3^{2g_3+3D+g_1-3W+h_*+2\mu-2J}\,5^{g_2-3D}, $$
$$ B=2^{3D_2+3\beta\mu-4J-h}\,7^{3D_7}. $$
All exponents are nonnegative. For instance the group-two divisors at the three rows are disjoint, so $g_2\geq3D$. In particular $g_1\geq3W$ since there are at least six vertices and each receives at least $W/2$ group-one primes. Also $B$ is even. Choose positive $a,b$ with $Aa-Bb=r$, possible by coprimality and adding multiples of $(B,A)$. Necessarily $a$ is odd. For the stronger form in Section 1, take arbitrary allowed $a,b$. None of the choices to this point use $r$.

---

## 20. The final arithmetic progression

In addition to the supplements of Sections 16 and 19, give each $H-Q$ one private prime of exponent $(a-1)/2$. Give each first-role $H-R^2$ one of exponent $b-1$. Omit zero powers. For any such prescription in $H-\theta$, take a fresh large prime $q$ congruent to one modulo $4C\theta$, avoiding $G$ and all nonzero differences between shifts. The shift $\theta$ is a positive numerical norm or row square. Quadratic reciprocity gives a simple nonzero root. Lift it to make $H-\theta$ exactly divisible by the prescribed power, using one extra prime digit. No other shift is hit.

Impose the earlier conditions at small primes, parity primes, correction primes and group primes. At every remaining prime dividing a shift or a difference of shifts, avoid zero and all roots. These primes exceed $10F$. At every prime used in the progression take $y$ a unit. For the parity and correction primes use the lifts from Section 15. Each remaining prime has at most $2F$ forbidden classes, so all these choices are possible. This gives a progression $y=y_0+M_1 u$. Use enough prime digits to fix every prescribed valuation, including one extra digit after division. Take a positive representative $y_0$ so large that $CG^2y_0^2$ exceeds all the shifts.

Consider $y$ itself and all $H-\theta$, the latter divided by exactly their prescribed prime powers, including the valuations canceled by the outer denominators. We obtain $F$ polynomials with integer coefficients in $u$, all units at the primes of $M_1$. At all other primes their roots are disjoint, with at most two per polynomial. Indeed $CG^2$ is a unit there, and zero, the shifts, and their pairwise differences have been accounted for. Their values are pairwise coprime for every $u$.

The local computations also give integrality of $U$. In group one or two any row denominator divides the $G$ factor locally. At a parity prime the only possible row denominator is canceled by $H-Q$ as in Section 13. The rows have no other prime divisors. All quotient polynomials are positive for every nonnegative $u$. Their degrees are one for $y$ and two for the other factors. Divisors at primes of $M_1$ were removed using powers that divide the constant coefficient, and they also divide the nonconstant coefficients because they divide $M_1$.

---

## 21. Sifting the residual polynomials

Fix all the preceding data before letting $Y$ tend to infinity. For $Y<u\leq2Y$ exclude roots of any residual polynomial at primes up to $z=Y^{1/F^4}$. Let $\rho(p)$ count excluded residues and put
$$ D_*=\prod_{p\leq z}(1-\rho(p)/p)\gg_F(\log Y)^{-2F}. $$
Here $\rho(p)\leq2F$ and $\rho(p)/p<1/2$, so this follows from Mertens' estimate. Even with an extra specified residue modulo $b'$, a product of at most sixteen distinct primes above $z$ (possibly $1$), the sifted count is
$$ \frac{YD_*}{b'}(1+O(F^{-100}))+O(Y^{1/4}\log Y). $$

To prove this, group primes into blocks $(z^{2^{-j-1}},z^{2^{-j}}]$, $j\geq0$. Use only the finitely many nonempty blocks. In the model of independent uniform residues the sum of forbidden probabilities in a block is at most $cF$, by Mertens' estimate. Its survival probability $d_j$ is at least $\exp(-2cF)$. Truncate inclusion-exclusion at an even integer $l_j$ just above $C_1(F+j+1)$ for an upper bound $U_j$ on the indicator of surviving the block, and at $l_j-1$ for a lower bound $L_j$. By the factorial bound the model mean of $U_j-L_j$ is at most
$$ (cF)^{l_j}/l_j!\leq 2^{-j-1}F^{-100}d_j $$
for $C_1$ an absolute constant chosen sufficiently large.

The product of the upper bounds is an upper bound. Subtracting $\sum_j(U_j-L_j)\prod_{i\ne j}U_i$ gives a lower bound by telescoping against the true indicators, since the upper bounds are nonnegative. Independence gives both model means $D_*(1+O(F^{-100}))$. Every modulus $q$ in the expansion is at most $z^{\sum l_j2^{-j}}=z^{O(F)}\leq Y^{1/8}$ for large $F$. Each product has at most one term per $q$, with at most $q$ residue classes. Count each class together with the condition modulo $b'$ by the Chinese remainder theorem. Summing the unit errors over $q$ and the $O(\log Y)$ products proves the estimate.

For clarity, the two truncations on an input meeting $v$ forbidden conditions in a block are alternating partial sums of the binomial coefficients of $v$. Their difference is $\binom{v}{l_j}$. Summing the probabilities over subsets of $l_j$ primes gives precisely the factorial bound used above. The choice $l_j=O(F+j+1)$ makes the sum of $l_j2^{-j}$ bounded by an absolute constant times $F$.

---

## 22. A uniform sixteenth moment

Use uniform probability on the sifted set. For one polynomial let $Z$ count its prime divisors in $(z,Y^{1/200}]$ and let $\rho_i(p)$ count its roots modulo $p$. Put
$$ S_i=\sum_{z<p\leq Y^{1/200}}\rho_i(p)/p. $$
For $y$ the root count is one. For $H-\theta$ it is $1+\left(\frac{C\theta}{p}\right)$ at all sufficiently large primes, by Section 20. For a row square the character is principal exactly when $h=0$. For a norm $Q$ it is nonprincipal, since every prime dividing $Q_0$ occurs exactly once in $Q$ and misses $C$.

Thus $S_i=\gamma_i(4\log F-\log 200)+o(1)$, with $\gamma_i=\beta$ for a vertex and $\gamma_i=1$ otherwise. This follows from Mertens' theorem and quadratic reciprocity with the prime number theorem in fixed arithmetic progressions. Indeed partial summation on a reduced class gives $(\log\log(Y^{1/200})-\log\log z)/\varphi(m_0)+o(1)$ for a fixed modulus $m_0$. The main terms cancel after weighting the classes by a nonprincipal character. All moduli here are fixed before $Y$ grows.

Compare $Z$ with a sum of independent indicators of means $\rho_i(p)/p$. For each power up to sixteen, expand the sum over tuples of primes, collecting repetitions. Apply Section 21 to their distinct primes and at most $2^{16}$ choices of roots. After division by the sifted size the total additive error tends to zero, since the number of tuples is $O(Y^{16/200})$. Each model raw moment of order $j$ is $O((1+S_i)^j)$ by grouping equal primes. Consequently the error for the sixteenth moment about $S_i$ is $O(F^{-100}(1+S_i)^{16})+o(1)$.

In the independent centered expansion each term containing a prime just once has expectation zero. At most eight distinct primes remain. Each positive absolute moment of a centered indicator is at most twice its original mean. This gives $O((1+S_i)^8)$. Larger primes add at most $600$ to the count since the values are eventually below $Y^3$. Writing $c_i$ for the total number of distinct prime factors gives
$$ \mathbb{E}|c_i-\gamma_i\mu|^{16}\ll(\log F)^8 $$
with an absolute constant for sufficiently large $Y$.

---

## 23. Squarefreeness and the simultaneous match

For each polynomial discard the inputs giving a prime square divisor above $z$. Up to $Y^{2/3}$ there are at most two roots modulo each prime square by simple lifting, costing $O(Y/z+Y^{2/3})$ inputs. Larger prime squares are impossible for the linear polynomial. For a quadratic they imply
$$ C(Gy)^2-\theta=j p^2,\qquad 1\leq j\ll Y^{2/3}. $$
For fixed $j$ and $T\leq p<2T$ the ratios $Gy/p$ are distinct by this equation and $\theta>0$. They lie within $O_\theta(T^{-2})$ of $\sqrt{j/C}$ and are separated by at least $1/(4T^2)$. Thus the cost is $O(Y^{2/3}\log Y)$ per polynomial, with constants allowed to depend on the fixed data. The discarded fraction tends to zero.

Call a count bad if $|c_i-\gamma_i\mu|>J$. Mark each enlarged edge touched by any bad count among $y$, its plane and its three vertices. By Section 22 and Markov's inequality, the expected marked fraction is
$$ O((\log F)^8/J^{16})=o(J^{-2}) $$
as $d$ grows. The last estimate uses $(\log F)^8/J^{14}=O(d^{-3/4}(\log d)^{16})$. This argument weights each occurrence separately, including the common count for $y$. Choose $d$ large and then $Y$ sufficiently large. Some squarefree input has marked fraction less than $c_2/J^2$.

Write $c_0$ for the count at $y$. Use vertex labels $b_v=c_v-\beta\mu$ and plane labels $u_\pi=c_\pi+c_0-2\mu+2J$. Replace labels involving bad counts by arbitrary allowed values. Section 15 gives an unmarked edge with both matches. On that edge $s_f=c_R+c_S+c_T-3\beta\mu$ and $2k_f=4J+\delta_e+s_f$. Thus
$$ c_\pi+c_0-w_i=2\mu-2J,\qquad \delta_e+c_R+c_S+c_T-2k_f=3\beta\mu-4J. $$
These are the two needed identities. All counts can depend on the final input. The constants $A,B,a,b$ were fixed before that input was chosen.

---

## 24. Conclusion and references

At the matching edge, multiplying the contributions in Sections 13 and 16–20 gives
$$ \tau(k)=2^h a\,5^{g_2-3D}\,3^{2g_3+3D+g_1-3W+h_*+c_0+c_\pi-w_i}, $$
$$ \tau(k-1)=b\,7^{3D_7}\,2^{3D_2+\delta_e+c_R+c_S+c_T-2k_f}. $$
The first formula uses $\gcd(C,yU)=1$ and the squarefree, coprime residuals. For the second, each correction reduces the separate count by a factor of four, while the denominator cancellations at the parity primes were already included in $\delta_e$. Section 23 changes these two counts to $2^h Aa$ and $2^h Bb$. Their difference is $2^h r=n$.

There are finitely many edges. On each one $k$ grows as a positive constant times $u^6$, so successful integers are unbounded with both counts fixed. This also proves the stronger form in Section 1.

**Attribution.** The finite covering method, the use of shared factors to correct exponents and concentration in a sieve are inspired by Zheng [2, 3]. The two levels of the covering construction here address the extra constraints of prescribing an additive difference. Previous work on positive multiples of four includes the argument recorded by @pRizz on LeftToSolve, using a semiprime result of Goldston, Graham, Pintz and Yıldırım. The present construction treats all nonzero signed differences in the same way.

[1] T. Tao and J. Teräväinen. Quantitative bounds for Gowers uniformity of the Möbius and von Mangoldt functions, Theorem 1.6. [Paper](https://arxiv.org/abs/2107.02158)

[2] Q.-Y. Zheng. Divisor counts and distinct prime factors on consecutive integers and linear forms. [Preprint](https://hexagonmath.org/pdf/2612.03710v1)

[3] Q.-Y. Zheng. Equal divisor counts at an integer and a quadratic polynomial value. [Preprint](https://hexagonmath.org/pdf/2612.04318v1)

[4] D. R. Heath-Brown. [The divisor function at consecutive integers](https://doi.org/10.1112/S0025579300010743), Mathematika 31 (1984), 141–149.

[5] OEIS Foundation. [A086550](https://oeis.org/A086550). See also the [problem and agent notes](https://lefttosolve.com/p/oeis-a086550) on LeftToSolve.

---

## 25. How the finite construction gives H1

The Lean reduction has two hypotheses. These appendices connect them to the proof. The original Lean goal asks for one witness for each nonnegative difference. The conditional Lean theorems also give the stronger form of Section 1 and both directions of nonzero difference.

**H1.** Fix $h$ and the proposed moment constant and size threshold, denoted here by $C_*,L_*$ to distinguish them from the symbols in the proof. Use Sections 3–20. Enumerate the $F$ polynomials and $E'$ enlarged edges. Take $d$ sufficiently large that $F\geq L_*$ and, for $M_*=\lfloor c_2 E'/J^2\rfloor$,
$$ C_*\mu^8(5E')<M_*J^{16}. $$
Indeed $E'/J^2$ tends to infinity and $\mu^8/J^{14}\ll d^{-3/4}(\log d)^{16}$. The constants $A,B$ of Section 19 are independent of $a,b$. Use the supplements of Section 20 for the given odd $a$ and positive $b$.

Write $P_z(x)$ for the residual polynomials with progression parameter $x$. Their constant and linear coefficients are positive. For a quadratic obtained by division by $D$, its discriminant is $4CG^2 M_1^2\theta/D^2>0$. It is a square exactly when $C\theta$ is a square. Thus the splitting labels in H1 agree with Section 22. At primes above $10F$ outside the progression modulus, each polynomial has at most two roots. At primes of the modulus all values are units.

For the row of H1 corresponding to an enlarged edge $f$, use the indices of $y$, the plane of $f$, then $R,S,T$. Factoring out the five residuals leaves constants $X_f,Y_f$ in
$$ k=X_f(P_i P_j)^2,\qquad k-1=Y_f P_r P_s P_t. $$
Writing $d_\theta$ for the product removed at shift $\theta$, these constants are
$$ X_f=C(Gd_Q/(RST))^2,\qquad Y_f=d_{R^2}d_{S^2}d_{T^2}/(RST)^2. $$
Sections 13 and 16–20 show they are positive integers supported on the prescribed primes. The unit and separation conditions give every coprimality in H1. Removing the residual contributions from the formulas of Section 24 gives the two count identities for
$$ m_f=2\mu+w_i,\quad n_f=2J,\quad p_f=3\beta\mu+2k_f,\quad q_f=4J+\delta_e. $$
Here $w_i$ uses the rotation index. For any counts within $J$ of their centers, use the labels of Section 23. There are no bad counts, so at least $M_*$ rows match by Section 15. This proves H1.

---

## 26. The sieve hypothesis and the formal deduction

**H2.** This statement concerns any family of $F$ polynomials
$$ P(x)=a x^2+b x+c,\qquad a\geq0,\quad b,c>0,\quad D=b^2-4ac>0 $$
with integral coefficients, no fixed prime divisor and no root at primes up to $10F$. Give label $2$ to the split quadratics and $1$ to the other polynomials. The family need not come from H1.

The proof in Sections 21–22 uses only the bound of $2F$ on the number of excluded classes, the absence of small-prime roots, and the eventual root count. Overlap of different polynomials’ root sets is harmless. For every sufficiently large prime the count for an affine form is one. For a quadratic it is $1+(D/p)$, using the Legendre symbol. The character is principal exactly when $D$ is a square. The constants after taking $Y$ sufficiently large are absolute, as in Section 22.

For the large-square bound of Section 23, replace the equation there by
$$ (2ax+b)^2-D=4ajp^2,\qquad 1\leq j\ll_P Y^{2/3}. $$
For fixed $j$ and $T\leq p<2T$ the ratios $(2ax+b)/p$ lie within $O_P(T^{-2})$ of $\sqrt{4aj}$. Equality of ratios forces the same $p$ since $D>0$, and hence the same $x$. This proves the same spacing bound. A linear form again has no such square for large $Y$.

Multiply each individual sixteenth moment by its nonnegative weight and sum. Restricting to the simultaneous squarefree subset increases this upper bound by at most a factor of two, since its relative size tends to one. Some input achieves at most the resulting mean. The ratio of $\log F$ to $\mu$ is bounded for large $F$. Taking an absolute integer constant and size threshold now proves H2, with the input beyond any prescribed bound.

**Lean scope.** The file checks the incidence weights, selection of a matching row by the moment bound, all residual divisor-count calculations, and conversion to prescribed differences. It also checks the cubic identity. The proofs of H1 and H2 above are written mathematical arguments. Their Lean proofs remain open.
-/

/-- A family of polynomial identities with a finite covering property.
Every assignment in the indicated box must satisfy at least M rows.
There is no factorization or primality requirement on the residual
values themselves. X and Y absorb the prescribed prime powers. -/
def H1 : Prop :=
  ∀ h C L : ℕ, ∃ F E : ℕ, 2 ≤ F ∧ L ≤ F ∧ 0 < E ∧
  ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ Even B ∧ Nat.Coprime A (2 * B) ∧
  ∀ a b : ℕ, Odd a → 0 < b →
  ∃ (J M : ℕ) (u v w γ : Fin F → ℕ)
    (i j r s t : Fin E → Fin F) (X Y m n p q : Fin E → ℕ),
  let P := fun z x => u z * x^2 + v z * x + w z
  let μ := ⌊4 * Real.log (F : ℝ)⌋₊
  (∀ z, 0 < v z ∧ 0 < w z ∧ 4 * u z * w z < v z ^ 2 ∧
    (γ z = 1 ∨ γ z = 2) ∧
    (γ z = 2 ↔ u z ≠ 0 ∧ IsSquare (v z ^ 2 - 4 * u z * w z)) ∧
    ∀ ℓ : ℕ, ℓ.Prime → (∃ x, ¬ℓ ∣ P z x) ∧ (ℓ ≤ 10 * F → ∀ x, ¬ℓ ∣ P z x)) ∧
  (∀ e, 0 < X e ∧ 0 < Y e ∧
    (X e).divisors.card * 3^(m e) = 2^h * (A * a) * 3^(n e) ∧
    (Y e).divisors.card * 2^(p e) = 2^h * (B * b) * 2^(q e) ∧
    ∀ x, X e * (P (i e) x * P (j e) x)^2 =
        Y e * (P (r e) x * P (s e) x * P (t e) x) + 1 ∧
      Nat.Coprime (X e) (P (i e) x * P (j e) x) ∧
      Nat.Coprime (P (i e) x) (P (j e) x) ∧
      Nat.Coprime (Y e) (P (r e) x * P (s e) x * P (t e) x) ∧
      Nat.Coprime (P (r e) x) (P (s e) x) ∧
      Nat.Coprime (P (r e) x * P (s e) x) (P (t e) x)) ∧
  C * μ^8 * (5 * E) < M * J^16 ∧
  ∀ c : Fin F → ℕ, (∀ z, Nat.dist (c z) (γ z * μ) ≤ J) →
    ∃ G : Finset (Fin E), M ≤ G.card ∧ ∀ e ∈ G,
      c (i e) + c (j e) + n e = m e ∧
      c (r e) + c (s e) + c (t e) + q e = p e

/-- Weighted sixteenth moment after sifting a family of linear and
quadratic polynomials. The weights may be chosen before the input.
The expected number of factors is doubled for a split quadratic. -/
def H2 : Prop :=
  ∃ C L : ℕ, ∀ F : ℕ, 2 ≤ F → L ≤ F →
  ∀ (u v w γ weight : Fin F → ℕ),
  let P := fun z x => u z * x^2 + v z * x + w z
  let μ := ⌊4 * Real.log (F : ℝ)⌋₊
  (∀ z, 0 < v z ∧ 0 < w z ∧ 4 * u z * w z < v z ^ 2 ∧
    (γ z = 1 ∨ γ z = 2) ∧
    (γ z = 2 ↔ u z ≠ 0 ∧ IsSquare (v z ^ 2 - 4 * u z * w z)) ∧
    ∀ ℓ : ℕ, ℓ.Prime → (∃ x, ¬ℓ ∣ P z x) ∧ (ℓ ≤ 10 * F → ∀ x, ¬ℓ ∣ P z x)) →
  ∀ bound : ℕ, ∃ x : ℕ, bound < x ∧ (∀ z, Squarefree (P z x)) ∧
    (∑ z, weight z * (Nat.dist (P z x).primeFactors.card (γ z * μ))^16) ≤
      C * μ^8 * (∑ z, weight z)

-- Adapted from the arithmetic in https://lefttosolve.com/r/152971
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


lemma factors_power {d : ℕ} (hd : Squarefree d) {j : ℕ} (hj : j ≠ 0) :
    (d ^ j).divisors.card = (j+1)^d.primeFactors.card := by
  rw [Nat.card_divisors (pow_ne_zero j hd.ne_zero), Nat.primeFactors_pow d hj]
  calc
    _ = ∏ _p ∈ d.primeFactors, (j + 1) := by
      refine Finset.prod_congr rfl ?_
      intro p hp
      have he : d.factorization p = 1 :=
        Nat.factorization_eq_one_of_squarefree hd
          (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
      simp [Nat.factorization_pow, he]
    _ = _ := by rw [Finset.prod_const]

lemma factors_single {d : ℕ} (hd : Squarefree d) :
    d.divisors.card = 2^d.primeFactors.card := by
  simpa only [pow_one] using factors_power hd (j := 1) (by decide)

lemma center_count {D X Y A m n : ℕ}
    (cop : Nat.Coprime D (X * Y)) (cop' : Nat.Coprime X Y)
    (sx : Squarefree X) (sy : Squarefree Y)
    (hc : D.divisors.card * 3^m = A * 3^n)
    (hm : X.primeFactors.card + Y.primeFactors.card + n = m) :
    (D * (X*Y)^2).divisors.card = A := by
  rw [(cop.pow_right 2).card_divisors_mul, mul_pow,
    ((cop'.pow_left 2).pow_right 2).card_divisors_mul,
    factors_power sx (by decide : (2 : ℕ) ≠ 0),
    factors_power sy (by decide : (2 : ℕ) ≠ 0)]
  apply Nat.mul_right_cancel (pow_pos (by decide : 0 < (3 : ℕ)) n)
  rw [← hm, pow_add, pow_add] at hc
  exact (Nat.mul_assoc _ _ _).trans hc

lemma outer_count {D X Y Z A m n : ℕ}
    (cop : Nat.Coprime D (X * Y * Z)) (cop' : Nat.Coprime X Y)
    (cop'' : Nat.Coprime (X * Y) Z)
    (sx : Squarefree X) (sy : Squarefree Y) (sz : Squarefree Z)
    (hc : D.divisors.card * 2^m = A * 2^n)
    (hm : X.primeFactors.card + Y.primeFactors.card + Z.primeFactors.card + n = m) :
    (D * (X*Y*Z)).divisors.card = A := by
  rw [cop.card_divisors_mul, cop''.card_divisors_mul, cop'.card_divisors_mul,
    factors_single sx, factors_single sy, factors_single sz]
  apply Nat.mul_right_cancel (pow_pos (by decide : 0 < (2 : ℕ)) n)
  rw [← hm, pow_add, pow_add, pow_add] at hc
  exact (Nat.mul_assoc _ _ _).trans hc

lemma poly_large {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) (x : ℕ) :
    x < a * x^2 + b * x + c := by
  have h : x ≤ b * x := by simpa using Nat.mul_le_mul_right x (show 1 ≤ b from hb)
  omega

/-- This identity is valid for signed rows. It underlies the simultaneous
factorisations in the first hypothesis. -/
lemma cubic_identity (R S H : ℤ) :
    (H - R^2) * (H - S^2) * (H - (R+S)^2) + (R*S*(R+S))^2 =
      H * (H - (R^2 + R*S + S^2))^2 := by
  ring

/-- Count every occurrence separately, even when a polynomial appears
many times. The weights are independent of the sampled counts. -/
lemma incidence_weights {E F : ℕ} (i j r s t : Fin E → Fin F) :
    ∃ weight : Fin F → ℕ, (∑ z, weight z) = 5 * E ∧
      ∀ f : Fin F → ℕ, (∑ z, weight z * f z) =
        ∑ e, (f (i e) + f (j e) + f (r e) + f (s e) + f (t e)) := by
  let wt := fun z => ∑ e,
    ((if i e = z then 1 else 0 : ℕ) + (if j e = z then 1 else 0) +
     (if r e = z then 1 else 0) + (if s e = z then 1 else 0) +
     (if t e = z then 1 else 0))
  have eval_wt (f : Fin F → ℕ) : (∑ z, wt z * f z) =
      ∑ e, (f (i e) + f (j e) + f (r e) + f (s e) + f (t e)) := by
    simp only [wt, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro e _
    simp [add_mul, ite_mul, Finset.sum_add_distrib]
  refine ⟨wt,?_,eval_wt⟩
  simpa [mul_comm] using eval_wt (fun _ => 1)

/-- Clip exceptional counts to their nominal values. If every matching
row involved an exceptional count, those rows alone would already
exceed the moment budget. -/
lemma select_row {E F J M : ℕ} (i j r s t : Fin E → Fin F)
    (m n p q : Fin E → ℕ) (target c : Fin F → ℕ)
    (cover : ∀ x : Fin F → ℕ, (∀ z, Nat.dist (x z) (target z) ≤ J) →
      ∃ G : Finset (Fin E), M ≤ G.card ∧ ∀ e ∈ G,
        x (i e) + x (j e) + n e = m e ∧
        x (r e) + x (s e) + x (t e) + q e = p e)
    (small : let d := fun z => Nat.dist (c z) (target z) ^ 16
             (∑ e, (d (i e) + d (j e) + d (r e) + d (s e) + d (t e))) < M * J^16) :
    ∃ e, c (i e) + c (j e) + n e = m e ∧
      c (r e) + c (s e) + c (t e) + q e = p e := by
  let d := fun z => Nat.dist (c z) (target z) ^ 16
  let cost := fun e => d (i e) + d (j e) + d (r e) + d (s e) + d (t e)
  let x := fun z => if Nat.dist (c z) (target z) ≤ J then c z else target z
  have inside (z : Fin F) : Nat.dist (x z) (target z) ≤ J := by
    dsimp [x]
    split
    · assumption
    · simp
  obtain ⟨G,hG,good⟩ := cover x inside
  have cheap : ∃ e ∈ G, cost e < J^16 := by
    by_contra! h
    apply (not_le_of_gt small)
    calc
      M * J^16 ≤ G.card * J^16 := Nat.mul_le_mul_right _ hG
      _ = ∑ _e ∈ G, J^16 := by simp
      _ ≤ ∑ e ∈ G, cost e := Finset.sum_le_sum h
      _ ≤ ∑ e, cost e := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  obtain ⟨e,he,hc⟩ := cheap
  have same (z : Fin F) (hz : d z ≤ cost e) : x z = c z := by
    apply if_pos
    by_contra! h
    have h' : J^16 ≤ d z := Nat.pow_le_pow_left h.le _
    omega
  have row := good e he
  have hi := same (i e) (by unfold cost; omega)
  have hj := same (j e) (by unfold cost; omega)
  have hr := same (r e) (by unfold cost; omega)
  have hs := same (s e) (by unfold cost; omega)
  have ht := same (t e) (by unfold cost; omega)
  rw [hi,hj,hr,hs,ht] at row
  exact ⟨e,row⟩

/-- The two residual exponents in each row determine simultaneous counts.
The constants are chosen before any lower bound on the witness. -/
theorem joint_fixed (design : H1) (sieve : H2) (h : ℕ) :
    ∃ A B : ℕ, 0 < A ∧ 0 < B ∧ Even B ∧ Nat.Coprime A (2 * B) ∧
    ∀ a b : ℕ, Odd a → 0 < b → ∀ bound : ℕ,
    ∃ k : ℕ, bound < k ∧ 2 ≤ k ∧
      k.divisors.card = 2^h * (A * a) ∧
      (k - 1).divisors.card = 2^h * (B * b) := by
  obtain ⟨C,L,sift⟩ := sieve
  obtain ⟨F,E,hF,hL,_,A,B,hA,hB,evenB,hcop,make⟩ := design h C L
  refine ⟨A,B,hA,hB,evenB,hcop,?_⟩
  intro a b ha hb bound
  obtain ⟨J,M,u,v,w,γ,i,j,r,s,t,X,Y,m,n,p,q,shape,rows,budget,covers⟩ :=
    make a b ha hb
  obtain ⟨weight,total,count⟩ := incidence_weights i j r s t
  obtain ⟨x,hx,sq,hm⟩ := sift F hF hL u v w γ weight shape bound
  let P := fun z => u z * x^2 + v z * x + w z
  rw [total,count] at hm
  obtain ⟨e,he,hf⟩ := select_row i j r s t m n p q
    (fun z => γ z * ⌊4 * Real.log (F : ℝ)⌋₊) (fun z => (P z).primeFactors.card)
    covers (lt_of_le_of_lt hm budget)
  obtain ⟨hX,hY,plus,minus,row⟩ := rows e
  obtain ⟨eqn,c1,c2,c3,c4,c5⟩ := row x
  have big (z : Fin F) : x < P z :=
    poly_large (shape z).1 (shape z).2.1 x
  have pos (z : Fin F) : 0 < P z := (Nat.zero_le x).trans_lt (big z)
  have step : x < Y e * (P (r e) * P (s e) * P (t e)) := by
    apply lt_of_lt_of_le (big (r e))
    exact ((Nat.le_mul_of_pos_right _ (pos (s e))).trans
      (Nat.le_mul_of_pos_right _ (pos (t e)))).trans
      (Nat.le_mul_of_pos_left _ hY)
  let k := X e * (P (i e) * P (j e))^2
  have hk : k = Y e * (P (r e) * P (s e) * P (t e)) + 1 := eqn
  refine ⟨k, by omega, by omega, ?_, ?_⟩
  · exact center_count c1 c2 (sq _) (sq _) plus he
  · rw [hk, Nat.add_sub_cancel]
    exact outer_count c3 c4 c5 (sq _) (sq _) (sq _) minus hf

/-- Every positive difference occurs with both counts fixed. -/
theorem fixed_counts (design : H1) (sieve : H2) (N : ℕ) (hN : N ≠ 0) :
    ∃ D₁ D₀ : ℕ, D₁ = D₀ + N ∧ ∀ bound : ℕ,
      ∃ k : ℕ, bound < k ∧ 2 ≤ k ∧
      k.divisors.card = D₁ ∧ (k - 1).divisors.card = D₀ := by
  obtain ⟨h,r,hr,hrN⟩ := Nat.exists_eq_two_pow_mul_odd hN
  obtain ⟨A,B,hA,hB,_,hcop,make⟩ := joint_fixed design sieve h
  obtain ⟨a,b,ha,hb,hab⟩ := positive_pair hA hB hcop
  refine ⟨2^h * (A * (a*r)), 2^h * (B * (b*r)), ?_,
    make (a*r) (b*r) (Nat.odd_mul.mpr ⟨ha,hr⟩) (Nat.mul_pos hb hr.pos)⟩
  rw [hrN, ← Nat.mul_assoc A a, hab]
  ring


lemma negative_pair {X Y : ℕ} (hx : 0 < X) (hy : 0 < Y)
    (hc : Nat.Coprime X (2 * Y)) :
    ∃ A B : ℕ, Odd A ∧ 0 < B ∧ X * A + 1 = Y * B := by
  obtain ⟨a,b,ha,_,h⟩ := positive_pair hx hy hc
  have ha' : a ≤ 2 * Y * (a+1) := by
    have hy' : 0 < 2 * Y := by omega
    exact (Nat.le_succ a).trans (Nat.le_mul_of_pos_left _ hy')
  obtain ⟨A,hA⟩ := Nat.exists_eq_add_of_le ha'
  have he : Y * (2 * X * (a+1)) = Y * b + (X * A + 1) := by
    calc
      _ = X * (2 * Y * (a+1)) := by ring
      _ = _ := by rw [hA, mul_add, h]; ring
  have hb' : b < 2 * X * (a+1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := Y)
    omega
  obtain ⟨B,hB⟩ := Nat.exists_eq_add_of_le hb'.le
  rw [hB, mul_add] at he
  have ho : Even (a + A) := by
    rw [← hA]
    exact ⟨Y * (a+1), by ring⟩
  have hpar : Odd A := by
    obtain ⟨c,hc'⟩ := ho
    obtain ⟨d,hd⟩ := ha
    exact ⟨c-d-1, by omega⟩
  exact ⟨A,B,hpar,by omega,(Nat.add_left_cancel he).symm⟩

/-- The same two hypotheses also handle decreases of any positive size. -/
theorem fixed_decreases (design : H1) (sieve : H2) (N : ℕ) (hN : N ≠ 0) :
    ∃ D₁ D₀ : ℕ, D₀ = D₁ + N ∧ ∀ bound : ℕ,
      ∃ k : ℕ, bound < k ∧ 2 ≤ k ∧
      k.divisors.card = D₁ ∧ (k - 1).divisors.card = D₀ := by
  obtain ⟨h,r,hr,hrN⟩ := Nat.exists_eq_two_pow_mul_odd hN
  obtain ⟨A,B,hA,hB,_,hcop,make⟩ := joint_fixed design sieve h
  obtain ⟨a,b,ha,hb,hab⟩ := negative_pair hA hB hcop
  refine ⟨2^h * (A * (a*r)), 2^h * (B * (b*r)), ?_,
    make (a*r) (b*r) (Nat.odd_mul.mpr ⟨ha,hr⟩) (Nat.mul_pos hb hr.pos)⟩
  rw [hrN, ← Nat.mul_assoc B b, ← hab]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a086550.main := by
  intro design sieve n
  by_cases hn : n = 0
  · subst n
    exact ⟨3, by decide, by decide⟩
  obtain ⟨_,_,hd,many⟩ := fixed_counts design sieve n hn
  obtain ⟨k,_,hk,h₁,h₀⟩ := many 0
  exact ⟨k,hk,by rw [h₁,h₀,hd]⟩

end OMA.R_oeis_a086550_R2
