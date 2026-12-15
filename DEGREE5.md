# A degree-five Boolean function on 29 bits requiring at least 30 AND gates

**Proposition 3.** In $F=\mathbb F_{2^{29}}$ let $f(x)=\mathrm{Tr}_{F/\mathbb F_2}(x^{31})$. Choose any binary basis. For every Boolean polynomial $P$ of degree at most four in those bits,

$$
\mathrm{MC}(f+P)\ge 30.
$$

In particular this holds for the homogeneous degree-five part of $f$. Degrees here refer to multilinear representatives on the Boolean cube. The claim allows an arbitrary choice of $P$ in the target function. The circuit only receives the original input bits.

For a concrete basis take the powers of $X$ modulo $g=X^{29}+X^2+1$. [verify.py](verify.py) checks $X^{2^{29}}=X\bmod g$. The polynomial $X^{2^{29}}-X$ is squarefree and its irreducible factors have degrees dividing 29, since the roots lie in $F$. Neither zero nor one is a root of $g$. As 29 is prime, $g$ is irreducible.

## Reduce the difference to a fourth-degree term

Fix a nonzero direction $v$ in a 14-dimensional affine space's direction space. Put $t=x/v$ and $y=t^2+t$. Then

$$
x^{31}+(x+v)^{31}=v^{31}(1+y+y^3+y^7+y^{15}).
$$

Multiplying the identity divided by $v^{31}$ by $y$ gives $t^{32}+t$ on both sides. Cancellation as polynomials in $t$ proves the identity even at the zeros of $y$.

The binary linear map $x\mapsto y$ has kernel $\{0,v\}$. Thus the space maps onto a 13-dimensional affine space $Y$. Degrees on $Y$ are preserved by pulling back along this map since it has an affine section on $Y$. The four smaller powers have degree at most three, as each is a product of at most three Frobenius powers. Also $D_v P$ has degree at most three. It suffices to show that $h_c(y)=\mathrm{Tr}(c y^{15})$ has degree four on every such $Y$ for every $c\ne0$.

## Independence along progressions

Write $Y=y_0+\langle u_1,\dots,u_{13}\rangle_{\mathbb F_2}$ with independent $u_j$. Let

$$
w_i=(u_1^{2^i},\ldots,u_{13}^{2^i})\in F^{13}
$$

with indices modulo 29. The rows in any length-13 progression of nonzero step are independent over $F$. For step one, a dependence of $w_0,\ldots,w_{12}$ gives a nonzero binary-linear polynomial $\sum_{i=0}^{12} a_i Z^{2^i}$ vanishing on all $2^{13}$ linear combinations of the $u_j$, impossible by its degree.

For a progression of step $h$, suppose some row is the first dependent row. The span of the preceding rows is stable under coordinatewise $2^h$-th powering, since every generating row maps into the span. Being closed under this operation, it contains all rows in the orbit of its first row. As 29 is prime the orbit visits every index, contradicting independence for step one.

## Finite certificate

Let $B=\{28,0,1,2,3,4\}$. Use the seven disjoint blocks

$$
\{7,8\},\ \{10,11\},\ \{13,14\},\ \{15,16,17\},\ \{18,19\},\ \{21,22\},\ \{24,25\}.
$$

For each subfamily $J$ take the largest intersection of $B\cup\bigcup_{I\in J}I$ with a length-13 progression. Enumerating all 29 starts and 28 nonzero steps in [verify.py](verify.py) gives the following minima over subfamilies of each size.

| Size of $J$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Minimum | 6 | 8 | 8 | 9 | 10 | 11 | 12 | 13 |

[Blocks.lean](LowerBounds/Blocks.lean) proves the required intersection inequalities without relying on this table. Just nine candidate pairs of (start, step) suffice to cover all 128 subfamilies. The Lean proof also checks the cyclic windows used below. The remaining finite-field and selection arguments are given here.

Consequently the rows indexed by $B$ are independent. Modulo their span, the rows in any subfamily of blocks have rank at least the number of blocks in it. We can select one row per block, independent in the quotient.

Here is a proof of this selection rule. Induct on the number of blocks, with the empty family and one block immediate. If a nonempty proper subfamily has rank equal to its size, first choose independent representatives in it. Quotient by their span. Applying the rank hypothesis to the union of that subfamily with any set of remaining blocks proves the hypothesis in the quotient. Finish by induction. If no such subfamily exists, choose a nonzero representative from the first block. Quotienting by its span lowers each remaining rank by at most one, covered by the strict slack for every nonempty remaining subfamily. Apply induction again.

## Isolate one trace summand

Let $S$ consist of indices 4 and 28 and the seven selected indices. For **every** one of the 192 choices, the only cyclic interval of length four missing $S$ is $\{0,1,2,3\}$. This follows from the successive gaps between selected indices from 4 through 28 being at most four. The verifier checks all $192\cdot29$ windows.

Multiply $h_c(y)$ by the product of $y^{2^j}$ over $j\in S$. Upon expanding the trace, summand $i$ is

$$
 c^{2^i}\prod_{j\in S} y^{2^j}\prod_{r=0}^3 y^{2^{i+r}},\qquad 0\le i<29 .
$$

For $i\ne0$ a factor occurs twice. Its square is again binary linear, so this summand has degree at most 12 on $Y$. For $i=0$ the coefficient of the product of all 13 binary coordinates on $Y$ is $c$ times the determinant of the 13 selected rows (the six in $B$ and seven representatives). Indeed the constant terms contribute nothing to this coefficient, and in characteristic two the permanent equals the determinant. The coefficient is nonzero by independence.

The multiplied function has degree 13. The multiplier has degree at most nine, forcing $h_c$ to have degree at least four, and the four Frobenius factors give the matching upper bound. This proves that every indicated difference has degree four on a 14-dimensional space. For larger spaces take a 14-dimensional affine subspace containing the given direction. Thus $f+P$ satisfies H at $d=14$. By [Theorem 1](PROOF.md),

$$
\mathrm{MC}(f+P)\ge 29-14+\lceil29/2\rceil=30.
$$

Finally $f$ has degree at most five by its five Frobenius factors and at least five by the difference calculation. Choosing $P$ to cancel all terms of degree below five gives the homogeneous example. $\square$
