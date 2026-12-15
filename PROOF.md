# From directional differences to a lower bound on AND gates

## 1. The model and the finite theorem

All functions are evaluated on bits. Write $+$ for XOR and multiplication for AND. On $n$ input bits, constants, affine operations over $\mathbb F_2$, copying and fan-out are free. We charge one unit per binary AND. The circuit is finite and acyclic, has one output and can have arbitrary depth. It must agree with the function at every input. Write $\mathrm{MC}(f)$ for its minimum possible cost.

In topological order, the $m$ AND gates take the form

$$
z_i=U_i(x,z_1,\ldots,z_{i-1})V_i(x,z_1,\ldots,z_{i-1}).
$$

The two incoming forms are affine in the displayed **signals**. They may induce high-degree functions of the original input bits. The output is any affine combination of the original inputs and all $z_i$. This representation follows by composing the free operations between AND gates. Conversely, one can implement each displayed affine form for free. Either input of any AND can use earlier AND outputs.

For $2\le d\le n$, say that $f$ has property **H** at $d$ if, for every affine subspace $A\subseteq\mathbb F_2^n$ of dimension at least $d$ and every nonzero $v\in A-A$, the difference

$$
D_v f(x)=f(x)+f(x+v)
$$

takes both values on $A$.

**Theorem 1.** Under H, every circuit in this model satisfies

$$
m\ \ge\ n-d+\lceil n/2\rceil .
$$

In [the formal model](LowerBounds/Defs.lean), the dimension constraint is expressed by presenting a space with at most $n-d$ affine equations. See [the correspondence with the ordinary model](VERIFICATION.md) and the precise quantifiers in the Lean statements.

### Keeping two points while restricting the prefix

Fix a pair of distinct points $a,b$ and a prefix of $p\le\min(m,n-d)$ AND gates. There is an affine subspace $A$ containing both points, of dimension at least $n-p$, on which each prefix output is affine.

Start with the entire cube. On the current space the next incoming forms $U,V$ are affine by induction. If $U(a)=U(b)$, impose $U=U(a)$. If only $V$ agrees, impose $V=V(a)$. In either case the product is affine on the resulting space. In the remaining case both bits flip between the points. Impose $U+V=U(a)+V(a)$. This gives either $UV=U^2=U$ or $UV=U(U+1)=0$. Each step imposes one affine equation satisfied by both points, losing at most one dimension. Earlier affine signals stay affine.

This is the method of affine substitutions. The same method gives the bound $n-d-1$ for affine dispersers noted by [Demenkov and Kulikov, Section 1](https://eccc.weizmann.ac.il/report/2011/026/download/#page=3). Here each equation must also keep the two chosen points.

### The suffix must distinguish every pair

Take $p=\min(m,n-d)$. For each input $x$, let $T(x)$ be the $2(m-p)$ **actual incoming bits** of the remaining AND gates in evaluation order.

Suppose $T(a)=T(b)$ with $a\ne b$. Choose the space $A$ just constructed for this pair, and set $v=a+b$. Translation by $v$ preserves $A$. Every original input and prefix signal has constant $D_v$ on $A$ because it is affine there.

Process the remaining gates in order. Assume each available signal has constant $D_v$ on $A$. Each incoming bit of this gate is an affine combination of available signals, so its difference is constant. Its value at $a$ agrees with its value at $b$ by the transcript collision. Its difference is therefore zero everywhere on $A$. Both incoming bits are invariant under translation by $v$ on $A$, hence so is their product. This proves the induction step. The incoming bits need not be affine on $A$.

This step adapts [Golovnev and Gurumukhani, Lemma 7.1](https://arxiv.org/pdf/2609.22732#page=23). There a collision between the answers of an oblivious degree-2 decision tree yields a translation-invariant subspace. In a circuit the incoming bits need not have bounded degree, so invariance is propagated gate by gate instead.

The final affine combination of signals has constant $D_v$ on $A$, possibly equal to one. This contradicts H since $\dim A\ge n-p\ge d$. Thus $T$ is injective and

$$
2^n\le 2^{2(m-p)}.
$$

In particular $p=m$ is impossible, even if the output uses some inputs directly. Hence $p=n-d$ and $m-p\ge\lceil n/2\rceil$, as claimed. $\square$

## 2. A polynomial-time family

**Corollary 2.** There is a single deterministic polynomial-time language whose length-$n$ Boolean functions satisfy

$$
\mathrm{MC}(f_n)\ge \tfrac32 n-O(\log n)
$$

for all sufficiently large $n$.

**External input.** We use the polynomial-time construction of directional affine dispersers with threshold $O(\log n)$, stated in [Golovnev and Gurumukhani, Definition 3.16 and Theorem 3.17](https://arxiv.org/pdf/2609.22732#page=16) and attributed there to Li and Zhong. That definition asks for a nonconstant difference on each qualifying affine space for every nonzero direction, including the directions required by H. Fix an integer $C$ large enough and use $d=C\lceil\log_2 n\rceil$ for large $n$. Apply Theorem 1. Define the finitely many small lengths arbitrarily.

Here is the link with [Li and Zhong, Algorithm 6 and Theorem 6.5](https://arxiv.org/pdf/2404.17013#page=35). Use error $1/4$, a uniform variable $X$ on the affine space, and the fixed-point-free affine translation $X\mapsto X+v$. The extractor guarantee puts the joint law of $(f_n(X),f_n(X+v))$ within statistical distance $1/4$ of $(U,f_n(X+v))$, where $U$ is an independent fair bit. If the XOR of the first pair were constant, the event that the XOR equals that constant would have probabilities $1$ and $1/2$ under the two laws. This is impossible. The extractor construction and its proof are external to this note.

[Family.lean](LowerBounds/Family.lean) starts from the distance bound on events over pairs of bits. Taking either XOR event gives [Translation.lean](LowerBounds/Translation.lean) the bound $1/2+1/4=3/4$ on the probability of each of the two XOR events. It suffices that this hold for translations within the given space. In finite arithmetic the conclusion of Theorem 1 implies $3n\le 2m+2d$ and hence $4n\le 3m$ whenever $6d\le n$. The formal family theorem uses $C(\lfloor\log_2 n\rfloor+1)$ for its threshold. This dominates the threshold used above, so the same external construction qualifies.

The [ICALP 2024 proceedings version, Theorem 6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol297-icalp2024/LIPIcs.ICALP.2024.108/LIPIcs.ICALP.2024.108.pdf#page=4) also suffices for a polylogarithmic loss. In either case one may take $a=4/3$ in the question about a fixed $a>1$ posed by [Kojevnikov and Kulikov, Section 4](https://www.lirmm.fr/~ashen/nafit/2010-kulikov.pdf#page=7) and [Demenkov and Kulikov, Section 5](https://eccc.weizmann.ac.il/report/2011/026/download/#page=11).

## 3. A small case attaining the finite bound

On inputs $a,b,c,d,e,h$ set

$$
s=(b+c)(d+h),\quad t=a(b+s),\quad u=d(c+s),\quad f=(e+u)(h+t+u).
$$

This gives four AND gates. Index the truth table by the integer $a+2b+4c+8d+16e+32h$, putting the value at index zero in the least significant bit. The table in hexadecimal is `075f800020884c00`.

[verify.py](verify.py) evaluates all 64 inputs. For every nonzero six-bit normal $w$ and every bit $r$, it takes $A=\{x:w\cdot x=r\}$. For every nonzero $v$ with $w\cdot v=0$, it checks both difference values occur on $A$. These are all $63\cdot2\cdot31=3906$ hyperplane-direction pairs. The full space case follows by picking any hyperplane parallel to a given direction. H holds at dimension five. Theorem 1 gives $6-5+3=4$, proving exact cost. The prefix in the proof has one AND gate. This example tests the use of a nonempty prefix.

[Six.lean](LowerBounds/Six.lean) takes a second route to H. It uses the fact that the pairwise differences inside each level set of every nonzero derivative span the cube. The [verification guide](VERIFICATION.md) gives the six spanning vectors and explains why they suffice.

For an example with cost strictly above the number of inputs, see [the 29-bit degree-five construction](DEGREE5.md).
