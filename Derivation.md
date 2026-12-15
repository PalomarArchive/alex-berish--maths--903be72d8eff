# Three factorial squares: a signed cyclic argument

The question is whether the factorial of a nonnegative integer plus one can be a square outside the three known cases. Our answer uses **two different signed inputs** to one cyclic height theorem. The choice at a prime is made *after* we know its valuation. We do not need to guess which side of a factorization contains the large primes.

This is a separate argument from the [dihedral preprint](https://doi.org/10.5281/zenodo.25230146). In particular, its height estimate is not inequality (1) of that preprint. Its finite computation has a different cutoff and uses kernel reduction.

## Statement

For $n,m\in\mathbb N$, including zero,
$$
 n!+1=m^2 \quad\Longleftrightarrow\quad
 (n,m)\in\{(4,5),(5,11),(7,71)\}.
$$
The index assertion is the set equality in [Erdős 398](https://github.com/google-deepmind/formal-conjectures/blob/91804c04e56b45f7b1a8c398737b9df77a3118d8/FormalConjectures/ErdosProblems/398.lean). Only the statement is used.

## A signed height bound

Write $x=v_p(|X|)$ and $t=v_p(|X-1|)$. They cannot both be positive. Define
$$
 g(x,t)=\begin{cases}
  \min(0,x/6-1),&x>0,\\
  0,&x=0,\ t<3,\\
  0.40t,&x=0,\ 3\le t<5,\\
  0.44t,&x=0,\ 5\le t<12,\\
  0.46t,&x=0,\ 12\le t .
 \end{cases}
$$

**Signed estimate.** For every integer $X$ with $\log |X|\ge27$,
$$
 \sum_p g\big(v_p(|X|),v_p(|X-1|)\big)\log p
 \ \le\ \tfrac13\log |X|+5.                                      \tag{1}
$$
The sum has finite support. The formal variant in this project carries $n$ as an explicit parameter, assumes both absolute values divide $n!$, and sums through $n$. This gives the displayed form by taking $n$ at least both absolute values.

### Proof of (1)

The external input is the [spectral inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/SpectralBound/Inequality.lean) of OpenAI's Beal formalization. Use the cyclic comparison obtained by applying `global_of_spectral` with `localBridge`. All upstream names in what follows refer to the namespace `OAI.NumberTheory.Beal.Cyclic`. The input is an intermediate inequality, **not** the conclusion of Beal's conjecture.

Put $z^2=X$ in $\overline{\mathbb Q}$, $R=\{z,-z,z^{-1},-z^{-1}\}$, and use the two rows $(z,1),(-z,1)$ of the six-sheet test. Its shape is hexagonal (degree $3$), with $q=31/8$. Take either root of the associated quadratic. Every embedding permutes the square roots of $X$ and commutes with inversion. Hence $R$ is inverse-stable, has at most four elements, and avoids $0,1,-1$. Neither rationality of $z$ nor distinctness of four images under the Galois action is needed.

For each prime the fixed subtraction in the six-sheet comparison is
$\ell_p=\mathbf1_{p=2}+\tfrac12\mathbf1_{p=3}$.
We exhibit admissible local gains for the two rows with average at least $g(x,t)-\ell_p$. Here "admissible" means the predicate `Shape.Local` in the cited source. Fix any embedding into the algebraic closure of the $p$-adics and write $r$ for the image of $z$.

* If $t<3$, use the inactive alternative for both roots. For $x=0$ put $D=0$; otherwise put $D=1$. The integral jet bound and exact valuation give `JExact` for $X$ with parameters $(x,x-D)$: use the integral bound of order zero for a unit, and the bound $x-1$ otherwise. The power lemma transfers this to the root with valuation $x/2$ and relative loss $D+\mathbf1_{p=2}$. Write $v=\tfrac12\mathbf1_{p=3}$, so the wild term equals $2v$. Both inequalities required of the inactive gain follow from
$$
 g(x,t)\le0,\qquad g(x,t)\le x/6-D :
\quad g(x,t)-\ell_p\le
 \min\{-v,v-2v-D-\mathbf1_{p=2}+x/6\}.
$$
* If $t\ge3$, then $x=0$. Use `Fiber.Input.gain` at $X,1$ with zero tax. Both are units with integral jets of order at least zero; $X-1$ has the integral jet bound $t-1$ and valuation $t$. Choose $(M,j)$ to be $(3,0.40026)$, $(5,0.44)$, or $(12,0.46)$ according as $t$ lies in $[3,5),[5,12)$, or $[12,\infty)$. Thus $M\le t$ and $g(0,t)\le jt$.

For the admissibility test `Fiber.Valid`, each pair has $M\ge3$, $j\le(2/3)(M-1)/M$. For the remaining inequality let
$$
 c=\sqrt q\big(\exp(-\sigma_+/2)+\exp(-\sigma_-/2)\big),
 \qquad \sigma_+=\tfrac14\log(4/3),\quad \sigma_-=\tfrac14\log12 .
$$
The mean unit gain is
$(c\sqrt{1-1/M^2}-2)/(q-1)$.
The certificate `Fiber.valid_six` gives its lower bound $0.40026$ at $M=3$. Since $\sqrt{8/9}\le0.94281$, this implies $c\ge3.3418$.
Now $\sqrt{24/25}\ge0.97979$ and $\sqrt{143/144}\ge0.995$ give the two other lower bounds. All decimals here denote exact rationals. This proves local admissibility at every prime, including the primes in the fixed subtraction.

For both rows the normalized minimum valuation of numerator and denominator is zero at every finite place. Thus we take zero for the cap in the global comparison. At infinity the required logarithm is
$\log(|X|^{1/3}+1)\le A=(\log |X|)/3+1$, and $A\ge9$. The gain function has finite support because away from $6X(X-1)$ it vanishes. In the notation of the cited source the global comparison gives
$$
 \sum_p (g(x,t)-\ell_p)\log p
 \le A+\delta+\max\{0,\log(3|R|/2)+\operatorname{budget}(q)\}.
$$
As $3|R|/2\le6$, `Fiber.expense_six` bounds the terms following $A$, **including** the restored $(\log3)/2+\log2$, by $3.002$. Hence the right side after restoration is at most $(\log|X|)/3+4.002$, proving (1). The files `FiberLocal.lean` and `FiberGlobal.lean` make the identification with the local and global hypotheses explicit.

## Accounting for low prime powers

For $n\ge49152$, $m$ is odd. In a solution set $U=(m+1)/2,\ V=(m-1)/2$; then $U=V+1,\ V>0,\ 4UV=n!$. Take **both** signs $X=U$ and $X=-V$. Their absolute values and shifted absolute values are $(U,V)$ and $(V,U)$, respectively. For each prime $p$ the resulting pair of valuation arguments is $(k,0),(0,k)$, where $k=v_p(UV)$, since consecutive integers are coprime.

The two gains cover $0.46k$ completely for $k\ge12$. Smaller exponents require an allowance. Define the period-twelve weight on integers $j\ge0$ by
$$
 W(j)=1.30j-\lfloor j/2\rfloor-2.21\lfloor j/3\rfloor
      -0.40\lfloor j/4\rfloor+0.16\lfloor j/6\rfloor+0.12\lfloor j/12\rfloor .
$$
The increment from $j$ to $j+12$ is zero. Its values for $0,\ldots,11$, multiplied by $100$, are
$$
 (0,130,160,69,59,189,14,144,134,43,73,203).
$$
They are nonnegative and satisfy $g(0,k)+g(k,0)+W(k)\ge0.46k$ for each $0\le k<12$ by substitution. To replace $W(k)$ by $W(\lfloor n/p\rfloor)$, there is a small caveat. If $\lfloor n/p\rfloor\ge14$, then $k\ge 14-v_p(4)\ge12$ and we need no allowance at all. Otherwise $n<14p$, so $p>14$ and $p^2>n$; thus $k=\lfloor n/p\rfloor$. This handles the full power of 2 in $4UV$.

Let $\Lambda$ be the von Mangoldt function, and put $C(n)=\sum_{d\le n} W(\lfloor n/d\rfloor)\Lambda(d)$ with $d\ge1$. By nonnegativity this controls the allowance over primes alone. Summing and applying (1) in both orders gives
$$
 \tfrac{19}{150}\log(UV)\ \le\ C(n)+16.                           \tag{2}
$$
Indeed, if $\log(UV)>60$, then $U\le2V$ gives $\log U\ge\log V>27$, and even $10$ in place of $16$ suffices. If $\log(UV)\le60$, (2) is immediate from $C(n)\ge0$.

## A numerical cutoff without prime distribution estimates

Write $L(x)=\log(\lfloor x\rfloor!)$. The identity $\sum_{d\mid k}\Lambda(d)=\log k$ and interchange of finite sums give
$$
 C(n)=\sum_{a\in\{1,2,3,4,6,12\}} c_a L(n/a),\qquad
 (c_1,c_2,c_3,c_4,c_6,c_{12})=(1.30,-1,-2.21,-0.40,0.16,0.12).
$$
Indeed $\lfloor\lfloor n/d\rfloor/a\rfloor=\lfloor\lfloor n/a\rfloor/d\rfloor$. For $x\ge1$, comparison with the integral of $\log t$ gives
$$
 x\log x-x-\log x\le L(x)\le x\log x-x+1+\log x.
$$
For the lower bound, integrate up to $\lfloor x\rfloor$ and bound the tail by $\log x$; for the upper bound use the rightmost term in addition to the integral. Since $\sum_a c_a/a=0$, the $n\log n$ and linear terms without a logarithm cancel. The remaining coefficient of $n$ is
$$
 -\sum_a\frac{c_a\log a}a=\frac{49}{75}\log 2+\frac{7}{10}\log3<1.23.
$$
Using $\sum_a |c_a|<6$, we have $C(n)\le1.23n+6(1+\log n)$.

For $n\ge49152$, use
$\log n>10.79,\ \log n\le n/1024+6,\ \log4<1.4$.
For instance the lower bound follows by applying $\log y\le y-1$ to $y=2^{156}/49152^{10}$, and the upper by applying it to $y=n/1024$, using $0.693147180<\log2<0.693147181$.
Since $\log(UV)=\log(n!)-\log 4\ge n\log n-n+1-\log 4$, (2) implies
$$
 \left(\frac{19}{150}\cdot9.79-1.23-\frac6{1024}\right)n
 <58+\frac{19}{150}\cdot0.4 .
$$
The left side is greater than $0.004n$, contradicting $n\ge49152$.

## The finite certificate

For every integer $0\le i<49152$ other than $4,5,7$ the certificate supplies integers $d,t$ such that
$$
 d\equiv3\pmod4,\quad d\mid T,\quad
 ((i!\bmod T)+1)t^2+1\equiv0\pmod d .
$$
Here $T$ is the explicitly encoded common modulus. If $i!+1=m^2$, these conditions imply $d\mid(mt)^2+1$. This is impossible: a prime $3\bmod4$ divides $d$ and cannot divide a square plus one. The formal proof even avoids prime factorization. If $d$ is the least positive counterexample, choose the even one of the residue of $mt$ and its reflection modulo $d$, calling it $u$. The residue cannot be zero, so $0<u<d$. Then $d'=(u^2+1)/d$ is positive, smaller than $d$ and $3\bmod4$, another counterexample.

The computation advances the residue from $i!$ to $(i+1)!$ by multiplication by $i+1$ modulo $T$. It starts at $0!=1$. In `Brocard/Windows.lean` each of 64 blocks covers 768 consecutive indices. Each block's input is tied to the preceding output by the proved composition rule `Brocard.Cert.join`; an incorrect skip or boundary residue cannot go undetected. The computation uses kernel reduction. No primality test, search heuristic, C calculation or JavaScript generator is part of the logical assumptions.

Finally $4!+1=25,\ 5!+1=121,\ 7!+1=5041$. The square roots $5,11,71$ are unique in the nonnegative integers, giving both directions of both statements.
