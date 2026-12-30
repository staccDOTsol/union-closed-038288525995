# Frankl bounds and a sharp rational HGR theorem

Local verification on 2026-12-30. Baseline `c18b36763fc76bf1c4c03aa5a66ee7f5f14aebb9` plus the existing 90-theorem working tree. No external push.

| Result | Bound | Evidence |
|---|---|---|
| Conditional resampling | **$c_{\mathrm{UC}}\ge 0.400000994930761064$** | Shifted version of the Yang–Zhang argument, 76,044 corner tests, 65,387 supporting planes and a small-entropy estimate |
| Independent protocol plus Example 5 | **$c_{\mathrm{UC}}\ge b_c$**, the exact endpoint of this product argument | Scalar entropy proof below, with all numerical tests in [EntropyEndpoint.lean](EntropyEndpoint.lean) |
| Same protocol with rational $\ell_2$ | **$c_{\mathrm{UC}}\ge 0.3828852599667977965582045552029098018703$** | Explicit rounding margin, less than $10^{-40}$ below $b_c$ |
| Sequential Example 5 over `Rat` | Sharp factor **$\rho_2=\ell_2^2/4$** at every positive depth | [HGRInvariance.lean](HGRInvariance.lean#L955), including arbitrary adaptive policies |

Here $c_{\mathrm{UC}}$ is the infimum, over finite union-closed families containing a nonempty set, of their maximum element frequency. A strict bound for each family implies a weak bound for the infimum. The old repository value was $0.38288525995$.

**Proof boundary.** The HGR theorem is formalized end to end for the file's rational policies. The Frankl bounds are computer-assisted mathematical arguments. Lean checks the finite arithmetic described below. The entropy, calculus and probability arguments are written proofs. The large resampling table is checked by [certify_two_step.py](certify_two_step.py) outside Lean. Neither script output nor a decimal literal is a Lean theorem about all union-closed families.

**Scope and priority.** The comparisons here use the repository's baseline. [Bhattacharjee and Bhattacharya](https://zenodo.org/records/23645724) already report the entropy endpoint. [Yang and Zhang](https://hexagonmath.org/2612.01413v1) supply the resampling method and data for $2/5$. The adjustment of their threshold is derived below. Hexagon marks that version as primarily AI-generated with no human checking reported. [Dumitru](https://hexagonmath.org/2612.04815v1) reports a higher bound by another argument, which was not verified here. No claim of a world record or a resolution of Frankl's conjecture is intended.

## 1. Reaching the product ceiling

Write $H(x)=-x\log x-(1-x)\log(1-x)$ with natural logs and $0\log 0=0$. Let

$$
J(x)=xH(x)-\tfrac12 H(x^2),\qquad
r_\tau(x,y)=xy[1+\tau(1-x)(1-y)],\qquad
g_\tau(x)=r_\tau(x,x).
$$

The unique maximizer $X$ of $J$ is the interior root of
$J'(x)=-(1-x)\log(1-x)-x\log(1+x)$.
Indeed $J''=\log((1-x)/(1+x))+1/(1+x)$ decreases strictly from 1 to $-\infty$. Thus $J'$ rises from zero and then falls to $-\log 2$. Set

$$
a_*=\frac{2J(X)}{\log 2}=\frac{(1-X)\log(1+X)}{\log 2},\qquad
m_*=\frac{1+a_*}{2},\quad b_c=1-m_*,\qquad
\tau_*=\frac{1/2-X^2}{X^2(1-X)^2}.
$$

The second formula for $a_*$ follows by expanding $2J$ and using $J'(X)=0$. In particular $g_{\tau_*}(X)=1/2$. The integer checks in §2 give $0<\tau_*<1/2$ and $a_*>23/100$.

### The scalar inequality

For $0\le x\le1$ we claim

$$
f(x)=a_* H(g_{\tau_*}(x))-2J(x)\ \ge 0.
$$

We have $f(0)=f'(0)=f(X)=f'(X)=f(1)=0$. At zero $g'(x)=O(x)$ and $H'(g(x))=O(1+|\log x|)$, so $f'$ extends continuously to zero. At $X$ use $H'(1/2)=0$. We show $f^{(5)}<0$ throughout the open interval.

For any positive quartic or lower-degree polynomial $C$ and its successive derivatives $p,q,r,s$, direct differentiation gives
$(C\log C)^{(5)}=N(C,p,q,r,s)/C^4$, where

$$
N(C,p,q,r,s)=(5ps+10qr)C^3-(10p^2r+15pq^2)C^2+20p^3qC-6p^5.
$$

Put $x=y/d$, $d=1+y$, $h=1+2y$, $\tau=u/w$, $w=1+u$. For $y>0,u\ge0$ define

$$
\begin{aligned}
A&=y^2(wd^2+u), &B&=whd^2-uy^2,\\
p&=2y(wd^2+u(1-y)), &q&=2wd^2+2u(1-4y+y^2),\\
r&=12u(y-1), &s&=24u.
\end{aligned}
$$

Then $g=A/(wd^4)$, $1-g=B/(wd^4)$ and the four **$x$ derivatives** of $g$ are $p/(wd^3),q/(wd^2),r/(wd),s/w$. Also $2J^{(5)}=-4d^3-4d^3/h^3-12d^4/h^4$. Hence for $a=23/100$, multiplication of $-(aH(g)-2J)^{(5)}$ by $100wh^4 A^4 B^4>0$ gives

$$
\begin{aligned}
P(y,u)={}&23dh^4\big[N(A,p,q,r,s)B^4+N(B,-p,-q,-r,-s)A^4\big]\\
&-100w\big[4d^3(1+h^4)+12d^4\big]A^4B^4.
\end{aligned}
$$

The [integer certificate](EntropyEndpoint.lean#L35) checks **all 320 coefficients** of $y^i u^j$ for $5\le i\le36$, $0\le j\le9$ are positive, with no other terms. To see how, split the expression into two polynomials with nonnegative integer coefficients by distributing signs. Each has $u$-degree at most 9 by inspection, including before cancellation. The sum of their values at $(1,1)$ is below $R=2^{64}$ by `no_carry`. Thus the base-$R$ digits of each at $(R^{10},R)$ are exactly its coefficients, in slots $10i+j$. `coefficient_signs` checks the first 50 slots are zero on both sides, the next 320 comparisons are strict, and both quotients end at zero. This is an exact coefficient check with no sampling. Since $2J^{(5)}<0$, positivity at $a=23/100$ implies $-(H(g))^{(5)}>0$, so increasing $a$ to $a_*$ preserves the sign.

For $t\in(0,1)$ distinct from $X$, let $p_0(x)=x^2(x-X)^2(x-1)$ and $k=f(t)/p_0(t)$. The function $f-kp_0$ vanishes at $0,t,X,1$. Rolle's theorem gives three derivative zeros in the open gaps and two more at $0,X$. Four more applications give $120k=f^{(5)}(\xi)<0$ at an interior point. No derivative at 1 is needed. Since $p_0(t)<0$, $f(t)>0$. This proves the claim including its boundary cases.

### From one variable to two

The logarithm series gives the exact identity

$$
xH(y)+yH(x)-H(xy)=
\sum_{j=1}^{\infty}\frac{x(1-x^j)y(1-y^j)}{j(j+1)}.
$$

For instance expand $H(x)/x=-\log x+1-\sum_{j\ge1}x^j/[j(j+1)]$ first in the interior. The series on the right converges uniformly on the closed square. Cauchy–Schwarz bounds it by $2\sqrt{J(x)J(y)}$. Thus whenever $2J\le aH(g_\tau)$, setting $\psi(x)=\sqrt{H(g_\tau(x))}$ gives

$$
H(xy)+a\psi(x)\psi(y)\ge xH(y)+yH(x). \tag{1}
$$

### The correlated protocol supplies the product

For $0\le\tau\le1/2$ we also have

$$
H(r_\tau(x,y))\ge\psi(x)\psi(y). \tag{2}
$$

In the open square let $r=r_\tau(x,y)$, $W=r/(xy)$, $A=1+\tau(1-2x)(1-y)$, $B=1+\tau(1-2y)(1-x)$. With $h=\log((1-r)/r)$, $L=-\log(1-r)$, put $v=rh/H(r)$ and $b=r\,dv/dr=v(1-v)-r/((1-r)H(r))$. Differentiating gives

$$
\partial_{xy}\log H(r)=\frac{bAB/(xy)+v\tau}{W^2}.
$$

Both $A$ and $B$ are positive. If $r\ge1/2$, $v\le0$ and $b<0$. Otherwise $h>0$ and

$$
b+\frac{vr}{1-r}
=\frac{r\,[r^2h^2+(L-r)h-L]}{(1-r)H(r)^2}<0 .
$$

Indeed $0\le L-r\le r^2/[2(1-r)]\le r^2$, $L\ge r$, and $rh(h+1)<1$. For the last inequality put $z=-\log r>h$ and use $e^z-z(z+1)\ge1-z^2/2+z^3/6\ge1/3$. Also $WAB\ge\tau$. If either coordinate is at most $1/2$, one factor is at least 1 and the other at least $1-\tau$. Otherwise both are at least $1-\tau/2$. Consequently $bAB/(xy)+v\tau<0$. Integrating the mixed derivative over the square with opposite corners $(x,x)$ and $(y,y)$, then using symmetry, exponentiating, and passing to boundary limits proves (2).

### Why the endpoint suffices

Take a uniform random member of a family of size $N>1$ and reveal its bits in a fixed order. For any coordinate write $x$ for the probability of absence conditional on its own prefix, $\mu=\mathbb{E} x$ and $e=\mathbb{E} H(x)$. The sum of the $e$'s is $\log N$. For an infinite ground set with only finitely many members in the family, one coordinate per distinct incidence column suffices.

Compare two protocols for generating a pair of members. The first samples independently. In the second, at each coordinate use a fresh shared uniform sign $S$ and conditionally independent draws with absence probabilities $x+S\sqrt{\tau}\,x(1-x)$ and the corresponding expression for $y$. These lie in $[0,1]$. Each member has the original law. Given both prefixes the probability of absence from the union is $r_\tau(x,y)$. Given the past signs the two prefixes are independent and identically distributed.

Conditioning on both prefixes gives a lower bound on the current union entropy increment. In the independent protocol it is at least $\mathbb{E}_{\rm iid} H(xy)$. In the correlated protocol (2) and conditioning on past signs give a lower bound $(\mathbb{E}\psi(x))^2$ by Jensen. Weight the two **entropies** by $1/(1+a)$ and $a/(1+a)$. Integrating (1) against independent copies gives at least $\mu e/m$ per coordinate, where $m=(1+a)/2$. If every frequency were less than $1-m$, every $\mu$ would exceed $m$. The sum would exceed $\log N$, though both unions belong to the family. A singleton family has maximum frequency 1.

This proves $c_{\mathrm{UC}}\ge b_c$ at $(a_*,\tau_*)$. Equality in the scalar test is harmless because strictness comes from $\mu>m$. This agrees with the scope of [Costa and Sadhu, §§6–7](https://arxiv.org/pdf/2610.02295) and [Liu's coupling](https://arxiv.org/abs/2306.08824). No fixed gain factor greater than one at $\mu=m_*$ is asserted.

## 2. Exact arithmetic and the rational coupling

[EntropyEndpoint.lean](EntropyEndpoint.lean#L76) uses $10^{60}$ as the scale for a logarithm. Reduce each argument to $1\le n/d\le2$ using powers of two. For $z=(n-d)/(n+d)\in[0,1/3]$, sum $2z^k/k$ for odd $k=1,\ldots,127$, flooring each scaled term. The scaled omitted tail is at most $2\cdot10^{60}\cdot9/(8\cdot129\cdot3^{129})<1$. Adding 65 units therefore gives an upper bound. The root tests use $\log(1/(1-x))=\log2+\log(1/(2(1-x)))$.

The theorems `left_sign`, `right_sign` and `endpoint_enclosure` give the cross-products for the following open intervals. The right endpoint in each row is one unit above the left in the last place shown.

| Quantity | Strict lower endpoint | Width |
|---|---|---|
| $X$ | `0.690907738725407754557261116504642918380781234` | $10^{-45}$ |
| $b_c$ | `0.38288525996679779655820455520290980187032023` | $10^{-44}$ |

In particular for $L/D<X<U/D$ the quantity $a_*$ is bounded below by $(1-U/D)\log(1+L/D)/\log2$ and above by $(1-L/D)\log(1+U/D)/\log2$, with outward rounding of all three logs. The bounds on $\tau_*$ use the numerator and denominator separately.

Choose the terminating decimals

$$
\ell_2=0.704680613832631560200631723633756777416,\qquad
c_2=0.3828852599667977965582045552029098018703 .
$$

Put $\tau_2=\ell_2^2$, $a_2=1-2c_2$, $\delta=10^{-40}$. The checks `tau_enclosure` and `perturbation_slack` give $|\tau_2-\tau_*|<\delta$, $0<\tau_2<1/2$, and $a_2(1-\delta)>a_*$. For $g_*=g_{\tau_*}$, $x^2\le g_*(x)\le x$. Hence

$$
|g_{\tau_2}(x)-g_*(x)|\le\delta x^2(1-x)^2\le\delta\min(g_*(x),1-g_*(x)).
$$

So $g_{\tau_2}(x)=(1-\delta)g_*(x)+\delta v$ for some $v\in[0,1]$. Entropy concavity gives $a_2 H(g_{\tau_2})\ge a_* H(g_*)\ge2J$. The same argument in §1 now uses only rational protocol parameters. `strict_improvement` checks

$$
c_2-\frac{7657705199}{20000000000}
=\frac{167977965582045552029098018703}{10^{40}}>0,\qquad
0<b_c-c_2<10^{-40}.
$$

### What the HGR file proves at this very parameter

[ratRing](HGRInvariance.lean#L955) supplies every law of the file's `OrdRing` from Lean's built-in rationals. [rat_pi5_sequential_hgr](HGRInvariance.lean#L1011) works for every rational $\ell\in[0,1]$. For the above $\ell_2$, [ell₂_sequential_hgr](HGRInvariance.lean#L1031) proves for every pair of rational adaptive policies and rational observables on their length-$n$ histories

$$
\operatorname{Cov}(F,G)^2\le \rho_2^2\,\operatorname{Var}(F)\operatorname{Var}(G),\qquad
\rho_2=\frac{124143691877883601545982611759275709228600877256291463938361697114178341909264}{10^{78}} .
$$

The normalization includes zero variances. [ell₂_fair_sharp](HGRInvariance.lean#L1038) gives equality for the two first-bit signs whenever both first bits are fair, regardless of subsequent policies. [ell₂_optimal](HGRInvariance.lean#L1055) proves that a rational $b$ bounds absolute covariance uniformly for unit-variance observables at depth $n+1$ **if and only if** $\rho_2\le b$. The audit kernel-checks the parameter shared with the entropy calculation. This quantifies Example 5. The sharp HGR estimate alone supplies no entropy improvement.

## 3. Going past the ceiling by resampling two pairs

The starting point is [Yang and Zhang, version 1, §§1–5](https://hexagonmath.org/pdf/2612.01413v1). The inputs from that paper are the entropy reduction (Lemma 2), its supporting-plane lemma (Lemma 3), and the integer table. The following calculation changes the mean threshold and checks its effect on both entropy regimes. Write

$$
\eta=\frac{994930761064}{10^{18}},\qquad m_3=\frac35-\eta,\qquad
c_3=1-m_3=0.400000994930761064 .
$$

Take independent uniform members $X,Y$ and record their union $Z$ with one auxiliary binary label at each occupied coordinate. Sample two independent pairs $A,B$ from the conditional law given **the entire record**. Form $A_i\cup B_j$ for $i,j=1,2$. Each such union belongs to the family. The dependence on the full record and the comparison of five unions take this construction outside the single-coordinate mixture in §1.

At a coordinate let $x,y$ be the two independent prefix forecasts of absence in the original pair, $m=\mathbb{E}x$, $e=\mathbb{E}H(x)$. Write $J_0$ for the indicator of occupation in $Z$ and $P=(x(1-y),y(1-x),(1-x)(1-y))$. Thus $P$ lists the three probabilities of the occupied states given those prefixes, before conditioning on occupation. The reference probabilities $R_j$ on these states are mixed with $\lambda=(4/5,1/5)$ to give $R$. In state $d$ the label has law $\lambda_j R_j(d)/R(d)$. Draw the labels independently conditional on $X,Y$. Unoccupied sites use a dummy label.

For clarity, the entropy comparison is
$$
\sum_{i,j} H(A_i\cup B_j)+3H(Z)-7H(X)\ \ge\ \sum_k\Delta_k ,
$$
where at site $k$
$$
\Delta_k=5e+6\mathbb{E}\sum_d P_d\log R(d)
+\mathbb{E}[J_0(W(t,q)+3D(q\Vert\rho))].
$$
Here $H$ also denotes Shannon entropy and $D$ is relative entropy. Given the previous bits of both pairs and the previous labels, let $z$ be the probability of vacancy, $t=z/(1-z)$, and $q$ the conditional law given occupation of the four split/split classes plus their complement. The reference $\rho$ is obtained by mixing the two reference laws for the two pairs using the same label. If $z=1$ the last term is zero. With $G(v)=v\log v$,
$$
W(t,q)=G(1+t)+3G(t)-\sum_{i=1}^4 [G(t+q_i)+G(1-q_i)] .
$$

One way to check the accounting is to let $L$ be the label word. The joint entropy of $(A,B,L)$ is $2H(X,Y,L)-H(Z,L)$ by conditional independence. The four conditional cross-union bit entropies sum to $3H(z)+(1-z)W(t,q)$, since their absence probabilities are $z+(1-z)q_i$. Substituting the joint entropy identity cancels the $3H(z)$ terms. Upper-bound $H(L\mid Z)$ by the cross entropy against the product label weights, and expand $H(L\mid X,Y)$ by the label rule. Grouping the states and label into the five classes can only decrease the resulting relative entropy. This gives the displayed form of Lemma 2.

### Small entropy, including the change in the mean

The case $e=0$ contributes zero with deterministic reference states. For $0<e\le1/5000$ the two references both equal $P/(1-xy)$ wherever defined. Let $B_0=\mathbb{E}[x\sqrt{1-x}]$, $u=\mathbb{E} H(xy)$, $S=(x+y-2xy)/(1-xy)$ (zero at $xy=1$), $V=\mathbb{E}[(1-xy)S\sqrt{1-S^2}]$. For $m\ge0.5999$ the estimates needed are
$$
\Delta_k\ge6u-7e+\frac{5V^2}{2(1-m^2)},\qquad
u\ge2me-2\log(2) B_0^2,\qquad
V\ge2(1-m-e/2)_+(\sqrt2 B_0-e/4)_+.
$$
Here $r_+=\max(r,0)$. These estimates still hold at the slightly lower mean for the following reasons.

* For total split/split mass $w$ and reference mass $v=S^A S^B$, concavity in the allocation to the four classes gives $W\ge H(w)$ by putting all mass in one class. The minimum of $H(w)+3D_{\rm bin}(w\Vert v)$ is $-2\log(v^{3/2}+(1-v)^{3/2})\ge(5/2)v(1-v)$. Indeed put $p=v(1-v)$ and use $-\log(1-r)\ge r+r^2/2$ at $r=3p-2p^{3/2}\ge2p$. Since $1-ab\ge\sqrt{(1-a^2)(1-b^2)}$, conditional independence given the record followed by Cauchy–Schwarz gives the $V^2/(1-m^2)$ term. The other two terms come from splitting the entropy of the original pair by occupation.
* For the second estimate use the series in §1. Its diagonal after removing $x^2$ is the integral on $[x,1]^2$ of $K(ab)$, $K(z)=\sum_{j\ge1}jz^{j-1}/(j+1)$. We have $(1-z)K(z)=1/2+\sum_{j\ge1}z^j/[(j+1)(j+2)]\le (1+\sqrt z)/2$. Thus $K(ab)\le1/(2-a-b)$, whose integral is $2(1-x)\log2$. Cauchy–Schwarz gives the claimed estimate after averaging.
* For the third, $S\ge x$ and $1-S=(1-x)(1-y)/(1-xy)$ give $\sqrt{1-S^2}\ge\sqrt{1-x^2}\sqrt{1-y}$. Apply this separately to the two symmetric terms in $(1-xy)S$. Use $(1-y)-(1-y)^{3/2}\le y(1-y)\le H(y)/2$ and $\sqrt2-\sqrt{1+x}\le(1-x)/2$.

Under the law weighted by $x/m$, the mean of $\sqrt{1-x}$ is $b=B_0/m$. Cauchy–Schwarz gives $b^2\le e/m<1/50^2$. The function $t^2(1-2\log t)$ lies above its tangent at $b$ on $[0,1]$. It is convex to $1/\exp(1)$ and concave thereafter, and that tangent evaluated at 1 has value at most $9/50^2+16/50<1$. Now $H(x)\ge x(1-x)(1-\log(1-x))$ gives $e/m\ge b^2(1-2\log b)$. First $\log 50>7/2$ implies $b<1/150$, then $\log 150>5$ implies $B_0^2\le me/11$.

Set $a=B_0/\sqrt e$. Since $12\log 2<25/3$ and $\sqrt e/4<0.004$,
$$
\frac{\Delta_k}{e}\ge
12m-7-\frac{25}3 a^2+
10\frac{(1-m-0.0001)_+^2}{1-m^2}(\sqrt2 a-0.004)_+^2 .
$$
The fraction is at most $(1-m)/(1+m)<0.251$, so the bound decreases in $a\ge0$ as $20\cdot0.251<25/3$. At $a=\sqrt{m/11}$ we have $\sqrt2a-0.004>0.326$. Using $(v-0.0001)_+^2\ge v(v-0.0002)$ for $v\ge0$ gives
$$
\Delta_k/e\ \ge\ (12-25/33)m-7+
10(0.326)^2\frac{0.9998-m}{1+m}.
$$
The right side is increasing and already exceeds $0.009$ at $m=0.5999$. All scalar inequalities here, including the range reduction for the logs, are checked in the `TwoStep` namespace of [EntropyEndpoint.lean](EntropyEndpoint.lean).

### The shifted test on the rest of the entropy range

The original table covers $1/5000\le e\le0.7$ in 12 consecutive bands. We use it unchanged. In a band $[\ell,r]$, the grid supplies piecewise linear nonnegative $K,L,M$, with $L\le5/2$. Define
$$
I_s(x,y)=(x-s)K(y)+(H(x)-\ell)L(y)+(r-H(x))M(y).
$$
For each rectangle choose the supplied record $(s,a,u,g,v)$ using the later grid interval first. Assign each grid knot to one neighboring interval by a fixed rule and keep the original order on ties. Apply this orientation to each pair using only its own past. Reversing either orientation permutes the four split classes, preserving the entropy sum. Exchanging the records simply transposes those classes, so unordered pairs suffice. Its two label references use split probabilities $s+u/2$ and $s-2u$ and split proportions $(a,1-a)$. The mixture is $R=(sa,s(1-a),1-s)$. At a corner let
$$
D_0=\tfrac52(H(x)+H(y))+6\sum_d P_d\log R(d)+(1-xy)g
-I_{3/5}(x,y)-I_{3/5}(y,x).
$$
**The change is to subtract $\eta(K(x)+K(y))$ from each corner gap**, because $I_{m_3}(x,y)=I_{3/5}(x,y)+\eta K(y)$. The verifier checks the resulting lower bound is strictly positive at every corner, including those with zero slope. The smallest reported lower bound for $D_0/(K(x)+K(y))$ over positive slopes is $994930761065/10^{18}$. The selected shift is one unit smaller. Separate concavity extends the bound to the rectangle since each entropy coefficient is $5/2-L+M\ge0$. Independence of the original pair yields $\mathbb{E} I_{m_3}(x,y)\ge0$ whenever $m\ge m_3$.

For two records the reference split/split mass is $ss'+uu'$ with the two split proportions multiplied. The supporting-plane test of Lemma 3 is independent of the mean threshold. For completeness its numerical condition is given here. For four positive ratios $r_i$, set $T=1/(\prod_i(1+r_i)-1)$, $\xi_i=Tr_i$, $\xi_5=1-\sum_{i\le4}\xi_i$, $C=(1+T)/\prod_{i\le4}(1-\xi_i)$. Put $d=(g+g')/2+\langle v,v'\rangle$. Verify
$$
C\xi_i^3(1-\xi_i)/(T+\xi_i)\ge e^d \rho_i^3\quad (i\le4),\qquad
C\xi_5^3\ge e^d\rho_5^3 .
$$
These imply $W+3D(q\Vert\rho)\ge d$ for every $t,q$ by [Lemma 3, pp. 5–6](https://hexagonmath.org/pdf/2612.01413v1#page=5). Given the record, the expected inner product is a squared norm and occupation is known. The other term contributes $\mathbb{E}[(1-xy)g]$. Thus the shifted corner inequalities give $\Delta_k>0$. This uses the paper's analytic convexity lemma as a mathematical input.

If all frequencies were at most $c_3$, every $m\ge m_3$ and some $e>0$ when $N>1$. The five-union comparison would then have positive left side, impossible because all five entropies are at most $H(X)$. Hence each family has maximum frequency **strictly greater** than $c_3$.

### Check of the supporting-plane step

Here is an algebraic check of the convexity used from [Yang and Zhang, Lemma 3](https://hexagonmath.org/pdf/2612.01413v1#page=5). Work first with positive $q_i$, taking $q_5=1-\sum_{i\le4}q_i$. Minimize $W(t,q)-3H(q)$ in $t$. Its derivative vanishes when $\prod_{i\le4}(1+q_i/t)=1+1/t$. Multiplying the left side minus 1 by $t$ gives a strictly decreasing function from infinity to $1-q_5$, so there is just one minimum. In particular $\xi$ has minimizer $T$.

At the minimizer write $v_i=1/(t+q_i)$, $p_i=q_iv_i$, $S=\sum_{i\le4}p_i$, $b=(S-1/(1+t))/t>0$. Positivity follows from the strict crossing with nonzero derivative. Let $M=\operatorname{diag}(1/q_i)+\mathbf{1}\mathbf{1}^\top/q_5$ in the first four coordinates. Implicit differentiation gives the Hessian of the minimized function as
$$
3M-\operatorname{diag}(1/(1-q_i))-\operatorname{diag}(v_i)-vv^\top/b .
$$
Each subtracted matrix is bounded by $M$ in quadratic form. This is immediate for $\operatorname{diag}(v_i)$. For the other diagonal, extend the test vector by $z_5=-\sum_{i\le4}z_i$. If every $q_i\le1/2$, compare termwise. If $q_j>1/2$, write $h=(1-q_j)/q_j$. For the other indices $1/(1-q_i)\le h/q_i$, and the excess at $j$ is $(1-h)z_j^2/(1-q_j)\le(1-h)\sum_{i\ne j}z_i^2/q_i$ by Cauchy–Schwarz.

For the rank-one term use $(M^{-1})_{ij}=q_i\mathbf{1}_{i=j}-q_iq_j$. The desired $v^\top M^{-1}v\le b$ reduces to $\sum p_i^2+tS^2\ge1/(1+t)$. To check it, let $N$ count successes in independent trials of probabilities $p_i$. Then $\Pr(N>0)=1/(1+t)$ and the inequality says $\operatorname{Var}(N\mid N>0)\le\mathbb{E}[N-1\mid N>0]$. Conditional probabilities for counts $1,2,3,4$ are proportional to the elementary symmetric functions $e_1,\ldots,e_4$ of $r_i=q_i/t$. After multiplication by $(\sum e_i)^2$, the difference of the right and left sides is
$$
\Big(\sum_{i<j} r_i^2 r_j^2-2e_4\Big)
+2(e_2e_3-3e_1e_4)+2e_3^2+4e_3e_4+3e_4^2 .
$$
Complementary pairs give the first bracket nonnegative by AM–GM. In $e_2e_3$ every monomial of $e_1e_4$ occurs three times, and all other terms are positive. This proves convexity.

Write $C_i$ for the five left sides of the plane tests. Using the minimizing equation, the value at $\xi$ is $\sum_i\xi_i\log C_i$ and the four derivatives are $\log(C_i/C_5)$. Thus $W(t,q)-3H(q)\ge\sum_i q_i\log C_i$. Subtracting $3\sum_i q_i\log\rho_i$ gives the claimed bound, with boundary cases by continuity for each fixed finite $t$.

### What the table verifier checks

[certify_two_step.py](certify_two_step.py) checks the data digest, domains, grids, indices and coverage. The log series here uses 32 odd terms at scale $10^{30}$, with a 33-unit upper allowance by the same argument as §2. Both sides use the same downward entropy approximation, valid because the combined coefficient is nonnegative. Corner tests use integer cross-products. For the planes, floating point only proposes rational trial ratios with denominator $2^{160}$. Acceptance uses exact integers for all five classes. The exponential upper bound starts from $e^d\le(1-d/2^{56})^{-2^{56}}$ with $d<2^{56}$ and rounds up the reciprocal and each of 56 squarings at scale $2^{192}$. No convergence assumption enters a passing check.

[Two-fifths table](two_fifths_tables.json) © Yaoran Yang and Yutong Zhang, *A two-fifths bound for union-closed families*, [Hexagon 2612.01413v1](https://hexagonmath.org/2612.01413v1), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The file is `anc/tables.json` from the [source archive](https://hexagonmath.org/src/2612.01413v1), renamed with contents unchanged. SHA-256 `dc3b8fd5578d5348d27acc2fb1c7de2642c016f8bdfdafd09a1e23f04d3716eb`. The local verifier implements the shifted test and separate trial search. It reads only the data.

## 4. Local verification

Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36` on arm64 macOS. The [audit](audit_v2.py) compiled the three standalone files with `-j2 -DautoImplicit=false -DwarningAsError=true`, queried every theorem including private helpers, and checked the shared $\ell_2$ by combining the two relevant sources in memory.

| File | Theorems | Empty axiom sets | Only the standard three |
|---|---:|---:|---:|
| [UnionClosedCore.lean](UnionClosedCore.lean) | 26 | 26 | 0 |
| [HGRInvariance.lean](HGRInvariance.lean) | 75 | 68 | 7 |
| [EntropyEndpoint.lean](EntropyEndpoint.lean) | 16 | 16 | 0 |
| **Total** | **117** | **110** | **7** |

All 90 original theorems retained empty axiom sets. The seven rational declarations and the separately audited `ratRing` definition use `[propext, Classical.choice, Quot.sound]`. The definition is excluded from the theorem count. There are no imports, proof holes, `native_decide` calls or added axioms. No Mathlib, build cache or object files are required.

Run from the repository root with the installed Lean toolchain and Python 3.9 or newer. No network access is needed for the included checks.

```sh
python3 -B audit_v2.py
python3 -B certify_two_step.py
shasum -a 256 -c SHA256SUMS.txt
git diff --check
```

The audit ended with `PASS   117 theorems, 110 empty, all within std-3. Shared ell verified.` The local shifted verifier exited 0 with the following final line.

```text
PASS 76044 corners and 65387 pairs at c = 400000994930761064/1000000000000000000
```

The per-band results below give the upper entropy endpoint in millionths and the floor of the certified minimum corner gap divided by its positive slope, in units of $10^{-18}$. All zero-slope corners were checked for strict positivity in the same loop.

| Band end | Corners | Planes | Lower bound in shift units |
|---:|---:|---:|---:|
| 800 | 11,704 | 5,050 | 994930761065 |
| 2,700 | 9,940 | 5,356 | 2741422162909 |
| 8,000 | 8,320 | 7,626 | 3772352665907 |
| 20,000 | 7,080 | 8,128 | 16888700291978 |
| 44,000 | 5,940 | 8,646 | 4127840837032 |
| 85,000 | 5,304 | 7,140 | 11488386248175 |
| 155,000 | 4,704 | 5,460 | 34640399205338 |
| 260,000 | 4,140 | 5,995 | 22535142329334 |
| 350,000 | 3,612 | 3,655 | 21862052207236 |
| 440,000 | 5,100 | 3,240 | 1061174373997 |
| 555,000 | 5,100 | 3,321 | 17896595150267 |
| 700,000 | 5,100 | 1,770 | 18749787395624 |

A supplementary run of the authors' unmodified checker passed the first four bands. I stopped that duplicate run while the shifted verifier finished. The results above come from the full run of the included verifier. The original checker uses the unshifted threshold.

The Lean audit used stdin and the Python run used `-B`. The new input table is 211,578 bytes. The temporary source extraction for comparison used about 1.23 MB, within the 50 MB temporary-file limit. The original [numerical certificate](certify_improved_bound.py) and [v1 report](NEXT_STEP_RESULT.md) remain historical records.
