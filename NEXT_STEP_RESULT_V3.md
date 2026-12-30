# V3 · Exact resampling certificates for union-closed families

**$c_{\rm UC}\ge 0.401110805350696172$**. The increase from [V2](NEXT_STEP_RESULT_V2.md) is exactly **0.001109810419935108**. The gain over $2/5$ is now more than 1,116 times the V2 gain.

| Scope | Result |
|---|---|
| Every finite union-closed family containing a nonempty set | Some element occurs in **strictly more than 40.1110805350696172%** of the members |
| Fixed [V3 table](resampling_v3.json) | Largest passing target on the $10^{-18}$ grid. The next unit fails a corner test |
| Five-class comparison used here | Cannot reach $0.401111177317494191$ by any such distribution-free table. Remaining interval **0.000000371966798019** |
| Exact replay | **134,412 corners**, **179,102 supporting planes**, **895,510 class inequalities** |
| Lean 4.37.1 | **157/157** theorems passed. **150** empty axiom sets, including all **56** in [EntropyEndpoint.lean](EntropyEndpoint.lean) |

Here $c_{\rm UC}$ denotes the infimum of the maximum element frequencies over the families in the first row. The computer-assisted proof combines a written entropy argument, integer comparisons in Python and a Lean audit of specific arithmetic and algebra. There is no end-to-end Lean proof of the family bound. The upper obstruction applies only to this certificate method. Dumitru reports a stronger family bound by a different method, discussed below. No priority claim is made.

Local verification on 2026-12-30. The starting tree was the existing V2 working tree at HEAD `c18b36763fc76bf1c4c03aa5a66ee7f5f14aebb9`. No external push.

## What the new table proves

Write $H$ for entropy in nats and $h$ for binary entropy. For a uniform random member $X$ reveal the coordinates in a fixed order. At a given coordinate let $x$ be the probability of absence conditional on its own prefix, $m=\mathbb E x$, $e=\mathbb E h(x)$, and let $y$ be an independent copy of $x$. The $e$ values sum to $H(X)=\log |\mathcal F|$. We use [Yang and Zhang, §§2–5](https://hexagonmath.org/pdf/2612.01413v1) in the form proved in [V2, §3](NEXT_STEP_RESULT_V2.md#3-going-past-the-ceiling-by-resampling-two-pairs), including its check of the supporting-plane lemma. Here is how the tests apply.

Record the union $Z$ of two independent rows and an auxiliary binary label at every occupied site. Resample two pairs $A,B$ independently given that entire record. The entropy reduction gives
$$
\sum_{i,j=1}^2 H(A_i\cup B_j)+3H(Z)-7H(X)
\ge \sum_k \Delta_k .
$$
The left side is nonpositive by union closure. For each ordered prefix pair put
$P=(x(1-y),y(1-x),(1-x)(1-y))$.
A record $(s,a,u,g,v)$ uses label weights $\lambda=(4/5,1/5)$ and reference laws $R_j$ with split masses $s+u/2,s-2u$ respectively, both in proportions $(a,1-a)$. Their mixture is $R=(sa,s(1-a),1-s)$. Given occupied state $d$, draw label $j$ with probability $\lambda_j R_j(d)/R(d)$.

For records from two returns, the reference $\rho$ has split/split mass $ss'+uu'$ in the four product proportions and the rest in class five. Put $G(z)=z\log z$, with $G(0)=0$, and
$$
W(t,q)=G(1+t)+3G(t)-\sum_{i=1}^4[G(t+q_i)+G(1-q_i)] .
$$
Here $t$ is the vacancy odds, $q$ is the conditional class law on occupation, and $D$ denotes relative entropy. The required plane for every pair of records is
$$
 W(t,q)+3D(q\Vert\rho)\ge(g+g')/2+\langle v,v'\rangle
 \qquad(t\ge0,\ q\text{ a five-class law}).
$$
Given the full labelled union, occupation is known and the returns are independent with identical law. Thus the conditional expectation of the inner product is a squared norm. Consequently $\Delta_k$ is at least the independent-pair expectation of
$$
 F(x,y)=\tfrac52(h(x)+h(y))+6\sum_d P_d\log R(d)+(1-xy)g .
$$
Here and below a node belongs to one adjacent interval by a fixed rule. Put the later interval's forecast first, retaining the original order on ties. These permutations preserve the sum of the four cross entropies.

For an entropy band $[l,r]$ interpolate the nonnegative columns $K,L,M$ linearly, with $L\le5/2$. For the target $c$ put $m_0=1-c$ and
$$
 I(x,y)=(x-m_0)K(y)+(h(x)-l)L(y)+(r-h(x))M(y).
$$
Here $m_0=0.598889194649303828$. The four corners of each rectangle satisfy $F(x,y)-I(x,y)-I(y,x)>0$. For fixed $y$ the coefficient of $h(x)$ is $5/2-L(y)+M(y)\ge0$, and everything else is affine in $x$. Applying concavity in each variable proves the strict inequality throughout. The sum $I(x,y)+I(y,x)$ is invariant under the choice of orientation. In the original independent order $\mathbb E I(x,y)=(m-m_0)\mathbb E K(y)+(e-l)\mathbb E L(y)+(r-e)\mathbb E M(y)\ge0$ when $m\ge m_0$ and $e\in[l,r]$. This proves strict positivity in all 19 bands from $1/5000$ through $0.7>\log 2$.

### Below the table

The original small-entropy calculation in V2 was stated for $m\ge0.5999$. We need a wider range. The following change works for **every $m\ge0.598$**. At $e=0$ the contribution is zero using deterministic references. For $0<e\le1/5000$ take the unlabelled reference $P/(1-xy)$ when occupied. For total reference split/split mass $v$, put $z=\sqrt{v(1-v)}\in[0,1/2]$. The binary minimization in V2 gives the bound
$$
 -2\log(v^{3/2}+(1-v)^{3/2})=-\log(1-3z^2+2z^3)\ge \tfrac83 z^2.
$$
Indeed both sides vanish at zero and the derivative on the left is $6z/((1-z)(1+2z))\ge16z/3$, since $(1-z)(1+2z)=9/8-2(z-1/4)^2$. This replaces the coefficient $5/2$ by $8/3$.

For clarity, let $B_0=\mathbb E[x\sqrt{1-x}]$, $S=(x+y-2xy)/(1-xy)$, $V=\mathbb E[(1-xy)S\sqrt{1-S^2}]$, with zero integrand at $xy=1$. The split-mass argument, series bound and elementary square-root bound of V2 now give
$$
 \Delta_k\ge 6\mathbb E h(xy)-7e+\frac{8V^2}{3(1-m^2)},\qquad
 \mathbb E h(xy)\ge 2me-2\log(2) B_0^2,\qquad
 V\ge 2(1-m-e/2)_+(\sqrt2 B_0-e/4)_+ .
$$
These steps impose no lower bound on $m$. To check the only intervening use of the mean, $b=B_0/m$ satisfies $b^2\le e/m\le1/(5000\cdot0.598)<1/50^2$. The tangent to $t^2(1-2\log t)$ at $b$ still lies below the function on $[0,1]$ by the same endpoint test in V2. Hence $e/m\ge b^2(1-2\log b)$, first $b^2\le e/(8m)<1/150^2$, then $B_0^2\le me/11$. The case $b=0$ needs no tangent.

With $a=B_0/\sqrt e$ and $f=(1-m-0.0001)_+^2/(1-m^2)$ this gives
$$
 \Delta_k/e\ge 12m-7-\tfrac{25}3a^2+\tfrac{32}3 f(\sqrt2a-0.004)_+^2.
$$
Here $f\le(1-m)/(1+m)<0.252$. The right side decreases for $a\ge0$ since $64\cdot0.252<25$. At $a=\sqrt{m/11}$ the expression inside the positive part exceeds $0.325$. Using $(z-0.0001)_+^2\ge z(z-0.0002)$ for $z\ge0$ yields
$$
 \Delta_k/e\ge (12-25/33)m-7+\frac{32}{3}(0.325)^2\frac{0.9998-m}{1+m}>0.006.
$$
The last function is increasing and the lower endpoint suffices. Lean checks the constants in `V3.bootstrap` and `V3.small_margin` together with V2's log tests.

Thus if all frequencies were at most $c$, every coordinate would have $m\ge m_0$ and some $e$ would be positive for a family of size greater than one. The entropy comparison would give a contradiction. A singleton containing a nonempty set has maximum frequency one. A finite family on an infinite ground set can first be reduced to one coordinate per nonzero incidence pattern. Taking the infimum gives the weak bound on $c_{\rm UC}$.

## Search and exact acceptance

The search began with the original twelve Yang–Zhang bands. For fixed records and candidate $m_0$, the columns $K,L,M$ enter all corner inequalities linearly. I maximized a common additive slack over the grid, split entropy bands, and refined the grid around active constraints, especially near zero and $0.688$. In the tighter bands I gave selected rectangles separate records and used successive linear programs to vary $s,a,u,g,v$. The plane value for these proposals came from an approximate minimizing law. I reduced the proposed values of $g$ to restore pairwise slack, rounded, and checked the resulting integers. The 19-band table is the reusable certificate. NumPy and a temporary copy of HiGHS 1.16.1 were used to search. Neither is needed to verify it. No optimizer tolerance supplies a proof step.

[certify_resampling_v3.py](certify_resampling_v3.py) pins the full input digest and calls the unmodified [V2 kernel](certify_two_step.py). It checks consecutive coverage, increasing forecast grids from zero to one, integer domains, label probabilities, nonnegative columns, concavity, every record index, all four corners including ties, and all unordered record pairs including equal pairs. The five plane comparisons use the formulas in V2 §3. Trial ratios proposed numerically are rounded to rationals with denominator $2^{160}$. Only integer cross-products decide acceptance. The exponential bound starts with $(1-d/2^{56})^{-2^{56}}\ge\exp(d)$ and rounds up at scale $2^{192}$ through all 56 squarings.

For corners the common data scale is $10^{16}$. Logs use 32 odd terms with a 33-unit allowance at scale $10^{30}$. The lower entropy approximation is shared between the two sides because the combined entropy coefficient is nonnegative. Let $D_0$ denote the corner gap at $c=2/5$ and $S=K(x)+K(y)$. The V2 kernel strictly checks zero slopes and returns the least certified $D_0/S$ over positive slopes, capped at 1. For $\eta=1110805350696172/10^{18}$, the new test is **strictly** $D_0>\eta S$, by integer cross-multiplication before division. The table below gives floors in units of $10^{-18}$.

For each pair, let the four positive rational proposals be $r_i$, $T=1/(\prod_i(1+r_i)-1)$, $q_i=Tr_i$ for $i\le4$ and $q_5=1-\sum_{i=1}^4 q_i$. With $C=(1+T)/\prod_{i=1}^4(1-q_i)$ and $d=(g+g')/2+\langle v,v'\rangle$, the five tests are
$$
 C q_i^3(1-q_i)/(T+q_i)\ge \exp(d)\rho_i^3 \quad(i\le4),\qquad
 C q_5^3\ge \exp(d)\rho_5^3 .
$$
They imply the plane inequality by [the supporting-plane argument in V2](NEXT_STEP_RESULT_V2.md#check-of-the-supporting-plane-step).

### The last passing unit

In the entropy band $[0.535,0.56]$, take rectangle $(23,24)$ and nodes $(23,24)$, using zero-based indices and record 63. In oriented order $x=0.48987061388$ and $y=0.46213328714$. The checker recomputes an **upper** bound for this gap, reversing the rounding of all the logs. At the kernel's common scale the two gap numerators and the slope are

| Quantity | Integer |
|---|---:|
| Lower gap | `712289356861079986173257685391895967682216729732946653200000` |
| Upper gap | `712289356861079986173257772749062183442082532337140860000000` |
| Slope | `641236879543899040000000000000000000000000000000000000000000000` |

Thus $1110805350696172 < 10^{18} D_0/S <1110805350696173$. The next target fails even with outward rounding in its favor. The negative gap persists just inside the cell by continuity. The conclusion concerns this fixed table, since a new record or different columns change the ratio. Lean repeats both sign checks independently with 64 terms at scale $10^{60}$ in `V3.Corner.tight`.

As a second check, I recomputed every corner with a separate integer calculation at scale $10^{60}$ using 64 log terms and the combined entropy coefficients. All 134,412 passed. This calculation also matched the hard-coded Lean witness to the JSON nodes, record and columns.

### Replay by entropy band

| End in millionths | Corners | Planes | Floor of certified minimum ratio in shift units |
|---:|---:|---:|---:|
| 500 | 11704 | 5050 | 1115401985128470 |
| 800 | 11704 | 5050 | 1115302620322456 |
| 1750 | 9940 | 5356 | 1115305781343317 |
| 2700 | 9940 | 5356 | 1115883912128784 |
| 8000 | 8320 | 7626 | 1115400920016474 |
| 20000 | 7080 | 8128 | 1116466529065951 |
| 44000 | 5940 | 8646 | 1134105110439885 |
| 85000 | 5304 | 7140 | 1169502761174805 |
| 120000 | 4704 | 5460 | 1125399859462604 |
| 155000 | 4704 | 5460 | 1208443361417679 |
| 207500 | 4140 | 5995 | 1547447013344316 |
| 260000 | 4140 | 5995 | 1219268019876631 |
| 350000 | 3612 | 3655 | 1214686749552306 |
| 440000 | 5100 | 3240 | 1180267854507228 |
| 500000 | 5940 | 5995 | 1148404343415952 |
| 535000 | 8320 | 21736 | 1111014979439156 |
| 560000 | 11400 | 57291 | 1110805350696172 |
| 620000 | 7320 | 10153 | 1113519881112265 |
| 700000 | 5100 | 1770 | 1150813943519599 |

## Why this comparison stops just above the certificate

Consider **any** table of the above form, allowing arbitrary grids, entropy bands, record counts and vector dimensions. Require each pair of its records to satisfy the displayed plane inequality for all $t,q$, with the same binary references and the same independent-pair score. The following obstruction concerns this sufficient condition. It puts no upper bound on $c_{\rm UC}$, and does not apply to Dumitru's extra shifting information.

Set
$$
 c_{\rm stop}=0.401111177317494191,\quad x=0.687917,\quad
 p=\frac{1-c_{\rm stop}}x,\quad t_0=0.657963 .
$$
Take two independent forecasts, each $x$ with probability $p$ and zero otherwise. Their mean is $1-c_{\rm stop}$ and their individual expected entropy $p h(x)$ is in the table range (indeed $p>1/2$ and $h(x)\ge2x(1-x)$). Denote the three rectangle types $(x,x),(x,0),(0,0)$ by $S,B,T$ respectively, oriented as above. If both forecast values are assigned to one grid interval, use the mixed self-test separately for each orientation and average the two bounds. The three occupied weights are
$$
 A=p^2(1-x^2),\qquad B_0=2p(1-p),\qquad C=(1-p)^2.
$$
For a type $i$ define its net contribution $G_i=g_i-6D(P_i/(1-xy)\Vert R_i)$, using the product of its two forecasts for $xy$. Splitting the entropy of the independent pair by occupation gives exactly
$$
 \mathbb E F=6p^2h(x^2)-7p h(x)+A G_S+B_0 G_B+C G_T.
$$

* On $S,S$ use $q=\rho$ and $t=t_0$. Convexity of $z\log z$ at the midpoint of $t+q_i$ and $1-q_i$ gives
  $G_S+\|v_S\|^2\le U=3t\log t-3(1+t)\log(1+t)+4(1+t)\log2$.
* On $S,T$ and $T,T$ take $q_5=1$. Then $W=0$ and $\rho_5\ge1-s_T$ because simultaneous splitting has probability at most the split marginal of $T$. The penalty $3D(P_T\Vert R_T)=-3\log(1-s_T)$ from just one occurrence of $T$ covers $3D(q\Vert\rho)$. Thus $(G_S+G_T)/2+\langle v_S,v_T\rangle\le0$ and $G_T+\|v_T\|^2\le0$.
* Weight these three inequalities by $A^2,2AC,C^2$ in order. The vector terms give $\|A v_S+C v_T\|^2\ge0$, so $A G_S+C G_T\le A^2 U/(A+C)$.
* On $B,B$, write $z=s_B^2+u_B^2\le s_B$, and let $a$ be the proportion of the correct split direction. The occupied law of $B$ has masses $x,0,1-x$ up to permutation. Take $t=0$, $w=\min(x,z)$, and put $q$ on the correct split/split class and class five with masses $w,1-w$. Then $W=h(w)\le\log2$. Also
  $$
  3D(q\Vert\rho)=3D_{\rm bin}(w\Vert z)-6w\log a
  \le6D_{\rm bin}(x\Vert s_B)-6x\log a=6D(P_B\Vert R_B).
  $$
  The first divergence vanishes if $z\le x$. Otherwise $x<z\le s_B$ and the binary divergence with first argument $x$ increases in its second argument above $x$. Thus $G_B\le\log2$.

It follows that
$$
 \mathbb E F\le 6p^2h(x^2)-7p h(x)
 +\frac{A^2}{A+C}U+2p(1-p)\log2<0 .
$$
The final upper expression is about $-4.20\times10^{-18}$. [Lean](EntropyEndpoint.lean) checks it in `V3.Obstruction.negative_score` with 64-term outward log bounds. In the code $D=10^6$, $x=X/D$, $t_0=T/D$, $p=P/Q$. The integer weights called `A` and `C` are scaled by $Q^2D^2$. The entropy bounds are scaled by $10^{60}D$ and $10^{60}D^2$ respectively, and the upper bound on $U$ by $10^{60}D$. The range checks cover every reduction and subtraction. The proof uses the series identity and limit as in V2.

Any proposed target at least $c_{\rm stop}$ must cover this law since the mean meets its threshold. The corner test would imply $\mathbb E F>0$, a contradiction. The argument needs no assumption that this abstract law is realized by a union-closed family. It rules out a distribution-free test required to handle every such law.

## What was checked from Hexagon 2612.04815v1

[Bogdan Dumitru, *An improved frequency bound for union-closed families*, v1](https://hexagonmath.org/2612.04815v1) was accessible. I inspected the [PDF](https://hexagonmath.org/pdf/2612.04815v1) and [source](https://hexagonmath.org/src/2612.04815v1) for that version, which Hexagon marks as superseded. The SHA-256 of the extracted `frequency_344.tex` was `85873dc575d12152845765ecbceb3b1c74f2217ab32ecc0b70f2399643930ac1`.

Theorem A reports $701604297/1735355000$ (about $0.404300155876$). The paper keeps track of the error after an extra prediction label from shifting, tunes the comparison on error bands, and balances entropy estimates across coordinates. In particular its §8 separates the ten-atom comparison from the price and corner tests. The V3 search also separates the checks that can be reused from the ones affected by changing the entropy band. It stays within the five-class comparison of V2.

I formalized the final implication on [p. 5](https://hexagonmath.org/pdf/2612.04815v1#page=5). If $p_*=a/b$ and the paper's thinning estimate holds, every rational $t=n/d\in(0,1]$ with $tp_*\le0.4042$ satisfies $344d\le1388628(d-n)$. First $t=1$ excludes $p_*\le0.4042$. Then $n=4042b$ and $d=10000a$ give the stated rational bound. `DumitruV1.conditional_bound` proves this for arbitrary natural $a,b$ with $b>0$ under the explicit hypothesis `thinning a b`.

The source archive contains TeX and bibliography files. The separate [Dumitru repository](https://github.com/bogdan27182/ucs-1) and its [Shao–Zhou inputs](https://github.com/Puniru01/frankl-4042/tree/89ce975f63f5c2d6680535bca9ca1281b4c7088a) were not replayed. The reported 143,163,573 inherited pair checks, additional templates, core and tail estimates are outside this verification. The larger number is therefore a literature comparison only.

## Lean and reproduction

The existing [audit](audit_v2.py) discovers theorem names from source, including private helpers, and compiles each standalone file. It rechecks the common rational coupling parameter in memory. I ran it with Lean 4.37.1, commit `6be762c4573d467cf3159beda61a8e74cc269a36`, on arm64 macOS, with `-j2 -DautoImplicit=false -DwarningAsError=true`.

| File | Theorems | Empty axiom sets | Nonempty, standard three only |
|---|---:|---:|---:|
| [UnionClosedCore.lean](UnionClosedCore.lean) | 26 | 26 | 0 |
| [HGRInvariance.lean](HGRInvariance.lean) | 75 | 68 | 7 |
| [EntropyEndpoint.lean](EntropyEndpoint.lean) | 56 | 56 | 0 |
| **Total** | **157** | **150** | **7** |

All **40 new theorems** have empty axiom sets. The seven rational HGR declarations and the separately checked definition `ratRing` use only `propext`, `Classical.choice` and `Quot.sound`. No explicit imports, custom axioms, `sorry`, `admit` or `native_decide` occur in the proofs.

* `floor_bounds` proves the two division bounds from the recursion of natural division. `exactTerms_exist`, `prefix_rounding` and `geometric_tail` supply the denominator, accumulated floor error and tail estimate. `finite_enclosure` treats arbitrary longer finite sums. Its specializations `endpoint_log_series` and `corner_log_series` prove the enclosures for every reduced argument at both scales. The real logarithm identity and limit remain analytic steps.
* `PlaneCertificate.trial_simplex` proves positivity of the fifth weight for every positive rational trial with common denominator. `rounded_upper` proves upward rounding is sound for any number of squarings. `plane_transfer` takes the integer cross-product test to the rational power inequality. The real exponential comparison and the supporting-plane proof remain written arguments.
* `V3` handles the improved constants, the actual limiting corner and the numerical obstruction. `DumitruV1` checks the conditional last step of the other proof. The complete table runs outside Lean.

Run from the repository root with the installed Lean toolchain and Python 3.9 or later. Verification needs only Python's standard library and no network.

```sh
python3 -B audit_v2.py
python3 -B certify_resampling_v3.py
shasum -a 256 -c SHA256SUMS.txt
git diff --check
```

Both proof commands exited 0. Their final lines were

```text
PASS   157 theorems, 150 empty, all within std-3. Shared ell verified.
PASS 134412 corners and 179102 planes at c = 401110805350696172/1000000000000000000
```

The temporary working directory, including the search solver, sources, trial tables and logs, stayed below 8 MiB. The final JSON is 348,054 bytes. Lean used source files and stdin without object files. The temporary search files were removed after verification.

### Data credit and SHA-256

[resampling_v3.json](resampling_v3.json) adapts [two_fifths_tables.json](two_fifths_tables.json) by Yaoran Yang and Yutong Zhang, *A two-fifths bound for union-closed families*, [Hexagon 2612.01413v1](https://hexagonmath.org/2612.01413v1), [source archive](https://hexagonmath.org/src/2612.01413v1), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The adaptation changes bands, nodes, columns, indexing and reference records and is supplied under the same license. The original data and V2 kernel are unchanged.

The SHA-256 digests below identify the numerical and formal inputs. [SHA256SUMS.txt](SHA256SUMS.txt) also contains the digest of this report, kept outside its own byte stream.

```text
bec9404698f36d3be274856216557b75c151c82299a0270214168a5b04e0d044  resampling_v3.json
b8e17878949db784e99006b0a6ed096385668404eaa598963faf8ae44d92b481  certify_resampling_v3.py
8560a6b6d006b4799be215b4d913b053cde6061ba87447d530f2424e23b07ab5  certify_two_step.py
6b86fb4c5db5caddcb537dd1591f801856c92226e50006eacee0d79055655625  EntropyEndpoint.lean
9ec0e2e4c5d64c179cb1872143184d72c27c7659e3dcf9419dc02acccef39396  audit_v2.py
21ce1f49484c666cfae03334402fd5c23b97f7a37155cf3d566bb4fce0117146  UnionClosedCore.lean
4d4748c17d0b1dbdafb2b69459a4692f6374c535c7dca330d6b94e796f23b642  HGRInvariance.lean
dc3b8fd5578d5348d27acc2fb1c7de2642c016f8bdfdafd09a1e23f04d3716eb  two_fifths_tables.json
ae4e651ac6128862149735e6bf924bb2dbe20bf748bd98333434c38d56f153d5  NEXT_STEP_RESULT_V2.md
```
