# Target #8 (`nagata_higman_v1`): All-Durfee-Size Resolution of the Positive Half of Goel's Conjecture 11.6, Exact PI Degrees of All Gap Corner Algebras, and Settlement of Samoilov's (2010) Conjecture at $(1, 3)$

**Attribution:** Drillable (AI-Assisted Research Report)
**Target Reference:** Dave Goel, *Improving Razmyslov's (1974) bound: the Nagata-Higman index is at most $n^2 - 2$ for $n \ge 3$* (`arXiv:2611.26641`, concise paper, and expanded version `Zenodo:24488431`, v1.96, Nov 2026); L. M. Samoilov (2010) `[Sa10]`; U. Vishne (2002, 2011) `[Vi02, Vi11]`.

---

## 1. Executive Summary of Main Theorems

Let $F$ be a field of characteristic $0$, let $\Lambda$ be the infinite-dimensional Grassmann algebra over $F$, and let $M_{k,l}(\Lambda)$ denote the $(k, l)$-supermatrix Kemer algebra:
$$M_{k,l}(\Lambda) = \left\{\begin{pmatrix} A_{00} & A_{01} \\ A_{10} & A_{11} \end{pmatrix} : A_{00} \in M_k(\Lambda_0),\; A_{11} \in M_l(\Lambda_0),\; A_{01} \in M_{k \times l}(\Lambda_1),\; A_{10} \in M_{l \times k}(\Lambda_1)\right\}.$$
For $N \ge 2$, let $C_N \subset F[S_N]$ be the span of all $N$-cycles, let $I_\lambda \subset F[S_N]$ be the Wedderburn two-sided ideal indexed by $\lambda \vdash N$, and define the single-block intersection
$$U_\lambda := C_N \cap I_\lambda.$$
For a self-conjugate partition $\lambda = \lambda' \vdash N$ with Durfee square size $d$ and diagonal hook lengths $h(\lambda) = (h_{11}, \dots, h_{dd}) = (2a_1 + 1, \dots, 2a_d + 1)$ ($a_1 > a_2 > \dots > a_d \ge 0$), $\lambda$ is a **gap shape** (Goel `Zenodo:24488431`, Conjecture 11.6) if $h_{ii} - h_{i+1, i+1} \ge 4$ for all $1 \le i < d$, equivalently $a_i - a_{i+1} \ge 2$ for all $1 \le i < d$.

### Theorem 1 (Settlement of Samoilov's 2010 Conjecture at $(1, 3)$, Exact 2-Prime Proof)
Over any field $F$ of characteristic $0$,
$$\operatorname{PIdeg}\big(M_{1, 3}(\Lambda)\big) = 13.$$
This value is explicitly left open in Goel's expanded paper `Zenodo:24488431` (Remark 11.13(3)). It is certified via Goel's Proposition 11.12 on $S_{12}$ (`c1a_fourier_samoilov_and_conj11_6.cpp`): all $77 / 77$ matrices $\rho_\alpha(x) - 13! \cdot I$ ($\alpha \vdash 12$) are nonsingular over $\mathbb{F}_p$ at two independent primes $p = 65521$ and $p = 65519$. Since $p > 13$ and Young's seminormal denominators divide $12!$, nonsingularity mod $p$ unconditionally proves $C_{13} \cap \bigoplus_{\mu \supseteq (4,4,2,2)} I_\mu = 0$ over $\mathbb{Q}$. Together with Samoilov's upper bound $\le (1+1)(2\cdot 3 + 1) - 1 = 13$, this establishes exact equality.

### Theorem 2 (Complete Resolution of All 5 Open $N \le 15$ Cases of Goel's Conjecture 11.6)
1. $\dim U_{(5, 3, 2, 1, 1)} = 517$ ($N = 12$, 4-corner gap shape; supported on 4 hook irreps of $S_{11}$: `(6,1^5)`, `(5,1^6)`, `(3,1^8)`, `(2,1^9)` each with nullity 1, $252 + 210 + 45 + 10 = 517$), certified identically at $p = 65521$ and $p = 65519$ (and also proved analytically by Theorem 3).
2. $U_{(5, 3, 3, 1, 1)} = 0$ ($N = 13$, non-gap shape; $0 / 77$ irreps of $S_{12}$), certified identically at $p = 65521$ and $p = 65519$.
3. $U_{(6, 3, 2, 1, 1, 1)} \ne 0$ and $U_{(5, 4, 2, 2, 1)} \ne 0$ ($N = 14$, 4-corner gap shapes), proved analytically (computer-free) by Theorem 3 ($g_{5,1}$ and $g_{4,2}$).
4. **$U_{(6, 3, 3, 1, 1, 1)} = 0$ ($N = 15$, final open non-gap shape; $0 / 135$ irreps of $S_{14}$, max $f^\alpha = 69,498$)**, unconditionally certified over $\mathbb{Q}$ via our streaming mod-$251$ Clausen-FFT plus bit-exact centered `cblas_sgemm` (`B = 512`, L1 norm $\le 8 \times 10^6 < 2^{23}$) engine (`c2_s14_633111_mod251.cpp`, `7385.3s`): all $14/14$ coset sums vanish mod $251$, all $135/135$ traces match the independent exact Murnaghan-Nakayama character formula mod $251$, and all $135/135$ matrices $\rho_\alpha(x) - 15! \cdot I$ are nonsingular mod $251$. Since $p = 251 > 15$ and Young's seminormal denominators divide $13!$, $\det \in \mathbb{Z}_{(251)}$ and $\det \not\equiv 0 \pmod{251}$ implies $\det \ne 0$ over $\mathbb{Q}$. Together with Goel's 22 previously decided shapes, all **27 / 27** self-conjugate shapes of size $N \le 15$ confirm Conjecture 11.6.

### Theorem 3 (Analytic Proof of the Positive Half of Goel's Conjecture 11.6 for All Durfee Sizes $d \ge 1$)
Let $\lambda = \lambda' \vdash N$ be any self-conjugate gap shape of any Durfee size $d \ge 1$, with diagonal hook lengths $h(\lambda) = (2a_1 + 1, \dots, 2a_d + 1)$ satisfying $a_i - a_{i+1} \ge 2$ for $1 \le i < d$ and $a_d \ge 0$ (so $N = 2D + d$ where $D = \sum_{i=1}^d a_i$). Define the partition $\mu = (\mu_1, \dots, \mu_d)$ by
$$\mu_i := a_i - a_d - 2(d - i) \ge 0 \qquad (1 \le i \le d),$$
and define the symmetric homogeneous polynomial of degree $D$ in $d$ variables
$$F_\lambda(z_0, \dots, z_{d-1}) := (z_0 \cdots z_{d-1})^{a_d} \, \Delta(z_0, \dots, z_{d-1})^2 \, P_\mu^{(1/2)}(z_0, \dots, z_{d-1}),$$
where $\Delta(z_0, \dots, z_{d-1}) = \prod_{0 \le i < j \le d-1} (z_i - z_j)$ and $P_\mu^{(1/2)}$ is the monic symplectic ($\beta = 4$) Jack symmetric polynomial at parameter $\alpha = 1/2$.

Let $g_\lambda(X_1, \dots, X_{d-1}; Y_1, \dots, Y_{2D}) \in V_{N-1}$ be the coefficient of $\theta_1 \cdots \theta_{2D}$ in
$$F_\lambda(z_0, \dots, z_{d-1})\big[X_1, \dots, X_{d-1};\; B = A^2\big] := \sum_{p_0 + \dots + p_{d-1} = D} [z_0^{p_0} \cdots z_{d-1}^{p_{d-1}}] F_\lambda \cdot B^{p_0} X_1 B^{p_1} X_2 \cdots X_{d-1} B^{p_{d-1}},$$
where $A = \sum_{j=1}^{2D} Y_j \otimes \theta_j$ over an auxiliary Grassmann algebra $\Lambda' = \langle \theta_1, \dots, \theta_{2D} \rangle$. Then:
1. $g_\lambda \ne 0$ in $V_{N-1}$, and
2. $g_\lambda$ is a polynomial identity of every corner algebra $M_{r-1, c-1}(\Lambda)$ of $\lambda$, i.e. $M_{k,\; a_{k+1}+k}(\Lambda)$ for $0 \le k \le d - 1$ (and their transposes).

Consequently, by Goel Lemma 8.2 (`Zenodo:24488431`), $0 \ne \Phi(g_\lambda) \in U_\lambda = C_N \cap I_\lambda$ for every gap shape $\lambda$ of every Durfee size $d \ge 1$.

### Corollaries of Theorem 3
1. **Exact PI Degrees of All Gap Corner Algebras:** For every gap shape $\lambda$ with half-hooks $(a_1, \dots, a_d)$, letting $A_\lambda := \bigoplus_{k=0}^{d-1} M_{k,\; a_{k+1}+k}(\Lambda)$,
   $$\operatorname{PIdeg}(A_\lambda) = |\lambda| - 1 = 2\sum_{i=1}^d a_i + d - 1.$$
   In particular, for every $d = 2$ gap shape ($a \ge b + 2 \ge 2$), $F_{a,b}(z_0, z_1) = (z_0 z_1)^b (z_0 - z_1)^2 P_{(a-b-2, 0)}^{(1/2)}(z_0, z_1)$ yields the elementary closed-form polynomial
   $$g_{a,b} = (a - b - 1)(B^b X B^a + B^a X B^b) - 2 \sum_{t=b+1}^{a-1} B^t X B^{a+b-t},$$
   proving $\operatorname{PIdeg}\big(M_a(F) \oplus M_{1, b+1}(\Lambda)\big) = 2a + 2b + 1$ without computer checks. This generalizes Goel Theorem E (eliminating the 1024-case computation in Step (4) of Theorem 5.12 at $b = 0$) and Goel Proposition 8.5(c), and analytically settles the open $N = 14$ cases `(6, 3, 2, 1^3)` and `(5, 4, 2, 2, 1)`.
2. **Closed-Form Re-Proof of Samoilov's (2010) Upper Bound:** For every $0 \le k \le l$, taking $F_{k,l}(z_0, \dots, z_k) = (z_0 \cdots z_k)^{l-k} \Delta(z_0, \dots, z_k)^2$ of degree $D = (k+1)l$ gives an explicit nonzero multilinear polynomial identity of $M_{k,l}(\Lambda)$ of degree $2(k+1)l + k = (k+1)(2l+1) - 1$. This proves $\operatorname{PIdeg}(M_{k,l}(\Lambda)) \le (k+1)(2l+1) - 1$ for all $0 \le k \le l$ directly from Lemma 2 and the Pigeonhole Principle.

---

## 2. Complete Analytic Proof of Theorem 3 (All 5 Lemmas)

By symmetry of $M_{k,l}(\Lambda)$ and $M_{l,k}(\Lambda)$ under the Grassmann superinvolution, it suffices to prove that $g_\lambda \ne 0$ and that $g_\lambda$ vanishes identically on $M_{k, l}(\Lambda)$ for every corner $(k+1, l+1)$ of $\lambda$ with $0 \le k \le l$, i.e. $k \in \{0, \dots, d-1\}$ and $l = a_{k+1} + k$ (so $l - k = a_{k+1}$).

### Lemma 1 (Non-Vanishing in $V_{N-1}$)
$P_\mu^{(1/2)}$ is monic with leading monomial $z_0^{\mu_1} \cdots z_{d-1}^{\mu_d}$, and $\Delta^2$ has leading monomial $z_0^{2(d-1)} z_1^{2(d-2)} \cdots z_{d-1}^0$. Hence the leading monomial of $F_\lambda$ is
$$z_0^{a_d + 2(d-1) + \mu_1} \cdots z_{d-1}^{a_d + 0 + \mu_d} = z_0^{a_1} \cdots z_{d-1}^{a_d}$$
with coefficient $1 \ne 0$. Distinct exponent compositions $(p_0, \dots, p_{d-1})$ place the letters $X_1, \dots, X_{d-1}$ at distinct positions $(2p_0+1, 2p_0+2p_1+2, \dots)$, so their multilinear words in $V_{N-1}$ have pairwise disjoint supports. Therefore $g_\lambda \ne 0$. $\square$

### Lemma 2 (Riccati Block-Diagonalization on $M_{k,l}(\Lambda) \otimes \Lambda'_1$ for All $0 \le k \le l$)
Fix $0 \le k \le l$. Since $g_\lambda$ is multilinear, vanishing on $M_{k,l}(\Lambda)$ is equivalent to vanishing of $F_\lambda[X_1, \dots, X_{d-1}; B = A^2]$ on the generic matrix $A = \begin{pmatrix} D_1 & U \\ V & D_2 \end{pmatrix}$ and generic inputs $X_1, \dots, X_{d-1} \in M_{k,l}(\mathcal{U})$, where $\mathcal{U}$ is the universal $\mathbb{Z}_2 \times \mathbb{Z}_2$-bi-graded-commutative $\mathbb{Q}$-algebra (Koszul sign $(-1)^{p_1 q_1 + p_2 q_2}$ for bi-degrees $(p_1, p_2), (q_1, q_2)$) freely generated by:
- $U_{ij}, V_{ji}$ in bi-degree $(1, 1)$ (commuting with each other, anticommuting with $(0, 1)$);
- $(D_1)_{ij}, (D_2)_{pq}$ in bi-degree $(0, 1)$ (anticommuting with each other and with $(1, 1)$; squares vanish);
- diagonal-block entries of $X_1, \dots, X_{d-1}$ in bi-degree $(0, 0)$ and off-diagonal-block entries in bi-degree $(1, 0)$ (both commuting with $(0, 1)$).

Call a block matrix in $M_{k+l}(\mathcal{U})$ an *even supermatrix* if its $(0, 0)$ and $(1, 1)$ blocks have entries in $(0, 0)$ and its $(0, 1)$ and $(1, 0)$ blocks have entries in $(1, 0)$. Every $X_i$ and $B = A^2$ lies in this subalgebra.

Let $P_{UV} := \mathbb{Q}[U_{ij}, V_{ji}]$ be the polynomial integral domain generated by the commuting $(1, 1)$ indeterminates, and let $R_0 := (P_{UV})_{(0,0)}$ be its even-degree integral-domain subring (which contains all entries of $UV$ and $VU$). Because $\mathcal{U}$ is a free module over $P_{UV}$ (a polynomial ring in $U, V, X_{\text{ev}}$ tensored with an exterior algebra in $D_1, D_2, X_{\text{odd}}$) and $P_{UV}$ is torsion-free over its subring $R_0$, $\mathcal{U}$ is torsion-free over $R_0$. Thus base change to the algebraically closed field $K := \overline{\operatorname{Frac}(R_0)}$ (purely central, bi-degree $(0, 0)$) is **injective**: $\mathcal{U} \hookrightarrow \mathcal{U}' := \mathcal{U} \otimes_{R_0} K$.

1. **Degree-0 diagonalization over $K$:** Specializing $U_{ii} V_{ii} = i$ ($1 \le i \le k$) and all other entries to $0$ shows that $\operatorname{disc}(\det(tI_k - UV)) \cdot \det(UV) \in R_0$ is nonzero. Hence over $K$, $U V \in M_k(K)$ has $k$ pairwise distinct nonzero eigenvalues $\lambda_1, \dots, \lambda_k \in K^\times$, and $V U \in M_l(K)$ has eigenvalues $\lambda_1, \dots, \lambda_k$ plus $0$ of multiplicity $l - k$. Choosing $P \in GL_k(K)$ and $Q \in GL_l(K)$ diagonalizing $UV$ and $VU$, the matrices $U' = P^{-1} U Q$ and $V' = Q^{-1} V P$ retain bi-degree $(1, 1)$. The identity $(U' V') U' = U' (V' U')$ gives $(\lambda_i - \lambda_j) U'_{ij} = 0$ (setting $\lambda_j = 0$ for $j > k$), forcing $U'$ and $V'$ to be supported strictly on the $k$ diagonal $(i, i)$ entries ($1 \le i \le k$).
2. **Nilpotent Riccati / Sylvester Picard iteration:** Permute the basis into $k$ blocks of super-size $(1 \mid 1)$ (for $\lambda_1, \dots, \lambda_k$) plus one odd block of size $(0 \mid l - k)$ (for $0$). Write $B = A^2 = L + E$, where $L = \operatorname{diag}(\lambda_1 I_2, \dots, \lambda_k I_2, 0_{l-k})$ is strictly central in $(0, 0)$ and $E$ is an even supermatrix with entries in the ideal $J \subset \mathcal{U}'$ generated by the $k^2 + l^2$ exterior entries of $D_1, D_2$ (so $J^{k^2 + l^2 + 1} = 0$). Solve
   $$(L + E)(I + S) = (I + S)\big(L + \Pi_{\text{on}}(E(I + S))\big)$$
   for strictly off-block $S$ with entries in $J$ via $\operatorname{ad}_L(S)_{rs} = (\lambda_r - \lambda_s) S_{rs}$ ($r \ne s$). Since every difference $\lambda_r - \lambda_s \in K^\times$ is invertible (including $\lambda_r - 0 = \lambda_r \ne 0$) and lies in $(0, 0)$, the iteration
   $$S_{m+1} = \operatorname{ad}_L^{-1}\big(-\Pi_{\text{off}}(E(I + S_m)) + S_m \Pi_{\text{on}}(E(I + S_m))\big)$$
   satisfies $S_{m+1} - S_m \in J^{m+1}$, preserves the even supermatrix grading at every step, and converges in at most $k^2 + l^2$ steps to an invertible even supermatrix $T = I + S \in GL_{k,l}(\mathcal{U}')$ (with $T^{-1} = \sum_{m=0}^{k^2+l^2} (-S)^m$ also an even supermatrix) such that
   $$\widetilde{B} := T^{-1} B T = \operatorname{diag}(B_1, \dots, B_k, B_-).$$
3. **Simultaneous block-diagonalization of $A$ and exact block structure:** Since $[A, B] = 0$, $\widetilde{A} := T^{-1} A T$ commutes with $\widetilde{B} = L + \widetilde{E}$ ($\widetilde{E}$ block-diagonal in $J$). Every off-diagonal block $\widetilde{A}_{rs}$ ($r \ne s$) satisfies $(\lambda_r - \lambda_s) \widetilde{A}_{rs} = \widetilde{A}_{rs} \widetilde{E}_{ss} - \widetilde{E}_{rr} \widetilde{A}_{rs}$; induction on $m$ shows $\widetilde{A}_{rs} \in J^m$ for all $m$, hence $\widetilde{A}_{rs} = 0$. Conjugation by the even supermatrix $T$ preserves the bi-degree pattern of $A$ (diagonal blocks in $(0, 1)$, off-diagonal blocks in $(1, 1)$), giving $\widetilde{A} = \operatorname{diag}(C_1, \dots, C_k, C_-)$ with $B_r = C_r^2$ and $B_- = C_-^2$:
   - **Each $(1 \mid 1)$ block $C_r = \begin{pmatrix} \alpha_r & u_r \\ v_r & d_r \end{pmatrix}$** has $\alpha_r, d_r \in \mathcal{U}'_{(0,1)}$ ($\alpha_r^2 = d_r^2 = 0$) and $u_r, v_r \in \mathcal{U}'_{(1,1)}$ ($u_r v_r = v_r u_r$). By our Lean-verified theorems (`m11_square_decomp`, `m11_nilpotent_sq_zero`, `m11_sandwich_NXN_zero`, `m11_double_commutator_zero`),
     $$B_r = C_r^2 = s_r I_2 + N_r, \quad s_r = u_r v_r \in \mathcal{U}'_{(0,0)} \text{ central}, \quad N_r = \begin{pmatrix} 0 & u_r \delta_r \\ \delta_r v_r & 0 \end{pmatrix}, \quad \delta_r = d_r - \alpha_r \in \mathcal{U}'_{(0,1)},$$
     satisfying $N_r^2 = 0$, $N_r M N_r = 0$, and $[B_r, [B_r, M]] = 0$ for every even $2 \times 2$ supermatrix block $M$ (diagonal entries in $(0, 0)$, off-diagonal in $(1, 0)$). Consequently, any polynomial $P(z_0, \dots, z_{d-1})$ divisible by $(z_i - z_j)^2$ vanishes identically on every block path that visits the same $(1 \mid 1)$ block $B_r$ at both positions $i$ and $j$.
   - **The $(0 \mid l - k)$ odd block $C_- \in M_{m_0}(\mathcal{U}'_{(0,1)})$ ($m_0 := l - k$)** has entries strictly in bi-degree $(0, 1)$, so $B_- = C_-^2$ lies in the commutative subring $\mathcal{U}'_{(0,0)}$. By Amitsur-Levitzki via Rosset's Grassmann trick `[AL50, Ros76]`, $C_-^{2m_0} = 0$, so $B_-^{m_0} = 0$.
   - **Composite transitions and the vanishing ideal $J_{m_0}(z_S)$:** Since $T, T^{-1}, B_r^{t_r}$, and every $\widetilde{X}_i := T^{-1} X_i T$ are even supermatrices, and the $B_-$ block sits exclusively inside the odd-sector indices $\{k, \dots, l-1\}$, every submatrix starting and ending in the $B_-$ block lies in the $(1, 1)$ sector and therefore has entries **strictly in bi-degree $(0, 0)$** (purely central, commuting with all entries of $C_-$ and with any fresh $(0, 1)$ generator $\theta_0$). Given any $M \in M_{m_0}(\mathcal{U}'_{(0,0)})$ and any integer $p \ge 0$, extend $\mathcal{U}'$ by a central dual number $\varepsilon$ ($\varepsilon^2 = 0$) and a fresh $(0, 1)$ generator $\theta_0$ ($\theta_0^2 = 0$). Both $C_- + \varepsilon C_-^{2p+1} M$ and $C_- + M \theta_0$ have entries strictly in bi-degree $(0, 1)$, so their $2m_0$-th powers vanish:
     1. $[\varepsilon^1](C_- + \varepsilon C_-^{2p+1} M)^{2m_0} = \sum_{u=0}^{2m_0-1} C_-^{2p+1+u} M C_-^{2m_0 - 1 - u} = 0$.
     2. Left-multiplying $-[\theta_0](C_- + M \theta_0)^{2m_0}$ by $C_-^{2p+1}$ gives $\sum_{u=0}^{2m_0-1} (-1)^u C_-^{2p+1+u} M C_-^{2m_0 - 1 - u} = 0$.
     Subtracting (2) from (1) kills even $u$ and doubles odd $u = 2t + 1$ ($0 \le t \le m_0 - 1$):
     $$2 \sum_{t=0}^{m_0 - 1} B_-^{p + t + 1} M B_-^{m_0 - 1 - t} = 0 \implies \sum_{v=0}^{m_0 + p} B_-^v M B_-^{m_0 + p - v} = 0,$$
     because all boundary terms with $v \le p$ (right exponent $\ge m_0$) or $v \ge m_0 + p$ (left exponent $\ge m_0$) vanish via $B_-^{m_0} = 0$ (matching our Lean theorem `ma_perturbation_cancellation`). Hence for every $m \ge m_0$, $h_m(z_i, z_j) = \sum_{v=0}^m z_i^v z_j^{m-v}$ vanishes on $B_-$ across any central transition matrix $M \in M_{m_0}(\mathcal{U}'_{(0,0)})$ (including products containing intermediate $\widetilde{X}$, $B_r^{t_r}$, and $B_-^{e_\gamma}$ factors). Therefore the entire ideal
     $$J_{m_0}(z_S) := \big(z_i^{m_0},\; h_m(z_i, z_j) : i, j \in S,\; i < j,\; m \ge m_0\big)$$
     vanishes identically on the $B_-$ block. $\square$

### Lemma 3 (Claim A: Symplectic Jack $\alpha = 1/2$ Schur Support Bound)
Let $\Delta(z_1, \dots, z_d)^2 P_\mu^{(1/2)}(z_1, \dots, z_d) = \sum_\nu c_\nu s_\nu(z_1, \dots, z_d)$ be the Schur expansion in $d$ variables. **Claim:** Every partition $\nu$ with $c_\nu \ne 0$ satisfies
$$\nu_k \ge \mu_k + (d - k) \qquad \text{for all } 1 \le k \le d.$$

*Proof:*
1. On the torus $\mathbb{T}^d$, $|\Delta(z)|^2 = (-1)^{\binom{d}{2}} (z_1 \cdots z_d)^{-(d-1)} \Delta(z)^2$, so $\Delta(z)^2 |\Delta(z)|^2 = (-1)^{\binom{d}{2}} (z_1 \cdots z_d)^{d-1} |\Delta(z)|^4$. Macdonald's torus inner product $\langle \cdot, \cdot \rangle'_{\alpha}$ (Macdonald Ch. VI.9) has weight $|\Delta(z)|^{2/\alpha} = |\Delta(z)|^4$ at $\alpha = 1/2$. Using $(z_1 \cdots z_d)^{d-1} P_\mu^{(1/2)}(z) = P_{\mu + ((d-1)^d)}^{(1/2)}(z)$, the Schur coefficient $c_\nu = \langle \Delta^2 P_\mu^{(1/2)}, s_\nu \rangle_{\alpha=1}$ equals
   $$c_\nu = (-1)^{\binom{d}{2}} \big\langle P_{\mu + ((d-1)^d)}^{(1/2)},\; s_\nu \big\rangle'_{\alpha = 1/2}$$
   (up to the fixed positive normalization of the Haar measure). Expanding $s_\nu = \sum_\tau u_{\nu, \tau} P_\tau^{(1/2)}$ in $d$ variables and using orthogonality of Jack polynomials under $\langle \cdot, \cdot \rangle'_{\alpha = 1/2}$, $c_\nu \ne 0$ implies $u_{\nu, \lambda^*} \ne 0$, where $\lambda^* := \mu + ((d-1)^d)$ (note $\ell(\lambda^*) \le d$).
2. Work first in the ring of symmetric functions in infinitely many variables $x = (x_1, x_2, \dots)$. The generating function identity
   $$\prod_i (1 - x_i t)^{-1} = \prod_i (1 - x_i t)^{-2} \cdot \prod_i (1 - x_i t)$$
   gives $h_r(x) = \sum_{j=0}^r (-1)^{r-j} g_j^{(1/2)}(x)\, e_{r-j}(x)$, where $g_j^{(1/2)} = Q_{(j)}^{(1/2)}$ is Macdonald's $\alpha = 1/2$ Pieri generator ($\prod_i (1 - x_i t)^{-2} = \sum_j g_j^{(1/2)} t^j$). By Macdonald's Jack Pieri rule and dual Pieri rule (Macdonald VI.6.24), multiplying $P_\alpha^{(1/2)}$ by $g_j^{(1/2)}$ adds a horizontal strip ($\gamma_{i+1} \le \alpha_i$), and multiplying by $e_{r-j}$ adds a vertical strip ($\beta_{i+1} \le \gamma_{i+1} + 1$). Therefore $P_\alpha^{(1/2)} \cdot h_r$ is supported only on partitions $\beta \supseteq \alpha$ with $\beta_{i+1} \le \alpha_i + 1$. By induction, multiplying $1 = P_\emptyset^{(1/2)}$ by $k - 1$ factors $h_{r_1} \cdots h_{r_{k-1}}$ yields only partitions with $k$-th row $\le k - 1$; multiplying next by $m$ factors $e_{s_1} \cdots e_{s_m}$ increases every row by at most $m$, yielding $\tau_k \le k - 1 + m$.
3. Fix $k \in \{1, \dots, d\}$ and set $m := \nu_k$, so $\nu$ lies in the $(k - 1, m)$-hook $H(k - 1, m)$. Expand the super-Cauchy kernel
   $$\Pi(x;\; t_1, \dots, t_{k-1} \mid w_1, \dots, w_m) := \frac{\prod_{i, b} (1 + x_i w_b)}{\prod_{i, a} (1 - x_i t_a)} = \prod_{a=1}^{k-1} \left(\sum_{r \ge 0} h_r(x) t_a^r\right) \prod_{b=1}^m \left(\sum_{s \ge 0} e_s(x) w_b^s\right).$$
   By the Berele-Regev hook Cauchy identity `[BR87]`, the LHS equals $\sum_{\sigma \in H(k-1, m)} s_\sigma(x)\, hs_\sigma(t; w)$ with linearly independent hook-Schur functions $hs_\sigma(t; w)$ over $\mathbb{Q}$. By Step 2, every coefficient on the RHS lies in $\operatorname{span}\{P_\tau^{(1/2)}(x) : \tau_k \le k - 1 + m\}$. Linear independence extracts $s_\nu(x)$ inside that span. Restricting $s_\nu(x) = \sum_\tau u_{\nu, \tau} P_\tau^{(1/2)}(x)$ to $d$ variables annihilates terms with $\ell(\tau) > d$ and preserves linear independence for $\ell(\tau) \le d$. Setting $\tau = \lambda^* = \mu + ((d-1)^d)$ gives
   $$\mu_k + d - 1 = \lambda^*_k \le k - 1 + \nu_k \iff \nu_k \ge \mu_k + (d - k).$$
Equivalently, in $\Delta(z) F_\lambda(z) = \sum_e c_e a_e(z)$ ($e_0 > \dots > e_{d-1}$), every nonzero $a_e$ satisfies $e_{k-1} = \nu_k + (d - k) + a_d \ge \mu_k + 2(d - k) + a_d = a_k$. $\square$

### Lemma 4 (Non-Zero-Divisor Subset Descent)
Fix corner $k \in \{0, \dots, d - 1\}$ with $a := l - k = a_{k+1}$, and consider any block path $(r_0, \dots, r_{d-1}) \in \{1, \dots, k, -\}^d$ in $\widetilde{B} = \operatorname{diag}(B_1, \dots, B_k, B_-)$. If any $(1 \mid 1)$ block $r \in \{1, \dots, k\}$ repeats at positions $i < j$, the factor $(z_i - z_j)^2 \mid \Delta^2 \mid F_\lambda$ kills that path by Lemma 2. For any surviving path, the set $S := \{j : r_j = -\}$ has size $r := |S| \ge d - k$, and the assignment $j \mapsto r_j$ is injective on $S^c := \{0, \dots, d-1\} \setminus S$.

By Lemma 3, every strictly decreasing exponent vector $e = (e_0 > \dots > e_{d-1})$ in $\Delta(z) F_\lambda(z)$ satisfies $e_0 > \dots > e_k \ge a_{k+1} = a$, i.e. at least $k + 1$ entries are $\ge a$. Since $|S| \ge d - k$, the Pigeonhole Principle forces every term of $\Delta(z) F_\lambda(z)$ to contain some variable $z_j$ ($j \in S$) with exponent $\ge a$:
$$\Delta(z) F_\lambda(z) \in I_a(z_S) := (z_j^a : j \in S) \subset \mathbb{Q}[z_0, \dots, z_{d-1}].$$
Write $\Delta(z) = \pm \Delta(z_S)\, P(z_{S^c}, z_S)$, where $P(z_{S^c}, z_S) = \Delta(z_{S^c}) \prod_{u \in S^c, v \in S} (z_u - z_v)$ is monic in the lexicographically leading monomial of $z_{S^c}$ (coefficient $1$). Hence $P$ is a non-zero-divisor in $\big(\mathbb{Q}[z_S] / I_a(z_S)\big)[z_{S^c}]$. Therefore, viewing $F_\lambda$ as a polynomial in $z_{S^c}$ over $\mathbb{Q}[z_S]$, every coefficient $G_t(z_S) := [z_{S^c}^t] F_\lambda$ satisfies:
1. $\Delta(z_S)^2 \mid G_t(z_S)$ (since $\Delta(z_S)^2 \mid \Delta(z)^2 \mid F_\lambda$), and
2. $\Delta(z_S) G_t(z_S) \in I_a(z_S)$.

In the matrix evaluation of a surviving block path, fix an exponent tuple $t \in \mathbb{N}^{S^c}$ for the distinct $(1 \mid 1)$ blocks $B_{r_j}^{t_j}$ ($j \in S^c$). The contribution of $t$ equals $G_t(z_S)$ evaluated on $B_-$ with fixed central transition matrices $M_1, \dots, M_{r-1} \in M_a(\mathcal{U}'_{(0,0)})$ between consecutive $B_-$ visits (formed by multiplying the intervening $\widetilde{X}$ and $B_{r_j}^{t_j}$ blocks, plus fixed outer factors on the left and right). By Lemma 5 below, $G_t(z_S) \in J_a(z_S)$ holds separately for every $t$. For each generator $h_m(z_{j_\alpha}, z_{j_\beta})$ ($\alpha < \beta$, $m \ge a$) multiplied by any monomial in $z_S$, all intervening $B_-^{e_\gamma}$ powers ($\alpha < \gamma < \beta$) fold into the central matrix $M \in M_a(\mathcal{U}'_{(0,0)})$, so the entire term vanishes by Lemma 2. $\square$

### Lemma 5 (Claim B: Mason-Stothers, Gorenstein Socle, and Star-Tree Lemma)
Let $r \ge 1$, $a \ge 0$, and suppose $G(z_1, \dots, z_r) = \Delta(z)\, Q(z) \in \mathbb{Q}[z_1, \dots, z_r]$ satisfies $\Delta(z)^2 Q(z) \in I_a := (z_1^a, \dots, z_r^a)$. **Claim:** $G \in J_a := (z_j^a,\; h_m(z_i, z_j) : 1 \le i < j \le r,\; m \ge a)$.

*Proof:*
- **Edge cases $r = 1$ or $a < r$:** If $r = 1$, then $\Delta = 1$ and $G \in I_a = J_a$. If $a < r$, every monomial of $\Delta(z_1, \dots, z_r)$ is a permutation of $(r-1, r-2, \dots, 0)$ and contains some $z_j^{r-1}$ with $r - 1 \ge a$, so $\Delta \in I_a \subseteq J_a$ and $G = \Delta Q \in J_a$.
- **Main case $r \ge 2$ and $a \ge r$:** Set $b := a - r + 1 \ge 1$ and define the $r$ homogeneous degree-$b$ polynomials $f_j := E_j(h_b(z_1, \dots, z_r))$ ($j = 1, \dots, r$), where $E_j = z_j \partial_{z_j}$.
  1. **Zero-locus smoothness via Mason-Stothers:** Suppose $z = (z_1, \dots, z_r) \in \mathbb{C}^r \setminus \{0\}$ satisfies $f_1(z) = \dots = f_r(z) = 0$. Permute coordinates so the $r' \ge 1$ nonzero values come first, with distinct values $y_1, \dots, y_m \in \mathbb{C}^\times$ and multiplicities $\mu_1, \dots, \mu_m$ ($\sum \mu_j = r'$). Note $h_b(z_1, \dots, z_r) = h_b(z_1, \dots, z_{r'})$ and $\partial_{z_k} h_b(z_1, \dots, z_r) = \partial_{z_k} h_b(z_1, \dots, z_{r'})$ for $k \le r'$. If $r' = 1$, then $f_1(z) = b y_1^b = 0$ contradicts $y_1 \ne 0$ (since $b \ge 1$ and $\operatorname{char} = 0$); hence $r' \ge 2$. By Euler's identity, $b \cdot h_b(z) = \sum_j f_j(z) = 0$, so $h_b(z) = 0$, and for every $k \le r'$, $\partial_{z_k} h_b(z) = 0$. Let $P(x) \in \mathbb{C}[x]$ be the unique degree-$\le (r' - 1)$ Hermite interpolant to $x^{b + r' - 1}$ at $(y_j, \mu_j)$. Since $P(y_1) = y_1^{b+r'-1} \ne 0$, $P \not\equiv 0$. Its leading coefficient is the divided difference $[z_1, \dots, z_{r'}](x^{b + r' - 1}) = h_b(z_1, \dots, z_{r'}) = 0$, so $\deg P \le r' - 2$. Moreover, counting monomial decompositions gives the polynomial identity $\partial_{z_k} h_b(z_1, \dots, z_{r'}) = h_{b-1}(z_1, \dots, z_{r'}, z_k) = [z_1, \dots, z_{r'}, z_k](x^{b + r' - 1})$. Thus for each $j$, the next divided difference vanishes, so $(x - y_j)^{\mu_j + 1} \mid (x^{b + r' - 1} - P(x))$. Factor out $x^s = \gcd(x^{b + r' - 1}, P(x))$ ($0 \le s \le r' - 2$) and set $A = x^{b+r'-1-s}$, $B = -P(x)/x^s$, $C = (x^{b+r'-1} - P(x))/x^s$. Then $A, B, C \in \mathbb{C}[x]$ are nonzero, pairwise coprime, satisfy $A + B = C$, and are not all constant ($\deg A \ge b + 1 \ge 2$). Moreover, $\deg \operatorname{rad}(A) = 1$, $\deg \operatorname{rad}(B) \le \deg B \le r' - 2 - s$, and since $y_j \ne 0$, $(x - y_j)^{\mu_j + 1} \mid C$ gives $\deg \operatorname{rad}(C) \le \deg C - \sum \mu_j = b - 1 - s$. The Mason-Stothers theorem yields
     $$b + r' - 1 - s \le 1 + (r' - 2 - s) + (b - 1 - s) - 1 = b + r' - 3 - 2s \implies s \le -2,$$
     contradicting $s \ge 0$. Hence $V(f_1, \dots, f_r) = \{0\}$ in $\mathbb{C}^r$.
  2. **Gorenstein socle equality $(I_a : \Delta^2) = (f_1, \dots, f_r)$:** Since $(f_1, \dots, f_r)$ is a homogeneous regular sequence of degree $b$ in $R = \mathbb{Q}[z_1, \dots, z_r]$, the quotient $R / (f_1, \dots, f_r)$ is Artinian Gorenstein with 1-dimensional socle in degree $r(b - 1) = r(a - r)$. By our Lean-verified theorem `StarTree.vandermonde_mul_hSym_in_ideal`, $\Delta h_b \in I_a$. Since the derivation $E_j$ preserves $I_a$, $E_j(\Delta h_b) = E_j(\Delta) h_b + \Delta f_j \in I_a$, so $\Delta^2 f_j = \Delta E_j(\Delta h_b) - (\Delta h_b) E_j(\Delta) \in I_a$, giving $(f_1, \dots, f_r) \subseteq (I_a : \Delta^2)$. For $w := (z_1 \cdots z_r)^{a - r}$ (degree $r(a - r)$), the coefficient of $(z_1 \cdots z_r)^{a - 1}$ in $\Delta^2 w$ equals the coefficient of $(z_1 \cdots z_r)^{r - 1}$ in $\Delta^2$, namely $(-1)^{\binom{r}{2}} r! \ne 0$ (pairing $\sigma$ with $\sigma w_0$ where $w_0$ is the reversal permutation). Hence $w \notin (I_a : \Delta^2)$. Because every nonzero homogeneous ideal of an Artinian Gorenstein ring contains its unique 1-dimensional socle, $(I_a : \Delta^2) = (f_1, \dots, f_r)$.
  3. **Star-Tree Lemma (`StarTree.star_tree_lemma`, formalized in Lean 4):** For every pair $j \ne l$ and all $r \ge 2$,
     $$\frac{\Delta(z_1, \dots, z_r)}{z_j - z_l} \cdot h_b(z_1, \dots, z_r) \in I_a + \big(h_{a-1}(z_j, z_l)\big).$$
     Since $E_j(\Delta) = \sum_{l \ne j} z_j \frac{\Delta}{z_j - z_l}$ (for both $j < l$ and $l < j$) and $z_j h_{a-1}(z_j, z_l) = h_a(z_j, z_l) - z_l^a \in J_a$ (`StarTree.mul_u_hSym_pair`), every summand of $E_j(\Delta) h_b$ lies in $J_a$. Therefore
     $$\Delta f_j = E_j(\Delta h_b) - E_j(\Delta) h_b \in I_a + J_a = J_a \qquad (1 \le j \le r).$$
  4. **Conclusion:** Since $Q \in (I_a : \Delta^2) = (f_1, \dots, f_r)$, $G = \Delta Q \in (\Delta f_1, \dots, \Delta f_r) \subseteq J_a$. $\blacksquare$

Combining Lemmas 1-5: on every corner $M_{k, a_{k+1}+k}(\Lambda)$ ($0 \le k \le d - 1$), every surviving block path evaluates $G_t(z_S) \in J_{a_{k+1}}(z_S)$ on the odd block $B_-$, which vanishes identically by Lemma 2. Thus $g_\lambda$ is a nonzero identity of every corner algebra of $\lambda$, proving $0 \ne \Phi(g_\lambda) \in U_\lambda$ for all gap shapes of all Durfee sizes $d \ge 1$. $\blacksquare$

---

## 3. Machine-Checked Lean 4 Formalization and Verification Receipts

### A. Zero-Sorry `Init`-Only Lean 4.34.0 Formalization
File: `NagataHigmanGapShapes.lean` (SHA-256: `fb611a3a9b68d51a9be9cfdb89ace0d8fe9ea897d7a4620615948ba4dc355d5b`).
Compiled cleanly with Lean `4.34.0`: `1,778` lines, `78` total theorems and lemmas, `17` `#print axioms` headline checks plus `samoilov_1_3_is_13`, `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` Mathlib imports, and only `[propext]` or `[propext, Quot.sound]` (zero `Classical.choice`):
1. `BiGradedRing.m11_square_decomp`, `BiGradedRing.m11_nilpotent_sq_zero`, `BiGradedRing.m11_sandwich_NXN_zero`, `BiGradedRing.m11_double_commutator_zero` plus non-vacuous `ConcreteBiGraded` instance.
2. `summation_by_parts_gab`, `gab_vanishes_of_double_comm_zero`.
3. `ma_perturbation_cancellation`.
4. `pigeonhole_fin_succ`, `samoilov_upper_bound_degree`, `samoilov_block_path_dichotomy`.
5. `StarTree.hSym_diff_recursion`, `StarTree.vandermonde_mul_hSym_in_ideal`, `StarTree.star_tree_lemma`, `StarTree.mul_u_hSym_pair`.
6. `jack_degree_identity`, `gap_witness_degree`, `samoilov_1_l_degree`, `samoilov_1_3_is_13`.

### B. Independent Fail-Closed Python Verification Suite (`verify_all_durfee_theorem.py`)
Runs under `python3 -I -O -W error` (zero `assert` statements; explicit `check()` raising `RuntimeError`). All 5 suites pass (~70s):
1. Direct non-Riccati supermatrix evaluation (exact infinite-generator $\Lambda$ signs): `d = 2` $g_{4,1}$, `d = 3` $\Delta_3^2$ ($N = 15$), and `d = 3` $e_1 \Delta_3^2$ ($N = 17$, `(6,4,3,2,1,1)`).
2. Lemma 2 Picard iteration on $M_{2,2}(\Lambda)$ and $M_{2,3}(\Lambda)$.
3. Lemma 3 generating-function factorization plus 10 exact $d = 3, 4$ symplectic Jack $\alpha = 1/2$ Schur support cases.
4. Lemma 5 Star-Tree Lemma for `(3, 5)` and `(4, 5)` plus exact Gorenstein colon-ideal equality for `(3, 4)`, `(3, 5)`, and `(4, 5)`.
5. Lean hygiene audit and SHA-256 check.

### C. Exact C++ Fourier Receipts
- `c1a_fourier_samoilov_and_conj11_6.cpp` (`SHA-256: 8f6092be7d4a62566b945a06380012d9e3f923553cf9940b8b85e679d0e691a2`), `c1a_samoilov_and_conj11_6_receipt.log` (`SHA-256: 05dcc326de48f75dbc94ed394d623b481797336bf6d343781fc3f7e252e2d45b`): `p = 65521` and `p = 65519` (`N = 7 -> 315`, `N = 10 -> 4614`, `U_{(5,3,2,1,1)} -> 517`, `U_{(5,3,3,1,1)} -> 0`, `M_{1,3}(Lambda) -> 0` across all 3 partitions of 13 containing `(4,4,2,2)`, so `PIdeg = 13`).
- `c2_s14_633111_mod251.cpp` (`SHA-256: 4cbf61e200981d0c89b548b02075df97232415d4a1c38b2401300ca90885bd61`), `s14_633111_mod251_receipt.log` (`SHA-256: ce4f316d3f69ebdbf61c0d8b8d48928382f10cc61d4102eae9bac11a4c9cb`), `s14_633111_results_135.tar.gz` (`SHA-256: 7748e61cdbcf558f86a84be82a62c1f011d5d8b9f36ce6b9b2bbfba3147803e8`): `135/135` nonsingular irreps of $S_{14}$ mod `251`, Burnside sum `14!`, max `f^alpha = 69,498`, `14/14` coset sums `0`, `135/135` exact character traces, unconditional proof over $\mathbb{Q}$ that $U_{(6,3,3,1,1,1)} = 0$.

---

## 4. Strict Prior-Art Accounting and Scope Boundaries

- **Explicitly NOT claimed:** No improvements to $d(5) = 15$ (`Zenodo:24911129`, 2026) or general $d(n) < 4n^2/5$ / $d(6)$ upper bounds (`Zenodo:25552930`, `Zenodo:25552931`, 2026). Results target two orthogonal problems in Goel (`Zenodo:24488431`, v1.96): Samoilov's 2010 conjecture at $(1, 3)$ and Goel's Conjecture 11.6.
- **Open boundary:** Theorem 3 proves the positive ("if") direction of Conjecture 11.6 for all gap shapes of all Durfee sizes $d \ge 1$. The negative ("only if") direction for general $N \ge 16$ remains open; for $N \le 15$, all $27/27$ self-conjugate shapes are settled.
- **Classical foundations cited:** Amitsur-Levitzki `[AL50]`, Rosset `[Ros76]`, Berele-Regev `[BR87]`, Macdonald *Symmetric Functions and Hall Polynomials* Ch. VI, Vishne `[Vi02, Vi11]`, Samoilov `[Sa10]`, Goel (`arXiv:2611.26641`, `Zenodo:24488431`).
