# Polynomially Ambiguous Weighted Automata over Fields: A Proof of the Mazowiecki–Puch–Smertnig Eigenvalue Conjectures

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/mazowiecki-puch-smertnig-2502-07356-polyamb>
- **Source problem:** arXiv:2502.07356
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25543466>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-24-000277](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000277&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
## Abstract

Mazowiecki, Puch and Smertnig conjectured (STACS 2026, Conjectures 33 and 34) that a function $f\colon\Sigma^*\to K$ recognised by a weighted automaton over a field $K$ is recognised by a polynomially ambiguous one whenever all eigenvalues of the transition matrices $M(w)$ lie in a finitely generated semigroup $G\subseteq\Kb$ with $\alpha^N\in K$ for all $\alpha\in G$. Puch and Smertnig had proved this when every transition matrix is invertible. We prove both conjectures over every field, in every characteristic, without assuming minimality. More precisely, $f$ is a $K$-linear combination of Cauchy products of at most $m$ rational P\'olya series, where $m$ is the composition length of the representation, so $f$ is recognised by an automaton with $O(|w|^{m-1})$ accepting runs. The mechanism is a corner reduction: an element of minimal nonzero rank in each irreducible block cuts out a semigroup of invertible maps that controls the block at the level of series, and unit equations confine that semigroup to finitely many cosets of a block-scalar group.

## Introduction

A weighted automaton over a field $K$ and a finite alphabet $\Sigma$ is a tuple $\cA=(d,I,M,F)$ with $I\in K^{1\times d}$, $F\in K^{d\times1}$ and a monoid homomorphism $M\colon\Sigma^*\to K^{d\times d}$; it recognises $f(w)=I\,M(w)\,F$. Bell and Smertnig~\cite{BS21} proved Reutenauer's conjecture~\cite{Reu79}: $f$ is recognised by an *unambiguous* weighted automaton if and only if its values lie in $\Lambda\cup\{0\}$ for a finitely generated group $\Lambda\le K^\times$. Mazowiecki, Puch and Smertnig~\cite{MPS} asked for the analogous arithmetic characterisation one level up the ambiguity hierarchy. They proved \cite[Theorem~28]{MPS} that if $f$ is recognised by a *polynomially ambiguous* weighted automaton, then there are a finitely generated multiplicative semigroup $G\subseteq\Kb$ and $N\ge1$ such that the characteristic roots of all sequences $(f(uw^nv))_{n\ge0}$ lie in $G$ and $\alpha^N\in K$ for all $\alpha\in G$, and they conjectured the converse in a pumping form \cite[Conjecture~33]{MPS} and in an equivalent global form \cite[Conjecture~34]{MPS} that constrains the eigenvalues of all matrices $M(w)$. Puch and Smertnig~\cite[Theorem~1.6(2)]{PS} had proved Conjecture~34 when every $M(a)$ is invertible. We prove the general case.

\begin{mainthm}
Let $\cA=(d,I,M,F)$ be a weighted automaton over a field $K$ and a finite alphabet $\Sigma$, recognising $f\colon\Sigma^*\to K$. Suppose there are a finitely generated multiplicative semigroup $G\subseteq\Kb$ and an integer $N\ge1$ such that

-  every nonzero eigenvalue of every matrix $M(w)$, $w\in\Sigma^*$, lies in $G$, and

-  $\alpha^N\in K$ for every $\alpha\in G$.

Let $m\le d$ be the number of composition factors of $\Kb^{\,d}$ as a module over the $\Kb$-algebra spanned by $M(\Sigma^*)$. Then:

-  $f$ is a finite $K$-linear combination of Cauchy products $\xi_1a_1\xi_2a_2\cdots a_{k-1}\xi_k$ with $1\le k\le m$, letters $a_j\in\Sigma$, and rational P\'olya series $\xi_j\colon\Sigma^*\to K$;

-  $f$ is recognised by a weighted automaton over $K$ with at most $C(|w|+1)^{m-1}$ accepting runs on every word $w$, for a constant $C$.

\end{mainthm}

Here $(\xi_1a_1\xi_2\cdots a_{k-1}\xi_k)(w)=\sum\xi_1(w_1)\cdots\xi_k(w_k)$, summed over all factorisations $w=w_1a_1w_2\cdots a_{k-1}w_k$ with $w_j\in\Sigma^*$. Only nonzero eigenvalues enter~(H1), so whether $0\in G$ is irrelevant; $\cA$ need not be minimal, and $K$ is arbitrary.

\begin{maincor}[{\cite[Conjectures~33 and~34]{MPS}}]
For a function $f\colon\Sigma^*\to K$ recognised by a weighted automaton over $K$, the following are equivalent.

-  $f$ is recognised by a polynomially ambiguous weighted automaton over $K$.

-  There are a finitely generated semigroup $G\subseteq\Kb$ and $N\ge1$ with (H2) such that the characteristic roots of every sequence $(f(uw^nv))_{n\ge0}$, $u,w,v\in\Sigma^*$, lie in $G$.

-  There are $G$ and $N$ with (H2) such that all eigenvalues of all $M(w)$ lie in $G$, for a minimal weighted automaton $(d,I,M,F)$ recognising $f$.

-  There are $G$ and $N$ with (H2) such that (H1) holds for some weighted automaton recognising $f$.

\end{maincor}

For $m=1$, part~(main-a) makes $f$ finitely ambiguous. The exponent $m-1$ is sharp for $m=2$: the binary value of a word is recognised by a linearly ambiguous two-state triangular automaton but by no finitely ambiguous one, as its value set $\N$ is not a B\'ezivin set \cite[Section~4]{MPS}. Without~(H2) the conclusion holds over $K(\Gamma')$, $\Gamma':=\langle G\setminus\{0\}\rangle$, but need not descend to $K$: the Fibonacci automaton over $\Q$ has eigenvalues $(1\pm\sqrt5)/2$, no power of which is rational \cite[Section~2]{MPS}.

### Architecture of the proof

After a routine reduction (Section~(sec:reduction)), $M$ is block upper triangular over a finite extension $L$ of a finitely generated subfield $K_1\subseteq K$, each diagonal block spans a full matrix algebra, and all nonzero eigenvalues lie in a finitely generated group $\Gamma\le L^\times$ with $\Gamma^N\subseteq K_1$. For polynomial ambiguity, Puch and Smertnig factor an invertible representation through a block-triangular one whose diagonal blocks are monomial \cite[Theorem~1.6(2) and Proposition~9.4]{PS}. This fails for singular matrices, even in irreducible blocks. The irreducible semigroup generated by $\mathrm{diag}(2,1)$, $\mathrm{diag}(1/2,1)$, $e_1(e_1+e_2)^{\top}$ and $e_2(e_1+e_2)^{\top}$ has spectrum in $\langle2\rangle\cup\{0\}$, yet it contains the infinitely many idempotents $\mathrm{diag}(2^n,1)\,e_1(e_1+e_2)^{\top}\mathrm{diag}(2^{-n},1)$, which no epimorphic image of a monomial semigroup can contain \cite[Section~11]{PS}. We therefore never factor the singular semigroup. Instead we fix a diagonal block $\mu:=M_{ii}$ of the block-triangular form, whose values $\mu(w)$ may be singular, and argue as follows.
\begin{center}\smallskip
\begin{tikzpicture}[node distance=0.3cm and 0.35cm, box/.style={draw, rounded corners, align=center, font=\footnotesize, inner sep=3pt, text width=2.25cm, minimum height=1.05cm}, >=Stealth]
\node[box] (a) {diagonal\\ block $\mu$};
\node[box, right=of a] (b) {corner\\ $T\subseteq\GL(U)$};
\node[box, right=of b] (c) {$T\subseteq\bigcup_\tau A_\tau\Delta$,\\ scalars in $\Gamma$};
\node[box, right=of c] (d) {\mbox{$K_1$-coords of}\\ corner: P\'olya};
\node[box, right=of d] (e) {entries of $\mu$ in the P\'olya span};
\draw[->] (a) -- (b); \draw[->] (b) -- (c); \draw[->] (c) -- (d); \draw[->] (d) -- (e);
\end{tikzpicture}
\smallskip\end{center}
Here $E=\mu(w_0)$ has minimal nonzero rank and $\rank E^2=\rank E$, so the nonzero $E\mu(z)E$ restrict to a semigroup $T$ of *invertible* maps of $U=\im E$ (Lemma~(lem:corner)). Unit equations place $T$ in finitely many cosets $A_\tau\Delta$ of a block-scalar group with scalars in $\Gamma$ (Theorem~(thm:corner)), rebuilding the Puch--Smertnig mechanism for semigroups not known to be finitely generated, in all characteristics. The $K_1$-coordinates of corner entries are then rational P\'olya series over $K_1$, and the sandwich identity~(eq:sandwich) expresses every entry of $\mu$ as an $L$-linear combination of such series (Proposition~(prop:polya)). By~\cite{BS21} these series are unambiguous, and the block-triangular product gives Theorem~(thm:main). For invertible $M(a)$ one takes $w_0=\varepsilon$, so $E=1$ and $T=\mu(\Sigma^*)$, the setting of~\cite{PS}.

## Preliminaries

We write $[n]:=\{1,\dots,n\}$ and $\N:=\{0,1,2,\dots\}$, and use the notions of accepting run, polynomial ambiguity and unambiguity of~\cite{MPS,BS21}. A series $h\colon\Sigma^*\to k$ is *rational over $k$* if it is recognised by a weighted automaton over $k$, and a rational series is a *P\'olya series over $k$* if $h(\Sigma^*)\subseteq\Lambda\cup\{0\}$ for a finitely generated group $\Lambda\le k^\times$. We write $\mu_\infty(k)$ for the group of roots of unity in $k$ and $\sqrt\Lambda:=\{x\in k^\times:x^n\in\Lambda\text{ for some }n\ge1\}$ for the radical of $\Lambda\le k^\times$.

A vanishing sum of nonzero field elements is *non-degenerate* if no nonempty proper subsum vanishes; every vanishing sum of nonzero terms splits into non-degenerate vanishing subsums. For $\Lambda\le\mathbb F^\times$ let $\PP^k(\Lambda)$ be the set of points of $\PP^k(\mathbb F)$ with a representative in $\Lambda^{k+1}$.

*Unit equations in characteristic $0$* (Evertse~\cite{Eve84}, van der Poorten--Schlickewei~\cite{vdPS91}; in this form \cite[Proposition~4.1]{BS21}). If $\chr\mathbb F=0$, $\Lambda\le\mathbb F^\times$ is finitely generated, $k\ge1$ and $a_0,\dots,a_k\in\mathbb F^\times$, then $a_0x_0+\dots+a_kx_k=0$ has only finitely many non-degenerate solutions in $\PP^k(\Lambda)$.

*Unit equations in characteristic $p$* (Derksen--Masser \cite[Theorem~3(1)]{DM12}). If $\chr\mathbb F=p>0$, $\Lambda\le\mathbb F^\times$ has $\sqrt\Lambda$ finitely generated, $k\ge2$ and $a_0,\dots,a_k\in\mathbb F^\times$, then there are a power $q$ of $p$ and finitely many sets
\[
[\psi_1,\dots,\psi_h]_q\{\tau\}=\bigl\{(\psi_1^{-1}\varphi_q^{e_1}\psi_1)\cdots(\psi_h^{-1}\varphi_q^{e_h}\psi_h)(\tau):e_1,\dots,e_h\in\N\bigr\}\subseteq\PP^k(\Lambda)
\]
with $0\le h\le k-1$,
covering all non-degenerate solutions in $\PP^k(\Lambda)$. Here $\tau\in\PP^k(\Lambda)$, $\varphi_q$ raises every coordinate to the $q$-th power, and each $\psi_i$ multiplies the coordinates by elements $\beta_0,\dots,\beta_k\in\sqrt\Lambda$.

## Reduction to a block-triangular representation

If $d=0$ then $f=0$ and $m=0$, and there is nothing to prove. If $\Sigma=\emptyset$ and $d\ge1$, then $f$ is a multiple of the indicator series $\mathbf{1}_{\{\varepsilon\}}$ of the empty word, recognised by a one-state automaton. So assume $d\ge1$ and $\Sigma\ne\emptyset$.

We shrink $K$ to a finitely generated field $K_1$ and pass to a finite extension $L/K_1$: finite generation makes $\mu_\infty(L)$ finite and, in characteristic $p$, radicals of finitely generated groups finitely generated, as the unit equation theorems require; $[L:K_1]<\infty$ allows restriction of scalars back to $K_1$; and $\Gamma^N\subseteq K_1$ makes $\Gamma/(\Gamma\cap K_1^\times)$ finite.

**Lemma.** 
Under the hypotheses of Theorem~(thm:main) there exist

- a subfield $K_1\subseteq K$, finitely generated over its prime field, containing all entries of $I$, $F$ and $M(a)$ for $a\in\Sigma$;

- a finite extension $L\supseteq K_1$ inside $\Kb$ and a finitely generated group $\Gamma\le L^\times$ containing every nonzero eigenvalue of every $M(w)$, with $\gamma^N\in K_1$ for all $\gamma\in\Gamma$;

- a matrix $Q\in\GL_d(L)$ and $d=d_1+\dots+d_m$ such that every $M'(w):=Q^{-1}M(w)Q$ is block upper triangular with diagonal blocks $M_{ii}(w)\in M_{d_i}(L)$, and $\spn_L\{M_{ii}(w):w\in\Sigma^*\}=M_{d_i}(L)$ for every $i$.

Here $m$ is as in Theorem~(thm:main).

**Proof.** 
Since every nonzero element of $G$ is a product of nonzero generators, $\Gamma_0:=\langle G\setminus\{0\}\rangle\le\Kb^\times$ is finitely generated, and $\gamma^N\in K$ for $\gamma\in\Gamma_0$ by~(H2). Let $K_0\subseteq K$ be generated over the prime field by the entries of $I$, $F$, $M(a)$. Eigenvalues of $M(w)$ are algebraic over $K_0$, so by~(H1) the nonzero ones lie in $\Gamma:=\{\gamma\in\Gamma_0:\gamma\text{ algebraic over }K_0\}$, a finitely generated group with generators $\gamma_1,\dots,\gamma_{t}$. Put $K_1:=K_0(\gamma_1^N,\dots,\gamma_{t}^N)\subseteq K$.

Choose a maximal chain of $M(\Sigma^*)$-invariant subspaces of $\overline{K_1}^{\,d}$ and an adapted basis, forming the columns of $Q$. The diagonal blocks $M_{ii}$ are monoid homomorphisms whose spans are irreducible unital subalgebras of $M_{d_i}(\overline{K_1})$, hence full matrix algebras by Burnside's theorem; in particular they remain irreducible over $\Kb$, so $m$ is the composition length. Let $L:=K_1(\gamma_1,\dots,\gamma_t,\text{entries of }Q)$. Then $M_{ii}(\Sigma^*)$ contains $d_i^2$ matrices that are linearly independent over $\overline{K_1}$, hence an $L$-basis of $M_{d_i}(L)$.

We fix these data, put $\rho:=[L:K_1]$, $I':=IQ$ and $F':=Q^{-1}F$, so $f(w)=I'M'(w)F'$. Since $\det(X-M(w))=\prod_i\det(X-M_{ii}(w))$,
\begin{equation}
\text{every nonzero eigenvalue of every }M_{ii}(w)\text{ lies in }\Gamma.
\end{equation}

## The invertible corner of an irreducible block

Fix a block $i$ and write $n:=d_i$, $\mu:=M_{ii}\colon\Sigma^*\to M_n(L)$ and $S:=\mu(\Sigma^*)$, so $\spn_LS=M_n(L)$. Let $r:=\min\{\rank A:A\in S\setminus\{0\}\}$.

**Lemma.** 
There is a word $w_0$ such that $E:=\mu(w_0)$ satisfies $\rank E=\rank E^2=r$. Put $U:=\im E$, so $L^n=U\oplus\ker E$, and $Z(z):=E\mu(z)E=\mu(w_0zw_0)$ for $z\in\Sigma^*$. Then $Z(z)$ vanishes on $\ker E$, maps into $U$, and either $Z(z)=0$ or $Z(z)|_U\in\GL_L(U)$. The set
\[
T:=\{Z(z)|_U:z\in\Sigma^*,\ Z(z)\ne0\}\subseteq\GL_L(U)
\]
is a subsemigroup with $\spn_LT=\End_L(U)$, and every eigenvalue of every element of $T$ lies in $\Gamma$.

**Proof.** 
Pick $A\in S$ of rank $r$. Since $S$ spans $M_n(L)$, nondegeneracy of the trace form gives $B\in S$ with $\tr(AB)\ne0$. Then $E:=AB\in S$ is not nilpotent, so $E^2\ne0$ and $r\le\rank E^2\le\rank E\le r$. Equality of ranks gives $U\cap\ker E=0$, so $L^n=U\oplus\ker E$ and $E|_U$ is invertible.

If $Z(z)\ne0$, then $Z(z)\in S$ has rank $r$, kills $\ker E$ and maps into the $r$-dimensional space $U$, so $Z(z)|_U$ is invertible. For two such $z_1,z_2$ we have $Z(z_1)Z(z_2)=Z(z_1w_0w_0z_2)$, whose restriction to $U$ is a product of invertible maps; so $T$ is a semigroup.

The matrices $Z(z)$ span $EM_n(L)E$. Given $\phi\in\End_L(U)$, let $P$ be the projection onto $U$ along $\ker E$ and $\iota\colon U\hookrightarrow L^n$ the inclusion; then $Y:=\iota(E|_U)^{-1}\phi(E|_U)^{-1}P$ satisfies $(EYE)|_U=\phi$. Hence $T$ spans $\End_L(U)$. Finally $Z(z)=Z(z)|_U\oplus0$ with respect to $U\oplus\ker E$, so the eigenvalues of $Z(z)|_U$ are nonzero eigenvalues of $\mu(w_0zw_0)$ and lie in $\Gamma$ by~(eq:block-spec).

Simplicity of $M_n(L)$ lets the corner control all of $\mu$ at the level of series, with no factorisation of $S$.

**Lemma.** 
There are $c_1,\dots,c_\ell\in L$ and words $y_1,y'_1,\dots,y_\ell,y'_\ell$ such that
\begin{equation}
\mu(w)=\sum_{a,a'=1}^{\ell}c_ac_{a'}\,\mu(y_a)\,Z(y'_a\,w\,y_{a'})\,\mu(y'_{a'})\qquad\text{for all }w\in\Sigma^*.
\end{equation}

**Proof.** 
The span of $SES$ is stable under multiplication by $S$ on both sides, hence by $\spn_LS=M_n(L)$; it is a nonzero two-sided ideal of the simple ring $M_n(L)$, so $1=\sum_ac_a\mu(y_a)E\mu(y'_a)$. Insert this identity on both sides of $\mu(w)$.

## Semigroups of invertible matrices with finitely generated spectrum

**Theorem.** 
Let $L$ be finitely generated over its prime field, $U$ an $L$-vector space of dimension $r\ge1$, $\Gamma\le L^\times$ a finitely generated group, and $T\subseteq\GL_L(U)$ a subsemigroup such that

-  $\spn_LT=\End_L(U)$, and

-  every eigenvalue of every element of $T$ lies in $\Gamma$.

Then there are a decomposition $U=V_1\oplus\dots\oplus V_s$ into nonzero subspaces and finitely many $A_1,\dots,A_t\in T$ such that every $X\in T$ can be written $X=A_\tau\,\delta$ with $\tau\in[t]$ and $\delta\in\GL_L(U)$ acting on each $V_j$ as multiplication by an element of $\Gamma$.

Puch and Smertnig proved results of this type for finitely generated semigroups in any characteristic and, under uniform power-splitting, for arbitrary semigroups in characteristic $0$ \cite[Section~3]{PS}. In characteristic $0$ their results already apply to $T$, whose spectrum lies in $\Gamma\subseteq L$; in positive characteristic $T$, not known to be finitely generated, lies outside both cases. We give one proof valid in every characteristic, following their strategy and their density argument for Derksen--Masser orbits \cite[Section~5]{PS}. Spectrum in one finitely generated $\Gamma$ together with $\spn_LT=\End_L(U)$ yields Burnside's trace finiteness (Lemma~(lem:burnside)) in every characteristic, and since inverses need not lie in $T$, all exponents stay positive.

The steps combine as follows. A fixed power $\omega$ makes every element steady (via unit equations in characteristic $0$, a $p$-power in characteristic $p$, and finiteness of $\mu_\infty(L)$), and unit equations bound the number of nonzero block products by $r^3$ (Sections~(ss:unit) to~(ss:block)). This bound stabilises the itineraries of any $B\in T$ through the eigenspaces of a steady $A\in T$, so steady elements commute (Section~(ss:permute)). All of $T$ then permutes the eigenspaces of a steady $A^\ast$ with the most eigenvalues (Section~(ss:separating)), and Burnside's trace argument finishes the proof (Section~(ss:finite)).

Throughout this section the hypotheses of Theorem~(thm:corner) hold. By~(T1) we may fix a basis $C_1,\dots,C_{r^2}$ of $\End_L(U)$ consisting of elements of $T$. By~(T2),
\begin{equation}
\tr Y=\gamma_1+\dots+\gamma_r\quad\text{with }\gamma_1,\dots,\gamma_r\in\Gamma,\qquad\text{for every }Y\in T.
\end{equation}

### Consequences of the unit equation theorems

For $p>0$, non-degenerate solutions of a unit equation fill finitely many Derksen--Masser Frobenius orbits rather than a finite set, so the ratios $x_i/x_j$ are only sparse (Lemma~(lem:sparse)). This suffices: Lemma~(lem:box) still finds positive exponents avoiding the finitely many bad configurations of Lemma~(lem:block-bound). We call $F\subseteq\Z$ *sparse* if \mbox{$|F\cap[-R,R]|=o(R)$} as $R\to\infty$. Finite unions of sparse sets are sparse.

**Lemma.** 
Let $\Lambda\le L^\times$ be finitely generated, $k\ge1$, $a_0,\dots,a_k\in L^\times$, $\pi\colon\Lambda\to\Z$ a homomorphism, and $i\ne j$. Then the set of values $\pi(x_i/x_j)$, over all non-degenerate solutions $x\in\Lambda^{k+1}$ of $a_0x_0+\dots+a_kx_k=0$, is sparse.

**Proof.** 
In characteristic $0$ the set is finite by the unit equation theorem. Let $\chr L=p>0$. For $k=1$ the only projective solution is $(-a_1:a_0)$; let $k\ge2$. Since $L$ is finitely generated, $\sqrt\Lambda$ is finitely generated \cite[Lemma~4.3]{BS21}, so Derksen--Masser supplies finitely many sets $O=[\psi_1,\dots,\psi_h]_q\{\tau\}$ covering the solutions, and it suffices to treat one $O$.

The group $\sqrt\Lambda/\Lambda$ is finitely generated and torsion, hence of finite exponent $N_0$, and $\pi'(x):=\pi(x^{N_0})$ extends $N_0\pi$ to $\sqrt\Lambda$. Let $O_\ell\subseteq O$ be the subset with $e_1=\dots=e_{h-\ell}=0$ and $P_\ell:=\{\pi'(y_i/y_j):y\in O_\ell\}$. We show $|P_\ell\cap[-R,R]|=O((\log R)^\ell)$ by induction; $P_0$ is a point.

For $\ell\ge1$, let $\beta_0,\dots,\beta_k$ be the multipliers of $\psi_{h-\ell+1}$ and $c:=\pi'(\beta_i/\beta_j)$. Each $y\in O_\ell$ has the form $(\psi^{-1}_{h-\ell+1}\varphi_q^e\psi_{h-\ell+1})(y')$ with $y'\in O_{\ell-1}$, and then
\[
\pi'(y_i/y_j)=q^e(u+c)-c,\qquad u:=\pi'(y'_i/y'_j)\in P_{\ell-1}.
\]
If this lies in $[-R,R]$, then either $u=-c$, or $q^e\le R+|c|$ and $|u|\le R+2|c|$. So
\[
|P_\ell\cap[-R,R]|\le1+\bigl(1+\log_q(R+|c|)\bigr)\,\bigl|P_{\ell-1}\cap[-R-2|c|,R+2|c|]\bigr|.
\]
By induction, $|P_\ell\cap[-R,R]|=O((\log R)^\ell)$; in particular $P_h$ is sparse. Since $P_h=N_0\cdot\{\pi(y_i/y_j):y\in O\}$, the set $\{\pi(y_i/y_j):y\in O\}$ is sparse.

**Lemma.** 
Let $\phi_1,\dots,\phi_\nu\colon\Z^k\to\Z$ be nonzero homomorphisms and $F_1,\dots,F_\nu\subseteq\Z$ sparse. Then some $x\in\Z_{\ge1}^k$ has $\phi_u(x)\notin F_u$ for all $u$.

**Proof.** 
Write $\phi_u(x)=\sum_jc_{u,j}x_j$ with $c_{u,j_u}\ne0$, and $C_u:=\sum_j|c_{u,j}|$. Fixing the other coordinates in $[1,R]$, the map $x_{j_u}\mapsto\phi_u(x)$ is injective on $[1,R]$ with values in $[-C_uR,C_uR]$. So at most $R^{k-1}|F_u\cap[-C_uR,C_uR]|=o(R^k)$ points of $[1,R]^k$ are exceptional for $\phi_u$, and for large $R$ the $\nu$ exceptional sets do not cover $[1,R]^k$.

The next lemma rules out the linear growth $n\lambda^{n-1}$ that a Jordan block would produce in characteristic $0$ (Lemma~(lem:diag)).

**Lemma.** 
Let $\chr L=0$, $\Lambda\le L^\times$ finitely generated, and $a_1,\dots,a_\nu\in L^\times$ with $\nu\ge1$. Then some integer $n\ge1$ is not of the form $a_1y_1+\dots+a_\nu y_\nu$ with all $y_v\in\Lambda\cup\{0\}$.

**Proof.** 
Enlarge $\Lambda$ so that $2\in\Lambda$, and suppose every $n\ge1$ is represented. For $t\ge1$ and $n_t:=\sum_{c=1}^{\nu+1}2^{ct}$ this gives $y_v^{(t)}\in\Lambda$ for $v$ in a set $J_t\subseteq[\nu]$ with
\[
\sum_{c=1}^{\nu+1}2^{ct}-\sum_{v\in J_t}a_vy_v^{(t)}=0,
\]
a vanishing sum of nonzero terms.

Split it into non-degenerate vanishing subsums. A subsum of powers of $2$ alone is a positive integer, so each block containing some index $c$ also contains some $v\in J_t$; hence at most $\nu$ blocks contain indices $c$, and some block contains two indices $c_1<c_2$. There are finitely many possible blocks, so one block and one pair occur for infinitely many $t$. These $t$ give non-degenerate solutions in $\Lambda$ of one fixed unit equation in which the ratio of the two coordinates indexed by $c_2$ and $c_1$ equals $2^{(c_2-c_1)t}$ and so takes infinitely many values, contradicting the unit equation theorem.

### Diagonalisability and steady elements

**Lemma.** 
If $\chr L=0$, every $A\in T$ is diagonalisable over $L$.

**Proof.** 
The eigenvalues of $A$ lie in $\Gamma\subseteq L$. If $A$ is not diagonalisable, there are $\lambda\in\Gamma$ and basis vectors with $Ae_1=\lambda e_1$, $Ae_2=\lambda e_2+e_1$. Let $\psi\colon\End_L(U)\to L$ be the linear functional taking $X$ to the $e_1$-coefficient of $Xe_2$; then $\psi(A^n)=n\lambda^{n-1}$. By nondegeneracy of the trace form, $\psi=\sum_\kappa c_\kappa\tr(\,\cdot\,C_\kappa)$ with $c_\kappa\in L$. Let $\gamma_{\kappa,1}(n),\dots,\gamma_{\kappa,r}(n)\in\Gamma$ be the eigenvalues of $A^nC_\kappa\in T$. Then~(eq:trace-gamma) gives
\[
n=\sum_{\kappa:\,c_\kappa\ne0}\ \sum_{u=1}^{r}c_\kappa\,\lambda^{1-n}\gamma_{\kappa,u}(n),\qquad\lambda^{1-n}\gamma_{\kappa,u}(n)\in\Gamma,\qquad\text{for all }n\ge1.
\]
This contradicts Lemma~(lem:no-linear).

In characteristic $p$, Jordan blocks do occur, but a $p$-power kills them. Roots of unity among eigenvalue ratios would let eigenspaces merge under powers. Both effects are absorbed by one fixed exponent.

**Definition.** 
An element $g\in\GL_L(U)$ is *steady* if it is diagonalisable over $L$ and no quotient of two distinct eigenvalues of $g$ is a root of unity. Put $\omega:=2|\mu_\infty(L)|$ if $\chr L=0$, and $\omega:=2|\mu_\infty(L)|p^c$ if $\chr L=p>0$, where $p^c\ge r$. Here $\mu_\infty(L)$ is finite because $L$ is finitely generated over its prime field, and the factor $2$ makes $\omega$ at least $2$ even when $|\mu_\infty(L)|=1$, so that powers such as $B^{\omega-1}$ are positive powers and stay in $T$, which need not contain $1$.

**Lemma.** 
Steady elements and the exponent $\omega$ satisfy the following.

-  $A^\omega$ is steady for every $A\in T$.

-  If $g$ is steady, $W\subseteq U$ is a subspace and $g^kW\subseteq W$ for some $k\ge1$, then $gW\subseteq W$.

**Proof.** 
(steady-a) If $\lambda,\lambda'\in\Gamma$ are eigenvalues of $A$ with $(\lambda/\lambda')^\omega$ a root of unity, then $\lambda/\lambda'\in\mu_\infty(L)$ and $(\lambda/\lambda')^\omega=1$. In characteristic $0$, $A^\omega$ is diagonalisable by Lemma~(lem:diag). In characteristic $p$, each Jordan block $\lambda+J$ of $A$ has size at most $r\le p^c$, so $(\lambda+J)^{p^c}=\lambda^{p^c}$ and $A^{p^c}$ is diagonalisable.

(steady-b) The $k$-th powers of the distinct eigenvalues of $g$ are distinct, so each eigenprojection of $g$ is a polynomial in $g^k$ and preserves $W$; hence so does $g$.

### The bound on block products

Unit equations now bound the nonzero block products in all characteristics. For a steady $A\in T$ with eigenprojections $\Pi_a$ and $B_1,B_2,\ldots\in T$, a product $\Pi_{i_0}B_1\Pi_{i_1}\cdots$ of eigenprojections and elements of $T$ is a coefficient of the exponential polynomial $\vec n\mapsto A^{n_0}B_1A^{n_1}\cdots$, whose trace against each $C_\kappa$ is a sum of only $r$ elements of $\Gamma$. Non-degenerate unit equations allow at most $r$ coefficients to survive for each of the $r^2$ trace functionals $\tr(\,\cdot\,C_\kappa)$, which gives $r^3$ in total.

**Lemma.** 
Let $A\in T$ be steady with distinct eigenvalues $\lambda_1,\dots,\lambda_q$ and eigenprojections $\Pi_1,\dots,\Pi_q$. Then for all $\ell\ge1$ and $B_1,\dots,B_\ell\in T$,
\[
\bigl|\{(i_0,\dots,i_\ell)\in[q]^{\ell+1}:\Pi_{i_0}B_1\Pi_{i_1}B_2\cdots B_\ell\Pi_{i_\ell}\ne0\}\bigr|\le r^3.
\]

**Proof.** 
Let $X(\vec i):=\Pi_{i_0}B_1\Pi_{i_1}\cdots B_\ell\Pi_{i_\ell}$. By nondegeneracy of the trace form, $X(\vec i)\ne0$ implies $\tr(X(\vec i)C_\kappa)\ne0$ for some $\kappa\in[r^2]$, so it suffices to fix $\kappa$. Put $\theta(\vec i):=\tr(X(\vec i)C_\kappa)$ and \mbox{$\cI:=\{\vec i:\theta(\vec i)\ne0\}$}; it suffices to show $|\cI|\le r$.

For $\vec n\in\Z_{\ge1}^{\ell+1}$, the product $Y(\vec n):=A^{n_0}B_1A^{n_1}\cdots B_\ell A^{n_\ell}C_\kappa$ lies in $T$; no inverses occur, which is why we restrict to the positive cone. Substituting $A^n=\sum_a\lambda_a^n\Pi_a$ and using~(eq:trace-gamma), with eigenvalues $\gamma_1(\vec n),\dots,\gamma_r(\vec n)\in\Gamma$ of $Y(\vec n)$, we get
\begin{equation}
\sum_{\vec i\in\cI}\theta(\vec i)\,\vl(\vec i)^{\vec n}-\sum_{u=1}^{r}\gamma_u(\vec n)=0,\qquad\vl(\vec i)^{\vec n}:=\prod_t\lambda_{i_t}^{n_t}\in\Gamma.
\end{equation}
Call $\vec n$ *good* if no $\Omega\subseteq\cI\sqcup[r]$ with $|\Omega\cap\cI|\ge2$ indexes a non-degenerate vanishing subsum of~(eq:unit). For good $\vec n$, splitting~(eq:unit) into non-degenerate vanishing subsums puts each element of $\cI$ into a block together with at least one element of $[r]$ and no other element of $\cI$, so $|\cI|\le r$.

We now find a good $\vec n$. Fix $\Omega$ with $|\Omega\cap\cI|\ge2$, let $N(\Omega)$ be the set of $\vec n$ for which the $\Omega$-subsum is a non-degenerate vanishing sum, and choose $\vec i\ne\vec j$ in $\Omega\cap\cI$. For $\vec n\in N(\Omega)$ the terms of the subsum form a non-degenerate solution in $\Gamma$ of a fixed unit equation with coefficients $\theta(\vec i')$ and $-1$.

The map $\chi\colon\vec n\mapsto\vl(\vec i)^{\vec n}/\vl(\vec j)^{\vec n}$ is a homomorphism $\Z^{\ell+1}\to\Gamma$; some $\lambda_{i_t}/\lambda_{j_t}$ has infinite order because $A$ is steady, so there is a homomorphism $\pi\colon\Gamma\to\Z$ with $\phi_\Omega:=\pi\circ\chi\ne0$. By Lemma~(lem:sparse), $\phi_\Omega(N(\Omega))$ lies in a sparse set $F_\Omega$. Lemma~(lem:box), applied to the finitely many $\Omega$, yields $\vec n\in\Z_{\ge1}^{\ell+1}$ outside every $N(\Omega)$.

### Refinements permuted by an element of the semigroup

Lemma~(lem:block-bound) bounds by $r^3$, independently of the length, the number of ways the images of $B,B^2,\dots$ can branch across the eigenspaces of $A$. So the branching stops at some finite depth, after which every branch follows a single infinite itinerary of eigenspaces; the spaces $W(\vec m)$ below collect these itineraries.

**Lemma.** 
Let $A\in T$ be steady with eigenspaces $W_1,\dots,W_q$, and let $B\in T$. Then $U=\bigoplus_{c\in\cC}Y_c$ for finitely many nonzero subspaces $Y_c$, each contained in some $W_a$, and there is a permutation $\sigma$ of $\cC$ with $BY_c=Y_{\sigma(c)}$ for all $c$.

**Proof.** 
Let $\Pi_a$ be the eigenprojections of $A$. For $\vec m=(m_0,m_1,\dots)\in[q]^{\N}$ put
\[
W(\vec m):=\{v\in U:B^tv\in W_{m_t}\text{ for all }t\ge0\},
\]
and let $\sigma$ be the shift, so $BW(\vec m)\subseteq W(\sigma\vec m)$.

*The sum of the $W(\vec m)$ is direct.* Take a relation $\sum_{\vec m\in\mathcal N}v_{\vec m}=0$ with $0\ne v_{\vec m}\in W(\vec m)$ and $|\mathcal N|\ge2$ minimal, and choose $\vec m'\ne\vec m''$ in $\mathcal N$ and $t$ with $m'_t\ne m''_t$. Applying $\Pi_{m'_t}B^t$ and using injectivity of $B^t$ yields a shorter relation indexed by $\{\vec m\in\mathcal N:m_t=m'_t\}$, which contains $\vec m'$ but not $\vec m''$.

*The $W(\vec m)$ span $U$.* For $\vec i\in[q]^{\ell+1}$ let $B(\vec i):=\Pi_{i_\ell}B\Pi_{i_{\ell-1}}\cdots B\Pi_{i_0}$ and $\cB_\ell:=\{\vec i:B(\vec i)\ne0\}$. By Lemma~(lem:block-bound), $|\cB_\ell|\le r^3$. Since $\sum_aB(\vec i,a)=B\,B(\vec i)\ne0$ for $\vec i\in\cB_\ell$, truncation $\cB_{\ell+1}\to\cB_\ell$ is surjective. So $|\cB_\ell|$ is eventually constant, say for $\ell\ge\ell_0$, and then each $\vec i\in\cB_\ell$ has a unique extension $(\vec i,a)\in\cB_{\ell+1}$, with $B\,B(\vec i)=B(\vec i,a)$. Iterating, each $\vec i\in\cB_{\ell_0}$ determines a sequence $\vec m$ with $B(\vec i)U\subseteq W(\vec m)$. As $B^{\ell_0}=\sum_{\vec i}B(\vec i)$ and $B$ is invertible, $U=B^{\ell_0}U\subseteq\sum_{\vec m}W(\vec m)$.

*Conclusion.* Let $\cC:=\{\vec m:W(\vec m)\ne0\}$, a finite set. Then $\sigma(\cC)\subseteq\cC$, and
\[
U=BU\subseteq\bigoplus_{\vec m'\in\sigma(\cC)}W(\vec m')
\]
forces $\sigma(\cC)=\cC$. Comparing dimensions, $BW(\vec m)=W(\sigma\vec m)$.

**Corollary.** 
If $A,B\in T$ are both steady, then $B$ maps every eigenspace of $A$ onto itself; hence $AB=BA$, and $U$ is the direct sum of the joint eigenspaces of $A$ and $B$.

**Proof.** 
In Lemma~(lem:permute), let $k$ be the order of $\sigma$. Then $B^kY_c=Y_c$, so $BY_c=Y_c$ by Lemma~(lem:steady)(steady-b). Each eigenspace of $A$ is the sum of the $Y_c$ it contains, hence is $B$-stable.

### A separating steady element

Steady elements exist by Lemma~(lem:steady)(steady-a), and each has at most $r$ distinct eigenvalues. We fix a steady $A^\ast\in T$ whose number $s$ of distinct eigenvalues is maximal, with eigenvalues $\alpha_1,\dots,\alpha_s$ and eigenspaces $V_1,\dots,V_s$. If $g$ acts on $V_j$ as a scalar, we denote it $\delta_j(g)$. Maximality makes the $V_j$ as fine as steady elements allow, since a steady $B$ not scalar on some $V_j$ would combine with $A^\ast$ into a steady $A^{\ast k}B^{k'}$ with more eigenvalues. So every steady element, in particular every $\omega$-th power, is scalar on each $V_j$~(P1), and all of $T$ permutes the $V_j$~(P2).

**Lemma.** 
With $A^\ast$, $s$ and $V_1,\dots,V_s$ as above, the following hold.

-  Every steady element of $T$ acts on each $V_j$ as a scalar.

-  Every element of $T$ permutes the subspaces $V_1,\dots,V_s$.

**Proof.** 
(P1) Let $B\in T$ be steady with distinct eigenvalues $\beta_1,\dots,\beta_q$. By Corollary~(cor:commute), $U=\bigoplus Y_{j,b}$ with $Y_{j,b}:=V_j\cap\ker(B-\beta_b)$. If $B$ is not scalar on some $V_j$, at least $s+1$ of the $Y_{j,b}$ are nonzero. For $(k,k')\in\Z_{\ge1}^2$, the element $A^{\ast k}B^{k'}\in T$ acts on $Y_{j,b}$ as $\alpha_j^k\beta_b^{k'}$. For distinct pairs $(j,b)\ne(j',b')$, the set of $(k,k')$ for which $(\alpha_j/\alpha_{j'})^k(\beta_b/\beta_{b'})^{k'}$ is a root of unity is the kernel of a nonzero homomorphism $\Z^2\to\Gamma/\Gamma_{\mathrm{tors}}$, hence lies on a line through the origin. The points $(1,1),(1,2),\dots$ lie on distinct lines, so some $(k,k')$ avoids them all, and $A^{\ast k}B^{k'}$ is steady with at least $s+1$ distinct eigenvalues, contradicting the choice of $A^\ast$.

(P2) Let $B\in T$. Lemma~(lem:permute) for $A^\ast$ and $B$ gives $U=\bigoplus_cY_c$, with $Y_c\subseteq V_{j(c)}$ and $BY_c=Y_{\sigma(c)}$, so that $V_j=\bigoplus_{j(c)=j}Y_c$.

By Lemma~(lem:steady)(steady-a) and~(P1), $B^\omega$ acts on $V_j$ as a scalar $\delta_j(B^\omega)$. Consider $B':=B^{\omega-1}A^\ast B\in T$, a substitute inside the semigroup for the conjugate $B^{-1}A^\ast B$, which is available because $B^\omega$ is scalar on each $V_j$. For $v\in Y_c$ we have $Bv\in V_{j(\sigma(c))}$, hence
\[
B'v=\alpha_{j(\sigma(c))}\,\delta_{j(c)}(B^\omega)\,v.
\]
If $Y_c,Y_{c'}\subseteq V_j$ had $j(\sigma(c))\ne j(\sigma(c'))$, then the steady element $(B')^\omega$ would act on $Y_c$ and $Y_{c'}$ by different scalars, because $\alpha_{j(\sigma(c))}/\alpha_{j(\sigma(c'))}$ has infinite order; this contradicts~(P1). Hence $j(\sigma(c))=\vartheta(j(c))$ for a map $\vartheta\colon[s]\to[s]$, and $BV_j\subseteq V_{\vartheta(j)}$. Bijectivity of $B$ makes $\vartheta$ a permutation, and dimensions give $BV_j=V_{\vartheta(j)}$.

### Finiteness

In characteristic $p$ a linear group of bounded exponent need not be finite (unipotent groups), so Burnside--Schur is unavailable. Instead, the stabiliser of $V_j$ spans $\End_L(V_j)$ (compress $\spn_LT=\End_L(U)$ by the projection onto $V_j$), and spanning with a uniform projective exponent forces finiteness through the trace form.

**Lemma.** 
Let $V$ be a $k$-vector space of dimension $n\ge1$, $H\le\GL_k(V)$ a subgroup spanning $\End_k(V)$, and $e\ge1$ such that $h^e$ is a scalar for every $h\in H$. Then the image of $H$ in $\PGL_k(V)$ is finite.

**Proof.** 
Over $\overline k$, let $\widehat H:=\{\beta h:\beta\in\overline k^\times,\ h\in H,\ \det(\beta h)=1\}\le\SL(\overline k\otimes V)$. It spans $\End(\overline k\otimes V)$ and has the same image in $\PGL(\overline k\otimes V)$ as $H$, and $\PGL_k(V)\to\PGL(\overline k\otimes V)$ is injective; so it suffices to show that $\widehat H$ is finite. For $x\in\widehat H$, $x^e$ is a scalar of determinant $1$, so $x^{en}=1$ and $\tr x$ takes at most $(en)^n$ values. Fix a basis $x_1,\dots,x_{n^2}\in\widehat H$; by nondegeneracy of the trace form the map $x\mapsto(\tr(xx_\kappa))_\kappa$ is injective on $\widehat H$, so $|\widehat H|\le(en)^{n^3}$.

**Proof (Proof of Theorem~(thm:corner)).** 
Let $\Mon$ be the group of $g\in\GL_L(U)$ permuting $V_1,\dots,V_s$, and $\Delta\trianglelefteq\Mon$ the subgroup acting on every $V_j$ as a scalar. By~(P2), $T\subseteq\Mon$, and by Lemma~(lem:steady)(steady-a) and~(P1), $A^\omega\in\Delta$ for all $A\in T$.

The image $\overline T$ of $T$ in $\Mon/\Delta$ is a semigroup in which $x^\omega=1$ for all $x$, so it contains $1$ and $x^{-1}=x^{\omega-1}$ and is a group of exponent dividing $\omega$. Its preimage $\cG:=T\Delta$ is a group with $g^\omega\in\Delta$ for all $g\in\cG$.

We show $[\cG:\Delta]<\infty$. Fix $j$, let $H_j:=\{g\in\cG:gV_j=V_j\}$, and let $\Pi_j$ be the projection onto $V_j$ along the other $V_i$. For $g\in\cG$, $\Pi_jg\Pi_j$ equals $g\Pi_j$ if $g\in H_j$ and $0$ otherwise. Since $\cG\supseteq T$ spans $\End_L(U)$, writing $\phi\Pi_j=\sum_gc_gg$ for $\phi\in\End_L(V_j)$ and compressing by $\Pi_j$ gives $\phi=\sum_{g\in H_j}c_g\,g|_{V_j}$. So $\{g|_{V_j}:g\in H_j\}$ spans $\End_L(V_j)$, and the $\omega$-th power of each of its elements is a scalar; by Lemma~(lem:burnside) its image in $\PGL_L(V_j)$ is finite.

The kernel $\cG_0:=\bigcap_jH_j$ of the permutation action has index at most $s!$, and the homomorphism \mbox{$\cG_0\to\prod_j\PGL_L(V_j)$} has finite image and kernel $\Delta$.

Choose $A_1,\dots,A_t\in T$ representing the cosets of $\Delta$ in $\cG$. For $X\in T$ write $X=A_\tau\delta$ with $\delta\in\Delta$. Both $A_\tau^{\omega-1}X=A_\tau^\omega\delta$ and $A_\tau^\omega$ lie in $T\cap\Delta$, whose elements act on each $V_j$ by an eigenvalue, hence by an element of $\Gamma$ by~(T2). Therefore $\delta_j(\delta)$, which equals $\delta_j(A_\tau^{\omega-1}X)\,\delta_j(A_\tau^\omega)^{-1}$, lies in $\Gamma$.

## Irreducible blocks are spanned by P\'olya series

**Proposition.** 
Let $\mu=M_{ii}$ and $E$, $U$, $Z$, $T$ be as in Lemma~(lem:corner). For all $p,q\in[d_i]$ there are rational P\'olya series $\xi_1,\dots,\xi_\nu\colon\Sigma^*\to K_1$ over $K_1$ and $l_1,\dots,l_\nu\in L$ with $M_{ii}(w)_{p,q}=\sum_\varsigma l_\varsigma\,\xi_\varsigma(w)$ for all $w$.

**Proof.** 
By Lemma~(lem:corner), Theorem~(thm:corner) applies to $T$ and yields $U=V_1\oplus\dots\oplus V_s$ and $A_1,\dots,A_t$. Recall $r=\dim U$. Choose a basis $u_1,\dots,u_r$ of $U$ adapted to this decomposition, with $u_\beta\in V_{j(\beta)}$, extend it by a basis of $\ker E$, and let $u_\alpha^\ast$ be the dual basis. Put $x_{\alpha\beta}(z):=u_\alpha^\ast Z(z)u_\beta$ for $\alpha,\beta\in[r]$. Since $Z(z)$ kills $\ker E$ and maps into $U$,
\begin{equation}
Z(z)=\sum_{\alpha,\beta=1}^rx_{\alpha\beta}(z)\,u_\alpha u_\beta^\ast,
\end{equation}
and $x_{\alpha\beta}$ is rational over $L$, recognised by $(d_i,u_\alpha^\ast E,\mu,Eu_\beta)$.

Let $\Gamma_1:=\Gamma\cap K_1^\times$. The finitely generated group $\Gamma/\Gamma_1$ is killed by $N$, hence finite; let $g_1,\dots,g_h$ represent its cosets. If $Z(z)\ne0$, then $Z(z)|_U=A_\tau\delta$ with $\delta u_\beta=\delta_{j(\beta)}(\delta)u_\beta$ and $\delta_{j(\beta)}(\delta)\in\Gamma$, so
\[
x_{\alpha\beta}(z)=(A_\tau)_{\alpha\beta}\,\delta_{j(\beta)}(\delta)=(A_\tau)_{\alpha\beta}\,g_\eta\,\gamma\qquad\text{for some }\eta\in[h],\ \gamma\in\Gamma_1.
\]
For a $K_1$-linear map $\pi\colon L\to K_1$ this gives $\pi(x_{\alpha\beta}(z))=\pi((A_\tau)_{\alpha\beta}g_\eta)\,\gamma$, because $\gamma\in K_1$. So $\pi\circ x_{\alpha\beta}$ takes values in $\Lambda\cup\{0\}$, where $\Lambda\le K_1^\times$ is generated by $\Gamma_1$ and the finitely many nonzero values $\pi((A_\tau)_{\alpha\beta}g_\eta)$. It is rational over $K_1$ by restriction of scalars. Hence:
\begin{equation}
\pi\circ x_{\alpha\beta}\text{ is a rational P\'olya series over }K_1\text{ for every }K_1\text{-linear }\pi\colon L\to K_1.
\end{equation}

Finally, let $b_1,\dots,b_\rho$ be a $K_1$-basis of $L$ with coordinate functionals $\pi_1,\dots,\pi_\rho$. Combining~(eq:sandwich) and~(eq:Zexp),
\[
M_{ii}(w)_{p,q}=\sum_{a,a'=1}^{\ell}\sum_{\alpha,\beta=1}^{r}\sum_{e=1}^{\rho}c_ac_{a'}\bigl(\mu(y_a)u_\alpha\bigr)_p\bigl(u_\beta^\ast\mu(y'_{a'})\bigr)_q\,b_e\,\pi_e\bigl(x_{\alpha\beta}(y'_a\,w\,y_{a'})\bigr),
\]
and each series $w\mapsto\pi_e(x_{\alpha\beta}(y'_awy_{a'}))$ is a rational P\'olya series over $K_1$ by~(eq:polya), as shifts $w\mapsto h(uwv)$ preserve rationality and create no new values.

## Proofs of Theorem~(thm:main
 and Corollary~\ref{cor:char)}

**Proof (Proof of Theorem~(thm:main)).** 
Write $M'(w)=(M'_{ij}(w))$ in blocks, with $M'_{ij}=0$ for $i>j$, and $I'=(I'_i)$, $F'=(F'_i)$. For $w=x_1\cdots x_n$ with $x_t\in\Sigma$, expanding $M'(x_1)\cdots M'(x_n)$ blockwise and recording where the block index strictly increases,
\begin{multline}
f(w)=\sum_{k=1}^{m}\ \sum_{i_1<\dots<i_k}\ \sum_{a_1,\dots,a_{k-1}\in\Sigma}\ \sum_{w=w_1a_1\cdots a_{k-1}w_k}\\
I'_{i_1}M_{i_1i_1}(w_1)M'_{i_1i_2}(a_1)\cdots M'_{i_{k-1}i_k}(a_{k-1})M_{i_ki_k}(w_k)F'_{i_k}.
\end{multline}
By~(eq:expand), $f$ is an $L$-linear combination of Cauchy products $h_1a_1\cdots a_{k-1}h_k$, $k\le m$, of entry series $h_j$ of diagonal blocks. By Proposition~(prop:polya) and multilinearity of Cauchy products,
\[
f=\sum_{\varsigma=1}^{\nu}C_\varsigma\cdot\xi_{\varsigma,1}a_{\varsigma,1}\xi_{\varsigma,2}\cdots a_{\varsigma,k_\varsigma-1}\xi_{\varsigma,k_\varsigma},\qquad C_\varsigma\in L,\ 1\le k_\varsigma\le m,
\]
with rational P\'olya series $\xi_{\varsigma,j}\colon\Sigma^*\to K_1$. Let $\pi\colon L\to K_1$ be $K_1$-linear with $\pi(1)=1$. As $f$ and these Cauchy products are $K_1$-valued, applying $\pi$ replaces $C_\varsigma$ by $\pi(C_\varsigma)\in K_1\subseteq K$. This proves~(main-a).

For~(main-b), drop summands with $\pi(C_\varsigma)=0$; each $\xi_{\varsigma,j}$ is recognised by an unambiguous automaton $(\mathcal Q_j,I^{(j)},M^{(j)},F^{(j)})$ over $K_1\subseteq K$ \cite[Theorem~1.2]{BS21}. For each remaining summand, chain these on disjoint state sets, scaling the first initial weights by $\pi(C_\varsigma)$ and adding $a_{\varsigma,j}$-transitions $p\to p'$ of weight $F^{(j)}_pI^{(j+1)}_{p'}$. Accepting runs on $w$ switch component exactly at $k_\varsigma-1$ positions and correspond injectively to these choices of positions, so this automaton recognises the summand with at most \mbox{$\binom{|w|}{k_\varsigma-1}\le(|w|+1)^{m-1}$} accepting runs. Their disjoint union recognises $f$ with at most $\nu(|w|+1)^{m-1}$ accepting runs.

**Proof (Proof of Corollary~(cor:char)).** 
(c1)$\Rightarrow$(c2) is \cite[Theorem~28]{MPS}, with $0$ adjoined. For (c2)$\Rightarrow$(c3), every nonzero eigenvalue of $M(w)$ for a minimal automaton is a characteristic root of some $(f(uw^nv))_n$ \cite[Lemma~35]{MPS}, so $G\cup\{0\}$ works. (c3)$\Rightarrow$(c4) is trivial, and (c4)$\Rightarrow$(c1) is Theorem~(thm:main). Conjecture~33 of~\cite{MPS} is (c2)$\Rightarrow$(c1); Conjecture~34 is (c3)$\Rightarrow$(c1), or (c4)$\Rightarrow$(c1) for an arbitrary automaton.

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Claude Fable 5.2, and Claude Opus 5.5 did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof that $f$ is recognised by a polynomially ambiguous weighted automaton under the hypotheses of Theorem~(thm:main) (Conjecture~34 of~\cite{MPS} for an arbitrary recognising automaton) is archived at <https://doi.org/10.5281/zenodo.25543466>; it takes the two unit equation theorems, the Bell--Smertnig theorem~\cite[Theorem~1.2]{BS21} and the finite generation of radicals~\cite[Lemma~4.3]{BS21} as explicit hypotheses, and does not formalise the normal form~(main-a), the exponent $m-1$ in~(main-b), or Corollary~(cor:char). The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-24-000277`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000277&version=1>).

## References

- **[BS21]** J.~Bell and D.~Smertnig, *Noncommutative rational P\'olya series*, Selecta Math. (N.S.) **27** (2021), no.~3, Paper No.~34; [doi:10.1007/s00029-021-00629-2](https://doi.org/10.1007/s00029-021-00629-2).

- **[DM12]** H.~Derksen and D.~Masser, *Linear equations over multiplicative groups, recurrences, and mixing~I*, Proc. Lond. Math. Soc. (3) **104** (2012), no.~5, 1045--1083; [doi:10.1112/plms/pdr040](https://doi.org/10.1112/plms/pdr040).

- **[Eve84]** J.-H.~Evertse, *On sums of $S$-units and linear recurrences*, Compositio Math. **53** (1984), no.~2, 225--244.

- **[MPS]** F.~Mazowiecki, A.~Puch, and D.~Smertnig, *Pumping-like results for copyless cost register automata and polynomially ambiguous weighted automata*, STACS 2026, LIPIcs **364** (2026), 67:1--67:21; [doi:10.4230/LIPIcs.STACS.2026.67](https://doi.org/10.4230/LIPIcs.STACS.2026.67); [arXiv:2502.07356](https://arxiv.org/abs/2502.07356).

- **[PS]** A.~Puch and D.~Smertnig, *Factoring through monomial representations: arithmetic characterizations and ambiguity of weighted automata*, preprint, 2024; [arXiv:2410.03444](https://arxiv.org/abs/2410.03444).

- **[Reu79]** C.~Reutenauer, *On P\'olya series in noncommuting variables*, Fundamentals of Computation Theory (FCT 1979, Berlin/Wendisch-Rietz), Math. Res. **2**, Akademie-Verlag, Berlin, 1979, pp.~391--396.

- **[vdPS91]** A.~J.~van der Poorten and H.~P.~Schlickewei, *Additive relations in fields*, J. Austral. Math. Soc. Ser. A **51** (1991), no.~1, 154--170.
