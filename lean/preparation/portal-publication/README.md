# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the saturation parameter bounded above by the Lovász theta number of the complement?

## Original statement

    Let $G=(V,E)$ be a finite simple graph with $n=|V|\ge 1$, and write $\overline G$ for its complement. For real $k\in[1,n]$, define the Narasimhan–Manber parameter by
    $$
    \vartheta_k(G)=\max\left\{\sum_{i,j\in V}X_{ij}:\ 0\preceq X\preceq I,\ \operatorname{tr}(X)=k,\ X_{ij}=0\text{ for }ij\in E\right\}.
    $$
    The saturation parameter is $\mu(G)=\min\{k\in[1,n]:\vartheta_k(G)=n\}$. Equivalently, the paper gives
    $$
    \mu(G)=\min\left\{\operatorname{tr}(X):\ 0\preceq X\preceq I,\ X_{ij}=0\text{ for }ij\in E,\ \sum_{i,j\in V}X_{ij}=n\right\}.
    $$
    For any graph $H$ on $V$, its Lovász theta number is
    $$
    \vartheta(H)=\max\left\{\sum_{i,j\in V}Y_{ij}:\ Y\succeq 0,\ \operatorname{tr}(Y)=1,\ Y_{ij}=0\text{ for }ij\in E(H)\right\}.
    $$
    Is it true that
    $$
    \mu(G)\le \vartheta(\overline G)
    $$
    for every such graph $G$?

## Source or original work

    Marcel K. Carli Silva, Gabriel Coutinho, Thiago Oliveira, and Levent Tunçel. Preprint on fold generalizations of Lovász theta and their sandwich theorems, September 2026. Section Seven, Open Questions, item three, page seventeen. The conjecture is also stated in Section Two, subsection Two, page eight.

## Definitions and assumptions

    The graph is an arbitrary nonempty finite simple undirected graph. The matrices $X$ and $Y$ are real symmetric matrices indexed by $V\times V$. The inequalities $0\preceq X\preceq I$ require both $X$ and $I-X$ to be positive semidefinite, where $I$ is the identity matrix. The parameter $k$ ranges over the real interval $[1,n]$. In the theta program, using $H=\overline G$ prescribes zero entries on distinct nonadjacent pairs of $G$.
