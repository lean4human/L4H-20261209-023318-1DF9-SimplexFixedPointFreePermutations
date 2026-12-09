# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bardakov et al.’s question on fixed-point-free permutation solutions of the n-simplex equation

## Original statement

    For which integers $n>2$ does a permutation of the $n$ coordinate positions with no fixed point give a set-theoretic solution of the $n$-simplex equation? Determine the full set of such dimensions. The Lean target gives the classification by asserting
    $$
    \forall n>2,\quad
    \bigl[\exists s\in S_n,\ (\forall i,\ s(i)\ne i)\ \land\
    (\forall X,\ T_s\text{ solves the }n\text{-simplex equation on }X)\bigr]
    \ \Longleftrightarrow\ n\text{ is even}.
    $$

## Source or original work

    Bardakov et al., Set-Theoretical Solutions of Simplex Equations, arXiv:2206.08906v1 (2022), §4.2, Question 4.15(2), p. 20. The Russian journal original in Mat. Trudy 27(1) (2024), p. 29, lists this as Question 4.22.

## Definitions and assumptions

    Let $S_n$ denote the permutations of $\{1,\ldots,n\}$ and let $X$ be an arbitrary set. The simple map associated to $s$ is $T_s(x_1,\ldots,x_n)=(x_{s(1)},\ldots,x_{s(n)})$. On configurations of elements of $X$ indexed by the edges of the complete graph on $\{1,\ldots,n+1\}$, let $R_v$ apply $T_s$ to the edges incident to $v$ in increasing order of their other endpoint, leaving the other coordinates unchanged. The equation is $R_1\cdots R_{n+1}=R_{n+1}\cdots R_1$. The permutation $s$ must work for every $X$. The swap $P_{12}(x_1,x_2)=(x_2,x_1)$ is the Yang–Baxter solution at $n=2$ that motivates the question.
