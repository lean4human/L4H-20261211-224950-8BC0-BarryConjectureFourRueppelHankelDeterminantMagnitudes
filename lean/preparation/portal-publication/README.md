# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Barry’s Conjecture Four on Rueppel Hankel Determinant Magnitudes

## Original statement

    Let $a_j=[x^j](1-x+x^2r(x^2))$. For each nonnegative integer $n$, let $H_n=\det(a_{i+j})_{0\le i,j\le n}$, the determinant of the integer Hankel matrix of size $n+1$. Barry conjectured that
    $$
    |H_n|=D(n)\qquad\text{for every }n\ge 0.
    $$

## Source or original work

    Paul Barry, Conjectures and results on some generalized Rueppel sequences, July 2021 revision. Section Three, Conjecture Four, page five.

## Definitions and assumptions

    Work over the integers. Set $r(x)=\sum_{k\ge 0}x^{2^k-1}$, the Rueppel generating series. For each positive integer $n$, write $n=\sum_{i=0}^{m}d_i2^i$ in binary, with $d_i\in\{0,1\}$ and $d_m=1$. Define $D(n)=\#\{i\mid 1\le i\le m,\ d_i\ne d_{i-1}\}$, the adjacent digit change count that Barry associates with $\mathrm{A037834}$. Set $D(0)=1$, the initial value of the Hankel transform printed on the page of the conjecture.
