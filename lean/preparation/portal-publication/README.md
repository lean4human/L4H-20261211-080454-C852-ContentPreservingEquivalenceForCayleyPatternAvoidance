# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Content-preserving equivalence for Cayley pattern avoidance

## Original statement

    Let $p$ and $q$ be Cayley permutation patterns of the same length. For every pair of nonnegative integers $n$ and $k$, let $\mathrm{Cay}_k(p)[n]$ be the set of length-$n$ Cayley permutations with maximum letter exactly $k$ that avoid $p$, and define $\mathrm{Cay}_k(q)[n]$ likewise.
    
    Suppose that
    $$
    \lvert\mathrm{Cay}_k(p)[n]\rvert=\lvert\mathrm{Cay}_k(q)[n]\rvert
    \qquad\text{for every }n,k\ge 0.
    $$
    Must there, for every $n,k\ge 0$, exist a bijection
    $$
    f_{n,k}\colon\mathrm{Cay}_k(p)[n]\longrightarrow\mathrm{Cay}_k(q)[n]
    $$
    such that, for every $w\in\mathrm{Cay}_k(p)[n]$ and every $a\in[k]$, the letter $a$ occurs equally often in $w$ and $f_{n,k}(w)$? Equivalently, does Cayley-max-equivalence imply strong Cayley equivalence?

## Source or original work

    Giulio Cerbai, Anders Claesson, Dana C. Ernst and Hannah Golab, Pattern-avoiding Cayley permutations via combinatorial species, Section Eight, Conjecture Eight dot Five, printed page 295.

## Definitions and assumptions

    Write $[k]=\{1,\ldots,k\}$, with $[0]=\varnothing$. A Cayley permutation of length $n$ and exact maximum $k$ is a word whose set of letters is exactly $[k]$. The empty word belongs to the class $n=k=0$.
    
    A word $w=w_1\cdots w_n$ contains a pattern $p=p_1\cdots p_m$ if there exist positions $1\le i_1<\cdots<i_m\le n$ such that, for every $1\le r<s\le m$, both $w_{i_r}<w_{i_s}\iff p_r<p_s$ and $w_{i_r}=w_{i_s}\iff p_r=p_s$. It avoids $p$ if there is no such subsequence.
