# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Brenti–Sentinelli Problem 1 on the Left Weak Lattice of Odd Wachs Permutations

## Original statement

    For each positive integer $m$, let $W(S_{2m+1})$ consist of the permutations of $[2m+1]=\{1,\ldots,2m+1\}$ in which each pair of values $(2a-1,2a)$, for $1\le a\le m$, occupies consecutive positions in either order. Equip this set with the induced left weak order $\le_L$ from $S_{2m+1}$.
    
    Is $(W(S_{2m+1}),\le_L)$ a lattice for every $m\ge 1$? In other words, do any two of its elements have both a least upper bound and a greatest lower bound within $W(S_{2m+1})$?

## Source or original work

    Francesco Brenti and Paolo Sentinelli, Wachs permutations, Bruhat order and weak order, arXiv:2212.04932v1 (9 December 2022). §6, Problem 1, p. 37. Definitions in §2, pp. 4–5.

## Definitions and assumptions

    The value $2m+1$ is unpaired. For permutations $u,v$, the left weak comparison is $u\le_L v$ if and only if $\ell(vu^{-1})+\ell(u)=\ell(v)$, where $\ell(w)$ counts the pairs $i<j$ with $w(i)>w(j)$. Products are function composition with the right factor applied first. Bounds and their competitors range over the Wachs set.
