# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The printed floor conjecture for point set reflexivity

## Original statement

    The printed conjecture asserts $\rho(n)=\lfloor n/4\rfloor$ for all $n\ge 3$. The six-point case refutes it.

## Source or original work

    Arkin and coauthors print this equality in Conjecture 3.4. Their own Lemma 3.2 contradicts it at six points. Ackerman, Aichholzer and Keszegh explicitly revise it. The Lean target retains the printed assertion for disproof.

## Definitions and assumptions

    Let $S$ consist of $n\ge 3$ distinct points of the real plane with no three collinear. A polygonalization is a simple closed polygon visiting each point exactly once and no others as vertices. A reflex vertex has interior angle greater than $\pi$. Let $\rho(S)$ minimize the number of reflex vertices over these polygons and $\rho(n)$ maximize this minimum over all such sets.
