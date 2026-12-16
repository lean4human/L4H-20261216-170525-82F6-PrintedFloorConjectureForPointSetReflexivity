# The printed floor conjecture for point set reflexivity

## Original statement

The printed conjecture asserts $\rho(n)=\lfloor n/4\rfloor$ for all $n\ge 3$. The six-point case refutes it.

## Source or original work

Arkin and coauthors print this equality in Conjecture 3.4. Their own Lemma 3.2 contradicts it at six points. Ackerman, Aichholzer and Keszegh explicitly revise it. The Lean target retains the printed assertion for disproof.

## Definitions and assumptions

Let $S$ consist of $n\ge 3$ distinct points of the real plane with no three collinear. A polygonalization is a simple closed polygon visiting each point exactly once and no others as vertices. A reflex vertex has interior angle greater than $\pi$. Let $\rho(S)$ minimize the number of reflex vertices over these polygons and $\rho(n)$ maximize this minimum over all such sets.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Reflexivity of Point Sets

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000066

File SHA-256: 1f227b08df7a57963e4fce5ecbbe7fa6c7e090c15fa7e0a58d38db366c5a4aa8

Problem 66, Partial and Related Results, printed equality

and conjecture that $\rho(n) = \lfloor n/4 \rfloor$.
