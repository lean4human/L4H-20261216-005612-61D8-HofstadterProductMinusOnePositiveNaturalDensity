# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does Hofstadter’s product minus one sequence have positive natural density?

## Original statement

    Start with the natural numbers $2$ and $3$. In each round keep every value already obtained and adjoin $ab-1$ for every pair of distinct values $a,b$ already obtained. Let $A$ be the set of values obtained in any round. Does $A$ have positive natural density? That is, does there exist a real number $d>0$ such that
    $$
    \lim_{n\to\infty}\frac{\lvert A\cap\{0,1,\ldots,n-1\}\rvert}{n}=d
    $$
    as $n$ runs through the positive integers?

## Source or original work

    Douglas Hofstadter, as reported by Paul Erdős in Problems and results on combinatorial number theory III, Number Theory Day, Lecture Notes in Mathematics 626, Springer, 1977, pp. 43–72, printed p. 71. Erdős Problem 424 and OEIS A005244.

## Definitions and assumptions

    The initial values are exactly $2$ and $3$, and every product uses $a\ne b$. Each generated value is counted once. The prefix consists of all natural numbers $m<n$.
