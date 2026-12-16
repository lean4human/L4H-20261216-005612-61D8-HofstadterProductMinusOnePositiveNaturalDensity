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

## Source attribution

Authors: Douglas Hofstadter

Location: Paul Erdős, Problems and results on combinatorial number theory III, Springer, 1977, printed p. 71 (PDF page 29), paragraph beginning “Another of his problems.”

Douglas Hofstadter posed the question, and Paul Erdős recorded it in 1977. Samuel Korsky proved positive lower density and introduced the interval coding idea. Dominik Opwis’s manuscript gives the counting asymptotic and credits Claude agents with developing the argument, writing the manuscript and formalizing it under his direction. Palomar registers the Lean proof with Dominik Opwis as author. The limit is two thirds, which answers the existence and positivity question.

Previous manuscript commit: `9cc5bd0c5d45c7938160e72516ce8725f92a816a`

## 中文题名

霍夫施塔特乘积减一数列是否具有正自然密度？

## 中文题面

从自然数 $2$ 和 $3$ 开始。每一轮保留此前得到的所有数，并对其中每对不同的数 $a,b$ 加入 $ab-1$。记 $A$ 为所有轮次得到的数所组成的集合。$A$ 是否具有正自然密度？也就是说，当 $n$ 取遍正整数时，是否存在实数 $d>0$ 满足以下极限等式？
$$
\lim_{n\to\infty}\frac{\lvert A\cap\{0,1,\ldots,n-1\}\rvert}{n}=d
$$

## 中文假设

初值恰为 $2$ 和 $3$，每次取积均要求 $a\ne b$。每个生成值只计一次。前缀包含全部满足 $m<n$ 的自然数。

## 中文来源说明

道格拉斯·霍夫施塔特提出，保罗·埃尔德什记载于《Problems and results on combinatorial number theory III》，收录于《Number Theory Day》，Lecture Notes in Mathematics 第 626 卷，Springer，1977 年，第 43–72 页，原书第 71 页。对应 Erdős 问题 424 和 OEIS A005244。
