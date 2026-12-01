---
layout: post
title: "Looking nearby is not enough: a Collatz barrier, checked in Lean"
date: 2026-12-01 12:00:00 -0300
ref: nearby
tldr: "A natural way to attack Collatz is to show that every number is a few steps away from a smaller one. Going forward this fails, and everyone knows why. We proved in Lean that it still fails when you may also walk backwards: some numbers have nothing smaller within R steps in any direction, for every R. The culprit is a 'ghost' that looks like −1 in base 2 and like 0 in base 3."
---

*Fifth post. The [second]({{ site.baseurl }}/2026/11/24/collatz-as-a-rewriting-game/) promised to explain why
every attempt in that direction stops where it does. The [fourth]({{ site.baseurl }}/2026/11/26/no-general-method/)
showed one thing a proof cannot be: a general method. This post is about a second one. A proof cannot only look
at what happens **near** each number.*

## The tempting strategy

Here $$T(n) = n/2$$ if $$n$$ is even and $$T(n) = 3n+1$$ if $$n$$ is odd.

To prove that every number reaches 1, it is enough to show that every $$n \ge 2$$ eventually reaches a **smaller**
number. Then induction does the rest
([`collatz_of_descent`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/Basic.lean)). Some cases are
easy.

<span class="tag verified">verified in Lean</span> An even number drops in one step, and a number of the form
$$4k+1$$ (with $$k \ge 1$$) drops in three: $$4k+1 \to 12k+4 \to 6k+2 \to 3k+1$$
([`even_descends`, `one_mod_four_descends`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/Basic.lean)).

So one is tempted to keep going: split by the last few binary digits, and show that each class drops within a
fixed number of steps. This never finishes.

<span class="tag lit">literature</span> A number that ends in $$K$$ ones in binary, $$n = 2^K m - 1$$, climbs for
$$2K$$ steps and arrives at $$3^K m - 1$$. This is a classical observation. Terras (1976) showed that the first $$k$$
parity choices depend only on $$n$$ modulo $$2^k$$ (see also Lagarias, 1985). So no fixed number of forward steps
works for every $$n$$.

## What if we may also walk backwards?

Draw the Collatz graph: an edge between $$z$$ and $$T(z)$$ for every $$z$$. Walking an edge backwards means going from
$$z$$ to $$2z$$, or to $$(z-1)/3$$ when that is an odd whole number. Now ask a weaker question: is every $$n \ge 2$$
**connected** to a smaller number by a short path that may go forwards and backwards?

That would also be enough for the conjecture. If the graph had a second component, or an orbit that escaped to
infinity, its smallest number would have no smaller neighbor. And sometimes going backwards is a huge shortcut.

<span class="tag heur">heuristic</span> Going forward, 31 needs 91 steps to drop below 31. With backward steps it
needs five:
$$31 \to 62 \to 124 \to 41 \to 82 \to 27.$$
Each arrow is an edge of the graph: $$T(62) = 31$$, $$T(124) = 62$$, $$T(41) = 124$$, $$T(82) = 41$$ and
$$T(27) = 82$$. In the same way, 2047 needs 94 forward steps and only 5 mixed ones.

So maybe a fixed radius $$R$$ works after all? Every $$n$$ would then have something smaller within $$R$$ steps.
**No.**

<span class="tag verified">verified in Lean</span> Take any $$R$$. If $$n$$ ends in at least $$R+1$$ ones in binary
and in at least $$R+1$$ zeros in base 3, then **every** number within $$R$$ steps of $$n$$, forwards or backwards,
is $$\ge n$$
([`Mixed.ball_ge`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/MixedPoint.lean)). Such $$n$$
exist, as large as you like (Chinese remainder theorem), so **no fixed radius works**
([`Mixed.no_bounded_descent`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/MixedPoint.lean)).

Here is the smallest example for $$R = 2$$. It is $$n = 135$$: in binary $$10000111$$, and in base 3 $$12000$$. Its
neighbors are $$406 = T(135)$$ and $$270$$, and the neighbors of those are $$203$$, $$812$$ and $$540$$. All of them
are bigger than 135. For $$R = 1$$ the smallest example is $$27$$, the number famous for its 111-step orbit.

<span class="tag heur">heuristic</span> For 27 we searched further by computer: even allowing backward steps, there is
nothing smaller than 27 within 40 steps.

## The ghost

Why these numbers? Look at two points that are not positive integers.

- $$-1$$: $$T(-1) = -2$$ and $$T(-2) = -1$$. It is a cycle of negative numbers. In binary, $$-1$$ is
  $$\ldots 1111$$, so a number ending in many ones is **2-adically close** to $$-1$$. It makes the same parity
  choices as $$-1$$ for many steps.
- $$0$$: $$T(0) = 0$$. A number ending in many zeros in base 3 is **3-adically close** to $$0$$. It gives the same
  answer as $$0$$ to "is this $$\equiv 1 \pmod 3$$?", which is the test for walking backwards with $$(z-1)/3$$.

Our $$n$$ is close to $$-1$$ in base 2 and close to $$0$$ in base 3 at the same time. Locally it is a "ghost" with
two faces, and the ghost has nothing smaller nearby.

The proof follows the ghost. A path of length $$k$$ from $$n$$ to $$z$$ is an affine map $$g$$, with $$z = g(n)$$.
Instead of $$z$$ we follow two numbers: $$u = g(-1)$$, which decides the parities, and $$b = g(0)$$, which decides
the tests mod 3. They are fractions, with powers of 3 and of 2 in the denominators. Since $$g$$ is affine,
$$z = (b - u)\,n + b$$. So it is enough to show $$u \le -1$$ and $$b \ge 0$$, because then $$z \ge n$$.

The difficult part was finding a condition that survives every kind of step. It is: $$u \le -1$$, and
$$b + 1 \ge (3/2)^e$$ when the denominator of $$b$$ is $$2^e$$. That condition alone is not preserved. What is preserved
is "the whole forward orbit of $$(u, b)$$ satisfies it". Writing the Lean version also caught a gap in our own paper
proof of an auxiliary lemma. The lemma was true, and the fix uses the same forward-orbit trick.

## The same lesson, again

This is one more barrier found in our [lab](https://github.com/andresdambrosio/Collatz/blob/main/Ideas/LAB.md),
and all of them have the same shape.

- <span class="tag lit">literature</span> **Sign.** Descent certificates built from a fixed number of final binary digits
  cannot tell the positive integers from the negative cycles $$-1$$, $$-5$$, $$-17$$ and from points near them,
  at every depth (rStation, collatz_32).
- <span class="tag heur">heuristic</span> **Two bases.** Reading the final digits in base 2 and in base 3 together
  does not help: $$-1$$ is $$\ldots 1111$$ in binary and $$\ldots 2222$$ in base 3, and the numbers $$6^K m - 1$$
  look still in both bases while they grow.
- <span class="tag verified">verified in Lean</span> **Radius.** Rules that look only at a bounded neighborhood in
  the graph cannot tell $$n$$ from the ghost (this post).

In every case, the method sees **local** data (final digits, residues, short paths), and locally a positive number can
look exactly like a negative or zero point that never descends. What separates the positive integers is their
**size along the whole orbit**.

## What is ours and what is not

- The forward version, with the numbers $$2^K - 1$$, is classical.
- We did not find the version with backward steps and the mixed point in the literature. Our search was short and
  turned up only forward, 2-adic barriers. If you know a reference, please tell us and we will credit it.
- The Lean proof compiles with `lake build`, and `#print axioms` shows only the three standard axioms.

## What this does and does not say

It is **not** progress toward the conjecture. It is a barrier. Any rule of the form "these residue classes, these
paths of length at most $$R$$" has a fixed radius, so it fails. A proof has to use paths of **unbounded** length.

<span class="tag open">open</span> We only proved this for rules with a bounded radius. A rule could be described
by a short formula (for instance in Presburger arithmetic, with additions and comparisons) and still allow paths of
any length. Whether such rules can work is still open.

## References

- R. Terras, "A stopping time problem on the positive integers", *Acta Arithmetica* 30 (1976), 241–252.
  [doi:10.4064/aa-30-3-241-252](https://doi.org/10.4064/aa-30-3-241-252)
- J. C. Lagarias, "The 3x+1 problem and its generalizations", *American Mathematical Monthly* 92 (1985), 3–23.
  [doi:10.2307/2322189](https://doi.org/10.2307/2322189)
- rStation, "Drift certificates for Collatz residue avoidance: an entropy characterization and a sign barrier"
  (collatz_32, 2026), a preprint written and reviewed by AI agents.
  [rstation.ai/problems/collatz/papers/32](https://rstation.ai/problems/collatz/papers/32)
