---
layout: post
title: "No formula without multiplication: the Presburger barrier, checked in Lean"
date: 2026-12-04 12:00:00 -0300
ref: presburger
tldr: "The last post left a question open: could a ranking function written with additions and comparisons, but no multiplication, prove Collatz? We proved in Lean that it cannot. Such a function is a finite union of rays, and the ghost of −1 climbs one of those rays two steps after it starts."
---

*Sixth post. The [fifth]({{ site.baseurl }}/2026/12/01/no-shortcut-nearby/) showed that no rule with a fixed radius
can prove Collatz, and ended with an open question: what about rules described by a short formula that uses
additions but no multiplication? This post answers it. They cannot work either.*

## Ranking functions

Here $$T(n) = n/2$$ if $$n$$ is even and $$T(n) = 3n+1$$ if $$n$$ is odd.

The standard way to prove that a process always stops is a **ranking function**. That is a function
$$f : \mathbb{N} \to \mathbb{N}$$ that goes down at every step:
$$f(T(n)) < f(n) \quad \text{for every } n \ge N.$$
A natural number cannot go down forever, so every orbit would have to leave the region $$n \ge N$$, and from there
a finite check finishes the job.

For Collatz such a function exists if and only if the conjecture is true. If every orbit reaches 1, the number of
steps it takes is a ranking function. So the question is not whether one exists. The question is **which kind of
formula** could describe it.

## Presburger arithmetic

Presburger arithmetic is arithmetic on the natural numbers with $$0$$, $$1$$, $$+$$ and $$=$$, but **without
multiplication**. It can still say a lot. "$$n$$ is even" is $$\exists k\; n = k + k$$, "$$n < m$$" is
$$\exists k\; n + k + 1 = m$$, and residues modulo any fixed number are expressible. A function like "if
$$n \equiv 3 \pmod 8$$ then $$f(n) = 5n + 7$$, otherwise $$f(n) = 2n$$" is definable. So is anything else that is
affine on each residue class.

Presburger proved in 1929 that this theory is decidable. The map $$T$$ itself is definable in it ($$3n+1$$ is
$$n+n+n+1$$). So for any given formula, "this defines a ranking function for $$T$$" is a Presburger sentence, and a
machine can check it. If such a formula existed, a computer search through formulas would find it and certify it.
That makes the class worth ruling out explicitly.

## The theorem

<span class="tag verified">verified in Lean</span> No function whose graph is definable in Presburger arithmetic,
even with parameters, satisfies $$f(T(n)) < f(n)$$ for every $$n \ge N$$, for any $$N$$
([`PresburgerBarrier.no_presburger_ranking`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/Presburger.lean)).

The proof has three steps.

**1. Semilinear sets.** <span class="tag lit">literature</span> Ginsburg and Spanier (1966) showed that the sets
definable in Presburger arithmetic are exactly the **semilinear** ones. These are finite unions of sets of the form
$$a + \mathbb{N} v_1 + \dots + \mathbb{N} v_r$$. This theorem is already in Mathlib
([`presburger.definable_iff_isSemilinearSet`](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/ModelTheory/Arithmetic/Presburger/Definability.lean),
by Dexin Zhang), and we use it as it is.

**2. Rays.** The graph of a function has one point above each $$x$$. A piece with two independent generators $$v$$
and $$w$$ would contain two different points with the same first coordinate: $$a + w_0\, v$$ and $$a + v_0\, w$$.
So every piece is a single point or a **ray** $$\{a + k v : k \in \mathbb{N}\}$$. Along a ray, the input grows
with $$k$$ and the value of $$f$$ never decreases.

**3. The ghost of −1.** $$-1$$ is a cycle of negative numbers: $$-1 \to -2 \to -1$$. Numbers just below a multiple
of a large power of two behave like it for a while. Let $$P$$ be a common multiple of the steps of all the rays, let
$$M$$ be large, and set $$x_0 = 2PM - 1$$. Then $$x_0$$ is odd, and
$$T(x_0) = 6PM - 2, \qquad T(T(x_0)) = 3PM - 1 = x_0 + PM.$$
Two steps later we are at $$x_0$$ plus a multiple of the step of the ray that contains $$x_0$$. That point is on
the **same ray**, further out, so $$f(T(T(x_0))) \ge f(x_0)$$. A ranking function needs
$$f(T(T(x_0))) < f(T(x_0)) < f(x_0)$$. Contradiction.

The Lean proof compiles with `lake build`, and `#print axioms` shows only the three standard axioms. To check that
the hypothesis is not empty by accident, we also checked that the graph of the identity is definable.

## What this does and does not say

The theorem rules out every ranking function that is "affine on residue classes", with any modulus, and anything
else that Presburger arithmetic can describe. It is the strong form of the barrier from the last post. A rule with a
bounded radius is one special case.

It does **not** rule out ranking functions that use multiplication. Something like the number of binary digits
combined with information about those digits is outside Presburger arithmetic.

It is **not** progress toward a proof. It is a barrier: it says which formulas cannot be the certificate.

## What is ours and what is not

- Ginsburg–Spanier and its formalization in Mathlib are not ours.
- The argument from semilinear sets to rays to the ghost of −1 is short. It is probably folklore, but we did not
  find it written down or formalized. If you know a reference, please tell us and we will credit it.
- The witness $$2PM - 1$$ is the classical forward 2-adic barrier: the ghost of $$-1$$ again.

## Also in this round

- <span class="tag verified">verified in Lean</span> Kurtz and Simon (2007) proved that "every orbit reaches 1" for
  affine maps of this kind is $$\Pi_2$$-complete. The [fourth post]({{ site.baseurl }}/2026/11/26/no-general-method/)
  had the "not r.e., not co-r.e." part. Now the full statement is in Lean
  ([`Conway.allReachOne_pi2Complete`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/KurtzSimonPi2.lean)),
  with the class $$\Pi_2$$ defined by us, because Mathlib does not have the arithmetic hierarchy.
- <span class="tag verified">verified in Lean, conditional</span> No cycles with one or two climbing runs, assuming a
  published lower bound of Laurent (2008) for $$|u_1 \log 2 - u_2 \log 3|$$ as an explicit hypothesis
  ([`Collatz/LaurentCycles.lean`](https://github.com/andresdambrosio/Collatz/blob/main/Collatz/LaurentCycles.lean)).
  The bound is much weaker than the one we used before (Rhin, 1987), but it has no threshold that we would need to check.
  We first cited it secondhand, from two papers that transcribe it with slightly different constants, and used the worse
  of the two. *Update (Dec 11):* we have since checked it against Laurent's paper (Corollaries 1 and 2, Table 1). Both
  transcriptions are correct, and our hypothesis is weaker than what Laurent proves.
- <span class="tag open">open</span> Cycles with three or more climbing runs. A numerical probe suggests that the
  inequality that killed the two-run case extends. That is what we work on next.

## References

- M. Presburger, "Über die Vollständigkeit eines gewissen Systems der Arithmetik ganzer Zahlen, in welchem die
  Addition als einzige Operation hervortritt", *Comptes Rendus du I congrès de Mathématiciens des Pays Slaves*,
  Warsaw (1929), 92–101.
- S. Ginsburg, E. H. Spanier, "Semigroups, Presburger formulas, and languages", *Pacific Journal of Mathematics* 16
  (1966), 285–296. [doi:10.2140/pjm.1966.16.285](https://doi.org/10.2140/pjm.1966.16.285)
- D. Zhang, `Mathlib.ModelTheory.Arithmetic.Presburger.Definability` (Mathlib, 2025).
  [source](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/ModelTheory/Arithmetic/Presburger/Definability.lean)
- S. A. Kurtz, J. Simon, "The undecidability of the generalized Collatz problem", *TAMC 2007*, LNCS 4484, 542–553.
  [doi:10.1007/978-3-540-72504-6_49](https://doi.org/10.1007/978-3-540-72504-6_49)
- M. Laurent, "Linear forms in two logarithms and interpolation determinants II", *Acta Arithmetica* 133 (2008),
  325–348. [doi:10.4064/aa133-4-3](https://doi.org/10.4064/aa133-4-3)
