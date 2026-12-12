# Consecutive attraction for augmented digit sums

**A prime criterion, a finite-set theorem and prescribed times in Lean 4**

[中文说明](RESULTS.zh-CN.md) · [Proof and statement guide](PROOF.md) · [Prior work and search limits](PRIORITY.md) · [Verification transcript](verification/lean.txt)

For $b\ge2$, $e\ge2$, $c\ge0$, write $x=\sum_i a_i b^i$ and iterate

$$F(x)=c+\sum_i a_i^e.$$

A positive integer is attracted to a positive periodic point $u$ if some iterate, possibly the zeroth, equals $u$. The time may vary with the input.

## Classification

**Every cycle basin contains arbitrarily long intervals of consecutive positive integers if and only if there is no prime $p$ satisfying all three conditions**

$$p\mid b-1,\qquad p\mid c,\qquad p-1\mid e-1.$$

See [`Orbit.power_classification`](Orbit/Powers.lean#L84). The same test works for each individual periodic target, even when the starting point must exceed an arbitrary bound. See [`Orbit.power_target`](Orbit/Powers.lean#L66). [`periodic_exists`](Orbit/Periodic.lean#L11) supplies a positive periodic point, so the universal quantifier is substantive.

This answers [Task 3 in the Principia write-up for MathDB 328940](https://github.com/PrincipiaMathOrg/math-solutions/blob/34b8b155d7db464ad7306f70b16d3af9cee34501/site-backup/mathdb-328940/mathdb-328940-solution.tex#L210-L218), which asks for the classification for $e\ge3$. Its text is dated 28 September 2026, with a GitHub archive commit dated 27 October 2026. The 2014 conjecture concerned squares. **The square case has an earlier written solution** in that same document. This repository includes an independent Lean proof of the square conjecture and a strengthening. See the [priority assessment](PRIORITY.md) for the distinction between the dates, the proof methods and the formalizations. No claim of global priority is made.

## Two consecutive times suffice for odd squares

Take odd $b>2$, odd $c>0$, $e=2$, **any** $u>c$, and a nonempty finite set $A$ of nonnegative offsets. Fix $m\ge1$, $r\ge0$, and a time $k\ge |A|+2$. There are arbitrarily large translations $n\equiv r\pmod m$ with $n\equiv r\pmod2$ such that, simultaneously for $i\in A$ and $j\in\{0,1\}$,

$$F^{k+j}(n+i)=u\quad\Longleftrightarrow\quad r+i+k+j\equiv u\pmod 2.$$

Thus the two parities visit $u$ at alternating times. This concerns visits, with no minimality condition on the time. The choice of $n$ may depend on $k$. See [`alternating_visits`](Orbit/Happy.lean#L30) and the [equal-time obstruction](Orbit/Square.lean#L36). The original [Conjecture 3.3 of arXiv v2](https://arxiv.org/pdf/1410.0297v2#page=7) has its [own declaration](Orbit/Happy.lean#L14).

## General digit weights

Replace $a^e$ by any nonnegative integer weight $f(a)$ with $f(0)=0$, $f(1)=1$, $f(b-1)>0$. Define $g$ to be the greatest positive modulus dividing $b-1$ for which $f(a)\equiv a\pmod g$ for all digits.

* [Finite patterns](Orbit/Phase.lean#L152) occur arbitrarily far out in the basin of a given positive periodic point exactly when all offsets are congruent modulo $\gcd(g,c)$. The [progression version](Orbit/Phase.lean#L108) allows a prescribed residue class for the translation.
* [Simultaneous targets](Orbit/Routing.lean#L68) can be prescribed separately for each residue modulo $g$ at any chosen time $k\ge |A|+1$. An [exact compatibility test](Orbit/Routing.lean#L123) applies with a progression constraint at $k\ge |A|+2$. Each class gets one target strictly above $c$. The bounds are sufficient. Optimality is open here.

## Reproduce

Use Lean 4.19.0 via the pinned [toolchain](lean-toolchain), Git and Python 3. The [Lake manifest](lake-manifest.json) fixes mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b` and pins the transitive packages. From the repository root run

```sh
lake exe cache get
lake build Orbit
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true --run Replay.lean
lake env python verify.py
```

Use `python3` if that is your Python 3 executable. The cache command is optional when the dependencies are already built. The final command builds the proof files again in a fresh directory, prints statements and axiom dependencies, then replays the project in a fresh kernel environment containing just the external dependencies. No Python packages are required.

[Verification details](verification/README.md) cover the exact checks, the trusted dependencies and the limits of the audit. All project mathematics is proved in the Lean sources. The proofs were developed with AI assistance. The research note has not undergone independent journal peer review.
