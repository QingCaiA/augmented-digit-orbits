# Proof guide and correspondence with Lean

All variables are natural numbers unless otherwise specified. Superscripts on functions denote iteration. The statements are printed in [the audit](verification/lean.txt). Names in this note are under `Orbit.Rule` unless prefixed by `Orbit.`.

## 1. The invariant

[`Orbit.Rule` and `S`](Orbit/Basic.lean#L11) encode a base $b\ge2$ and digit weights $f$ with $f(0)=0$, $f(1)=1$ and $H=f(b-1)>0$. The recursion `S_eq` removes the units digit by Euclidean division. Thus $S(0)=0$ and $S(x)$ is the sum of the digit weights. The [augmented map](Orbit/Defs.lean#L10) is $F(x)=c+S(x)$, where $c\ge0$ is added once per iterate. In the power case every positive input stays positive by `S_pos` and `Orbit.power_pos`. For general weights we work on the nonnegative integers, with $F(0)=c$.

Let $g$ be the greatest positive integer dividing $b-1$ and every difference $f(a)-a$ for $0\le a<b$. Lean expresses this by [`Modulus`](Orbit/Defs.lean#L13) and [`invariant_iff`](Orbit/Spectrum.lean#L20) so that negative differences cause no natural subtraction. In fact $S(n)\equiv n\pmod d$ for every $n$ iff $b\equiv1\pmod d$ and each digit has its own residue. Necessity uses $n=b$ and the one-digit inputs. Sufficiency follows by stripping digits. [`modulus_exists`](Orbit/Spectrum.lean#L95) proves existence, using the next step with $m=H$, since any invariant modulus divides $H$. The basic obstruction is [`iter_mod`](Orbit/Defs.lean#L24),

$$F^k(n)\equiv n+kc\pmod g.$$

## 2. Exact weights on progressions

Fix $m>0$. The set $P$ of weights $S(x)$ with $m\mid x$ is closed under addition. Concatenate two witnesses with enough space to avoid a carry, using [`split`](Orbit/Basic.lean#L47).

Here is the key point for arbitrary $m$, which can share factors with $b$. By repetition of powers choose $i\ge0$ and $h>0$ with $b^{i+h}\equiv b^i\pmod m$. Starting with $n$, append $k$ blocks by the operation $x\mapsto b^hx+1$, then append $i$ zero digits. The resulting integer has residue $(n+k)b^i$ and weight $S(n)+k$. In particular,

$$m\mid n+k\quad\Longrightarrow\quad S(n)+k\in P.$$

Taking $n=0,k=m$ gives $m\in P$. Every divisor common to $P$ therefore divides $m$ and, on choosing $n+k$ divisible by $m$, preserves the residue of every $n$ under $S$. Conversely any invariant modulus dividing $m$ divides every member of $P$. This is [`repeat_power` through `block_tail`](Orbit/Spectrum.lean#L36).

The elementary [`Orbit.additive_tail`](Orbit/Tail.lean#L8) uses the least positive difference $d$ between two members $a,a+d$ of an additive submonoid. Division with remainder shows $d$ divides every member. Large multiples of $d$ are obtained by replacing some summands $a$ by $a+d$. Thus $P$ eventually contains all multiples of its gcd. Prefix such blocks to $r$ and vary the gap to get [`progression`](Orbit/Spectrum.lean#L101). For each $r$ there is a threshold $T$ such that for $v\ge T$,

$$\big(\forall B\ \exists n>B,\quad n\equiv r\pmod m,\quad S(n)=v\big)
\quad\Longleftrightarrow\quad v\equiv r\pmod{\gcd(g,m)}.$$

The threshold concerns the **weight**. We make no claim about small weights in this statement.

## 3. Two or more iterations

Every target $u>c$ has arbitrarily large one-step predecessors. Use $u-c$ digits equal to one, then shift the expansion. Repeat to get arbitrarily large predecessors of any positive depth ([`ancestors`](Orbit/Preimage.lean#L25)). For $k\ge2$, choose a sufficiently large $(k-1)$-step predecessor $y$ of $u$. The congruence below forces $y-c$ to be an allowed weight on the desired progression by `iter_mod`. Step 2 now gives [`iterated_progression`](Orbit/Preimage.lean#L36),

$$\big(\forall B\ \exists n>B,\quad n\equiv r\pmod m,\quad F^k(n)=u\big)
\quad\Longleftrightarrow\quad u\equiv r+kc\pmod{\gcd(g,m)}.$$

This replaces the single-step weight threshold by the requirement $u>c$.

## 4. Removing the least offset

Fix a table $t$ with $t(v)>c$ and $t(v)\equiv v\pmod g$ for $0\le v<g$. For any finite set $A$ of offsets, a phase $o$ and $k\ge |A|+1$, [`finite_routing`](Orbit/Routing.lean#L68) gives arbitrarily large $n$ with

$$F^k(n+i)=t((o+i)\bmod g)\qquad(i\in A).$$

This assigns one value per residue class. It does not prescribe distinct values for offsets in the same class.

The empty set is immediate. For a singleton use `ancestors`. Otherwise let $a=\min A$. Reserve $s$ trailing maximal digits at offset $a$ and choose a high prefix of weight $v$. With $S(z)=v$ and $n=zb^{s+1}+b^s-1-a$, the first iterate is given by [`carry`](Orbit/Routing.lean#L17),

$$F(n+a)=v+c+Hs,\qquad F(n+i)=v+c+1+S(i-a-1)\quad(i>a).$$

Take $s$ large enough for all low blocks to fit. Only the first expression depends on $s$. Apply induction at time $k-1$ to the set of values $d_i=c+1+S(i-a-1)$, choosing phase $q$ with $q+c\equiv o+a\pmod g$. This fixes $v$. Because $q+d_i\equiv o+i\pmod g$, every remaining offset gets the correct target. At least one remains, so `phase_of_hit` forces $v+(k-1)c\equiv q\pmod g$.

For the least offset we need a $(k-1)$-step predecessor in the progression $v+c+Hs$. Its phase is compatible by the last congruence. Since $k-1\ge2$, step 3 makes $s$ as large as needed, including for the requested lower bound on $n$. This completes the induction.

## 5. Prescribing the translation modulo m

For $A\ne\varnothing$ and $k\ge |A|+2$, [`routing_progression`](Orbit/Routing.lean#L123) proves the same simultaneous identities with arbitrarily large $n\equiv r\pmod m$ **if and only if**

$$o\equiv r+kc\pmod{\gcd(g,m)}.$$

One offset proves necessity. For sufficiency keep $r+i$ in a low block and put the same high prefix $z$ on each. Apply step 4 to the set of $F(r+i)$ at time $k-1$, with phase $q$ satisfying $q+c+r\equiv o\pmod g$. The translating weight $w$ can be taken arbitrarily large. Step 1 forces $w+(k-1)c\equiv q\pmod g$, so $w\equiv0\pmod{\gcd(g,m)}$. Step 2 provides an arbitrarily large $z$ divisible by $m$ with $S(z)=w$. This gives the desired translation $zb^\ell+r$ for a sufficiently wide low block.

## 6. Basins and the role of c

Let $u>0$ be periodic and $d=\gcd(g,c)$. [`basin_residue`](Orbit/Phase.lean#L10) forces any input reaching $u$ to be congruent to $u$ modulo $d$. Conversely, each residue $v\bmod g$ congruent to $u\bmod d$ occurs along the cycle. Indeed, solve $u+jc\equiv v\pmod g$ and use step 1. A cycle point of this residue can be shifted by a power of $b$ to exceed $c$ while keeping its next image and residue. The argument also works for zero weights on some positive digits. See [`phase_target`](Orbit/Phase.lean#L61).

Fill compatible entries of $t$ with those targets and other entries with arbitrary permitted values. Step 5 now gives the following exact results.

| Result | Checked declaration | Scope |
|---|---|---|
| Arbitrarily large $n\equiv r\pmod m$ with every $n+i$ reaching $u$ exist iff some $s\equiv r\pmod m$ satisfies $s+i\equiv u\pmod d$ for each $i\in A$ | [`basin_progression`](Orbit/Phase.lean#L108) | $m>0$, any finite $A$ |
| Without a restriction on $n$, the condition is that all offsets agree modulo $d$ | [`phase_pattern`](Orbit/Phase.lean#L152) | Includes empty $A$ |
| Arbitrarily long consecutive runs arbitrarily far out exist iff $d=1$ | [`phase_criterion`](Orbit/Phase.lean#L175) | One given positive periodic $u$ |
| If $d\ne1$, consecutive inputs cannot both reach the same point | [`no_adjacent`](Orbit/Phase.lean#L19) | Any target and possibly different times |

## 7. Power and square applications

For $f(a)=a^e$, $e\ge2$, [`Orbit.power_prime`](Orbit/Powers.lean#L53) identifies the primes dividing $g$. Necessarily $p\mid b-1$, hence every residue modulo $p$ has a digit representative. The condition $a^e\equiv a\pmod p$ on all digits is equivalent to $x^{e-1}=1$ on all units modulo $p$. A generator of the cyclic group of order $p-1$ gives exactly $p-1\mid e-1$. Applying step 6 proves [`Orbit.power_target`](Orbit/Powers.lean#L66).

To pass to **all** positive periodic targets, [`periodic_exists`](Orbit/Periodic.lean#L11) bounds the orbit of 1 using the largest digit weight and finds a repetition. Positive digit weights keep this orbit positive. The all-cycles theorem [`Orbit.power_classification`](Orbit/Powers.lean#L84) uses only a positive start in its statement. The proof can discard an initial segment of a longer interval to meet any requested lower bound.

For odd bases and squares, [`Orbit.square_modulus`](Orbit/Square.lean#L22) gives $g=2$. Thus odd $c$ gives [`Orbit.conjecture_3_3`](Orbit/Happy.lean#L14). The relevant source quantifiers are $b>2,c>0$ both odd, $u>0$ with a positive return time, arbitrary length $L$, positive start $n$, and for each $0\le i<L$ a nonnegative hit time. [`Orbit.square_adjacent_ne`](Orbit/Square.lean#L36) explains why imposing a common hit time at one point would change the question.

Finally take any $u>c$ and choose $w>c$ with $F(w)=u$. Odd $c$ puts these two targets in opposite parities. Use them in step 5 with phase $r+kc$. The exact two-time formula in [`Orbit.alternating_visits`](Orbit/Happy.lean#L30) follows from the forced parity at each iterate. The hypothesis $u>c$ holds on every positive square cycle by [`cycle_above`](Orbit/Phase.lean#L28) and [`Orbit.square_pos`](Orbit/Square.lean#L16).

Neither the displayed time bounds nor the size of a translating integer are claimed to be optimal. All results are existential. No claim concerns a first hitting time.
