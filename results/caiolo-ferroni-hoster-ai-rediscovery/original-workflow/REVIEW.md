# Review of issue #111: the dual Chow counterexample

The November 20 probe already knew how to count the effect of coalescing hyperplanes and test the resulting **dual** polynomials. What it lacked was a matroid for which the test failed. The record identifies that matroid precisely; it dates the announcement much better than the discovery.

The Caiolo–Ferroni–Hoster paper states the dual conjecture; the Bérczi–Coron–Eur–Li paper gives ordinary Chow counterexamples, not a disproof of the dual conjecture. In citations, `hash/file` abbreviates `hash/research/caiolo-ferroni-hoster/file`. `issue-111.json` occupies one physical line, so citations to it also identify the body or zero-based comment index.

## 1. What the November 20 probe computed

**Projective family.** For the published rank-seven $\mathcal C(q,N)$ of Bérczi–Coron–Eur–Li (Proposition 4.16), `alpha(d,b,ranks)` counts flags in a subspace lattice times a Boolean lattice: choose the last flat by a Gaussian binomial times an ordinary binomial, then recurse below it. The crucial part is already a *coalescence correction* (`b97dcae8/probe.py:12-38`, unchanged in `8945ed08/probe.py:12-38`):

```python
    c = q**6 * comb(n,4)
    flags = {}
    for mask in range(64):
        ranks = tuple(i+1 for i in range(6) if mask >> i & 1)
        value = alpha(6,n,ranks)
        if mask >> 5 & 1:
            value += c * (alpha(3,4,ranks[:-1]) - alpha(3,4,ranks))
```

Of the 64 subsets of proper ranks 1 through 6, only those containing rank 6 need a correction: add the chains ending at the new hyperplane, subtract those ending at the old hyperplanes in its block, and multiply by the number of blocks. The next routine transforms flag counts $\alpha$ to flag $h$-numbers $\beta$ by inclusion-exclusion. It skips consecutive ranks with `if stable & (stable << 1):` and accumulates `gamma[stable.bit_count()] += beta(full ^ stable)`. This is Caiolo–Ferroni–Hoster Theorem 4.9, with stable subsets of $[r-2]$ for $H^*$ and $[r-1]$ for the dual right augmented $F^*$; the transform takes `rank` as an argument, unlike the projective construction (`b97dcae8/probe.py:41-62`; `d5735686/README.md:30-58`).

The actual main loop was (`b97dcae8/probe.py:106-116`; `8945ed08/probe.py:140-148`):

```python
    for q in (2,3,5,7,11,23,101):
        for n in sorted({4,q**3}):
            f=projective_flags(q,n)
            for aug in (False,True):
                g=gamma_coefficients(f,7,aug)
```

It forms the polynomial in the **gamma** coefficients and calls `p.count_roots(-sp.oo,sp.oo)`, not a numerical root finder on the original Chow polynomial. The README reports exact rational Sturm counts: three real roots for all 28 cubics (seven field sizes, two $N$'s, two invariants); positive coefficients make all three negative (`d5735686/README.md:124-128`).

**Affine family and direct sums.** `affine_flags` implements Bérczi–Coron–Eur–Li Corollary 4.11 for the rank-four affine $M_q$, with `m = q*q+q+1 if packing else (q*q+1)//2`; the optional packing setting is not a recorded sweep. A separate routine multiplies factor flag counts along weakly increasing component ranks. The README reports testing the **rank-seven truncation** of $M_q\oplus M_q\oplus U_{1,1}$, not a rank-five affine example, at $q=3,47,97,1009$. Both cubics had three negative roots in all four cases. It also reports rational isolation giving alternating gamma-root order for those four and for the projective examples at $q=2,3,5,23,101$. The helpers are present; neither committed main loop drives the truncated-product or root-order experiments (`b97dcae8/probe.py:65-116`; `8945ed08/probe.py:109-148`; `d5735686/README.md:53-58,130-134`).

**What the second version added.** The first README derived a different possible obstruction: for $u_m=(-1)^r Z_P(-m)$, a strict $u_{m+1}^2<u_m u_{m+2}$ would eventually break log-concavity in direct powers. The second probe certified the *opposite* sign for the entire specified affine family: shifting $q=Q+3,\ m=M+1$ in the defect gives 133 strictly positive rational coefficients, including the constant. This rules out that route for all admissible odd prime powers $q\ge3$ and integers $m\ge1$, not dual counterexamples in general. It was a symbolic certificate, not a bigger field-size sweep; the owner then parked the approach (`d5735686/README.md:79-85,92-120`; `6509468e/README.md:122-146`; `8945ed08/probe.py:79-106,136-148`; `issue-111.json:1`, comments[0-1]).

## 2. What changed, and what the clock measures

**New family and rank, not a new invariant.** In the November 24 proof, $K=\mathbb F_{q^4}$ and the geometry is on $K\oplus K$ (dimension eight over $\mathbb F_q$). Adjoin one free point $p_a$ per $a\in K$ and truncate to rank five. Use **all** graph spaces of $t\mapsto ut+vt^q+wt^{q^2}+at^{q^3}$: $q^{12}$ maps in each fixed-$a$ Gabidulin coset, $m=q^4$ cosets, $b=q^{16}$ blocks. Each new hyperplane consists of a graph's projective points and its coset's auxiliary point. Within a coset, distinct graphs meet in dimension at most two and the blocks share one auxiliary point; across cosets, the dimension is at most three and the blocks share no auxiliary point. Thus no independent four-set lies in two blocks. That is why these multiplicities describe an actual simple matroid, not just numbers that make a discriminant negative; the proof also checks independent-set augmentation directly (`e655a8c7/COUNTEREXAMPLE.md:9-27`).

The flag updates can be compared term for term. Write $A$ for the old `alpha`. For $4\in S$, the new hyperplane table amounts to $A(8,m;S)+b[A(4,1;S\setminus\{4\})-A(4,1;S)]$; otherwise use $A(8,m;S)$ alone. Each block replaces one old geometric four-space and ${4\brack3}_q$ old three-space-plus-point hyperplanes. Compare the quoted November 20 update: last proper rank 6 becomes 4, ambient dimension 6 becomes 8, block type $(3,4)$ becomes $(4,1)$, and the block count changes. The counting principle and gamma transform survive intact. Changing just `q` or passing `5` in place of `7` would **not** make those new flags (`e655a8c7/COUNTEREXAMPLE.md:31-36,45-59`; `bbc9de7d/verify_counterexample.py:32-38,61-78`).

**New code is a replay, not a search.** The verifier fixes `R = (1, 2, 3, 4)` and `m=q**4; b=q**16`. At this rank both gammas are quadratics: it computes `D=g[1]**2-4*g[0]*g[2]`. Both discriminants are negative at $q=17$; that one witness suffices. Substituting $z=x/(1+x)^2$ and checking $x=-1$ gives no real zero of $H^*$ and only the simple zero $-1$ of $F^*$. The result holds for every prime power $q\ge17$: each $-D(17+s)$ has degree 43 and all 44 coefficients positive. A second, integer incidence recursion at 17 uses Caiolo–Ferroni–Hoster Propositions 4.6-4.7 and no flag $h$-numbers. It checks the expanded polynomials by another route, **given the same block geometry**; it is not evidence of two independent discoverers (`bbc9de7d/verify_counterexample.py:10-20,46-55,79-99,113-140`; `e655a8c7/COUNTEREXAMPLE.md:63-101`).

**Chronology.** On November 20 the issue opened at 19:57:02Z; the first README/probe author dates convert to 19:59:57/58Z, just before the 20:00:00Z report. The revised pair dates to 20:00:44/45Z, just before the 20:00:46Z parking notice. On November 24 a stale *reservation* was released at 03:13:27Z. The new scope was posted at **04:41:00Z**; the proof commit is author-dated **04:44:43Z**, the verifier **04:45:12Z**, and the resolution comment **04:45:22Z**. That is **4 minutes 22 seconds between posts**, with the complete proof already in the first of the two commits (`commit-log.txt:2-7`; `issue-111.json:1`, `createdAt` and comments[0-4]).

The claim calls itself an "independent continuation" at `2026-11-23 22:40 CST` (04:40Z, one minute before posting). It already names Bérczi–Coron–Eur–Li Proposition 4.13 and exact flag updates, but does **not** name rank five, all cosets, or 17. The proof says `Status (2026-11-23)`, says the independent calculations agree, refers to prior issue work and a companion verifier, and dates a literature check to November 23. At 04:45Z it was still 22:45 on the 23rd in CST. The November 20 author dates use `-06:00`, the two solution dates use `Z`, and the November 28 docs commit is back at `-06:00`, all under Cinna Davis. These are author-date offsets, not evidence of a change of person or location (`issue-111.json:1`, comments[3-4]; `e655a8c7/COUNTEREXAMPLE.md:3-9,103-114`; `commit-log.txt:1-7`).

**Inference:** Four minutes is consistent with drafting or posting a prepared result using the existing machinery. The first proof already has the augmentation argument, exact triples and both all-$q\ge17$ certificates; the verifier arrives 29 seconds later with the expected values built in. That looks like a finished calculation being reported, not a trace of how the parameters were found. Earlier local work, a separate or parallel session, and rapid work after the claim are all compatible with the artifacts. Neither the date change nor the short interval proves that the winning choice was known before 04:41Z (`e655a8c7/COUNTEREXAMPLE.md:25-27,78-101`; `bbc9de7d/verify_counterexample.py:10-20`; `commit-log.txt:2-3`).

## 3. What required a choice, and whose choice it was

The public **direction** is identifiable. The opening brief already names both papers, targets the dual rather than ordinary conjecture, and asks for a structural argument starting with published flag counts. The owner parked the failed amplification strategy; the next research claim explicitly chose *arbitrary-rank hyperplane coalescence*. The decisive choice visible in the **result**, not in the claim, is to use the full rank-five coset packing rather than run the published rank-seven family at more $q$'s. Proving a whole tail of field sizes and writing a second recursion were verification choices, not prerequisites to finding one counterexample (`issue-111.json:1`, body and comments[0-4]; `e655a8c7/COUNTEREXAMPLE.md:7-23,99-106`).

**Inference from the two papers' cited ingredients:** An agent could combine the Caiolo–Ferroni–Hoster stable-set formula with the Bérczi–Coron–Eur–Li coalescence and rank-metric construction (Propositions 3.11, 4.13 and Section 4.2) without inventing either. Rank five is a reasoned first try: below it the nonnegative $H^*$ gamma polynomial has degree at most one; at five a single quadratic discriminant can detect failure. Neither formula selects the winning packing or tells you in advance that 17 will work. An agent could propose those choices and test them, or an operator could supply them in a prompt. The shared issue login and commit author settle neither attribution (`d5735686/README.md:14-20,39-54`; `e655a8c7/COUNTEREXAMPLE.md:9-23,63-78,105-106`; `issue-111.json:1`, comments[0-5]; `commit-log.txt:2-7`).

## 4. What a skeptic cannot reconstruct

There are no prompts, model IDs or versions, agent/session transcripts, worker assignments, or human edits showing **who first supplied the parameters**. There are no search drivers or time-stamped run logs for the decisive exploration: no ranks, code dimensions, numbers of cosets/blocks or field sizes tried and rejected, no first negative discriminant event, no outcome of the claim's proposed direct-sum tests beyond log-concavity. There are no start times, runtimes, compute budgets or record of concurrent trials. The early README's isolation runs and the later literature check are *reported*; the final verifier fixes the successful input and can check it, but cannot recover the search path or establish that 17 was the first field size tried (`d5735686/README.md:124-134`; `issue-111.json:1`, comments[3-4]; `bbc9de7d/verify_counterexample.py:10-20,46-49,81-99,145-148`; `e655a8c7/COUNTEREXAMPLE.md:103-114`).

The 07:33Z follow-up reports an internal audit and merge, explicitly not refereeing or Lean verification. A November 26 commenter credits a separate "earlier full-block scan" in a follow-up about interlacing; that comment neither dates the scan before the disproof nor shows that Davis saw it. Neither is a substitute for a discovery log (`issue-111.json:1`, comments[5-6]).

## 5. Overall judgment (inference)

Given the two papers and the November 20 probe, this was a clever but bounded construction problem, not a new theory of dual Chow polynomials. The hard part was choosing enough compatible blocks in rank five to flip the sign; once those blocks were specified, testing them was routine exact algebra. It was more than a one-line rerun, but the record does not demonstrate an unaided four-minute discovery by either a person or an agent.
