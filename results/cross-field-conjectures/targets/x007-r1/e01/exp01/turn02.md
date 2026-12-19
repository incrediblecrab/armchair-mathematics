REPORT:
**No counterexample exists in the stated regular regime.** The exact computation leaves no machine pair above \(\max\{\lambda_2,\lambda_{\mathrm{alt}}\}\). Together with the paper’s lower bound, this gives \(\lambda_4=\max\{\lambda_2,\lambda_{\mathrm{alt}}\}\).

Normalize \(P=0\), \(R=1\), and write \(T=1+x\), \(S=s\), and \(h=\lambda/(R-P)\) in original payoff units. A violation requires \(2h>1-x\) by \(g(1)\), and \(2h>x\) by the alternator bound. Hence \(4h>1\) and \(6h>1+x\). By the maximum-mean-cycle lemma, both equilibrium machines have the same size \(k\) and attain their maximum gross payoff. Each player’s gross payoff is at least \((k-1)h\) by the one-state all-D deviation. Since their average is at most \(1\), \(k\le4\). Size one gives only DD, and eventual CC is excluded by \(\lambda_2\).

**Why the cycle search is exhaustive.** Choose a player earning less than \(1\); one exists because CC uniquely maximizes total payoff. For any reachable maximum-mean simple cycle against that player’s opponent, take a simple entry path disjoint from the cycle. This lasso must visit all \(k\) states, or it gives an equally paying cheaper response. Two positions prescribing the same response to different opponent outputs can be merged: their required transitions use different inputs. Constant responses already need only one state, and a constant-output opponent has a one-state best response. Thus an optimal lasso must either match the opponent everywhere or complement it everywhere.

A matching cycle must be mixed because the chosen player earns strictly between \(0\) and \(1\). Its payoff is at most \((k-1)/k\). Against all-D, the opponent’s eventual cycle must contain a C state: a D-only cycle would also be closed under matching, whereas the full matching lasso takes every state to its mixed cycle. All-D therefore earns at least \((1+x)/k\). Equilibrium would require
\[
h\le\frac{k-2-x}{k(k-1)}<\frac14,
\]
a contradiction. Every simple cycle in the equilibrium recurrent walk has maximum mean, since their length-weighted average attains that maximum. Hence **every recurrent action is complementary**, determining the next opponent state and giving a projected period \(n\le k\).

For each \(k=2,3,4\), \(1\le n\le k\), and \(0\le r\le n\), exact linear elimination tested whether both players could meet the all-D floor when one receives \(T\) on \(r\) edges and the other on \(n-r\). The only feasible triples \((k,n,r)\) were **\((2,2,1)\) and \((3,2,1)\)**: strict alternation. Each machine’s recurrent state period is then even and at most three, hence exactly two.

**Initial-state audit.** Label the recurrent states C and D and enumerate every remaining transition and initial state. All 8 two-state opponents admit a profitable all-C deviation: their sole D state moves to C on input C, so all-C earns at least \((1+s)/2\), sacrificing at most \(x/2<h\) in gross payoff. Of 486 three-state opponents, 324 start on the cycle and admit an equally paying two-state alternator; 81 more admit the all-C deviation; and 54 admit an equally paying two-state response that plays D initially to enter the cycle. In that last case, the response’s D state receives D initially but C during alternation, so its two transitions can select the entry phase and sustain alternation without conflict.

The remaining **27** opponents all start in an outside D state that self-loops on D. Every one of their **729 ordered pairs** therefore plays DD forever from the specified initial states. None yields the required non-defection payoff.
