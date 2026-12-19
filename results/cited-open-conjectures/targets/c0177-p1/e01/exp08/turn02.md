REPORT:
Every capped Petersen path in the proposed family is \((1,1,2,3)\)-packing colourable, for every number of middle blocks and every permutation word. This family cannot supply a counterexample.

The exact transfer recorded each cut edge’s two endpoint colours and whether each endpoint had a \(D\)-neighbour. Let \(S\) be the left-cap state set, \(F\) the accepting right-cap set for the final identity join, and \(T_p\) the middle-block transfer for permutation \(p\). Both caps had 926 states, with \(|S\cap F|=36\). Define
\[
K=S\cap\bigcap_{p\in S_3}T_p(S).
\]
The computation gave \(|K|=835\), \(|K\cap F|=32\), and \(|K\cap T_p(K)|=835\) for **each** of the six permutations.

Thus \(K\subseteq T_p(K)\) for every \(p\). Since transfers preserve inclusion and \(K\subseteq S\), induction shows that every word’s reachable set contains \(K\), including its 32 accepting states. This rules out the hypothesis at all lengths, not just up to a search cutoff; it does not settle the general question.
