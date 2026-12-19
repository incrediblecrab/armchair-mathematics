REPORT:

**The eight-triple hypothesis holds.** Every 35-term sequence in \(C_4^5\) containing eight disjoint triples of full affine parity rank has \(N_{20}>0\), regardless of the eleven extra terms. This family cannot yield a counterexample to Conjecture 1.1; the general conjecture remains unresolved.

A 4-term zero sum suffices: after removing it, lift the remaining 31 terms to \((g,1)\in C_4^5\oplus C_{16}\). The Davenport constant is \(1+5\cdot3+15=31\), so a nonempty zero sum exists there, and its length must be 16. In particular, two triples of equal parity suffice by taking two copies from each.

For distinct packet parities, normalize six affinely independent lifts to \(0,e_1,\ldots,e_5\). The binary affine dependency code has dimension two; the sorted counts of its three nonzero column types determine it up to a change of generators and a permutation of packets. The table gives the two remaining parities as five-bit integers. For each row I tested all \(32^2=1{,}024\) lifts. The four outcome columns are disjoint, checked left to right.

| Dependency type | Remaining parities | Packet 20-sum | Packet 4-sum | Full packet layer completes extras | Needed extra-value search |
|---|---|---:|---:|---:|---:|
| \((0,4,4)\) | \(3,28\) | 723 | 0 | 301 | 0 |
| \((1,3,3)\) | \(3,12\) | 304 | 48 | 672 | 0 |
| \((2,2,2)\) | \(3,5\) | 93 | 87 | 768 | 76 |
| \((2,2,4)\) | \(3,29\) | 472 | 20 | 532 | 0 |

The exact completion test used \(R_\ell=\{g:N_\ell^g>0\}\), initialized with \(R_0=\{0\}\) and all other layers empty. Appending one indexed term \(x\) replaces \(R_\ell\) by \(R_\ell\cup(x+R_{\ell-1})\), using the old layers. With \(m\) extras still unassigned, a full layer \(R_{20-j}=C_4^5\) for any \(1\le j\le m\) guarantees a 20-sum: choose any \(j\) remaining positions and complete their negative sum from that layer.

**All 76 residual lifts were excluded.** For 72, every possible first extra produced a 4-sum, a 20-sum, or a full completion layer. The other four lifts admitted respectively \(4,4,4,8\) first-extra values. Testing pairs by the same recurrence gave a compatibility graph for each lift, including tests of equal-value pairs. A value had capacity three if its equal pair survived, one otherwise; four equal extras already give a 4-sum. Repeatedly deleting values whose compatible neighborhood, counting the value itself, had total capacity below eleven emptied all four graphs. Thus no eleven-extra multiset survives, even when additional triples are allowed.
