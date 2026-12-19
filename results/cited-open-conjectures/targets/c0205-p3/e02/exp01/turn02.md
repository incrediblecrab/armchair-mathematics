```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

def ids(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def masks(n, s):
    for c in combinations(range(n), s):
        yield sum(1 << i for i in c)

# X = tight-out, Y = tight-in, P = neither. They partition the vertices
# in any hit. Q is the entire X-to-Y block, not a sampled subgraph.
def q_signature(a, b, Q):
    rows = [sum(1 << j for i,j in Q if i == x) for x in range(a)]
    cols = [sum(1 << i for i,j in Q if j == y) for y in range(b)]
    todo = (1 << a) - 1
    sig = []
    while todo:
        r = todo & -todo
        c = 0
        while True:
            for i in ids(r):
                c |= rows[i]
            rr = r
            for j in ids(c):
                rr |= cols[j]
            if rr == r:
                break
            r = rr
        todo &= ~r
        form = min(tuple(sorted(sum(((rows[i] >> j) & 1) << t
                                    for t,j in enumerate(order)) for i in ids(r)))
                   for order in permutations(ids(c)))
        sig.append((r.bit_count(),c.bit_count(),form))
    sig += [(0,1,())] * sum(x == 0 for x in cols)
    return tuple(sorted(sig))

def q_reps(a,b,t,q):
    fixed = {(i,i) for i in range(t)}
    rest = sorted({(i,j) for i in range(a) for j in range(b)} - fixed)
    seen = set()
    for extra in combinations(rest,q-t):
        Q = fixed.union(extra)
        sig = q_signature(a,b,Q)
        if sig not in seen:
            seen.add(sig)
            yield Q

@lru_cache(None)
def cut_shapes(n,k):
    full = (1 << n) - 1
    out = []
    for S in masks(n,k-1):
        live = full ^ S
        l = (live-1) & live
        while l:
            r = live ^ l
            if min(l.bit_count(),r.bit_count()) >= 2:
                out.append((l,r))
            l = (l-1) & live
    return out

def eligible(n,k,a,b,Q):
    p = n-a-b
    full = (1 << n)-1
    X = (1 << a)-1
    Y = ((1 << b)-1) << a
    HR, HC = full ^ X, full ^ Y
    qr = [sum(1 << (a+j) for i,j in Q if i == x) for x in range(a)]
    qc = [sum(1 << i for i,j in Q if j == y) for y in range(b)]
    # For low rows on L and low columns on R, check capacity outside
    # the forbidden rectangle, taking their exact Q-neighborhoods into account.
    q_union = [0]*(1<<a)
    rcap = [n]*(1<<a)
    ccap = [n]*(1<<b)
    for x in range(1,1<<a):
        bit = x & -x
        i = bit.bit_length()-1
        q_union[x] = q_union[x^bit] | qr[i]
        rcap[x] = min(rcap[x^bit],a+p-1-k+qr[i].bit_count())
    for y in range(1,1<<b):
        bit = y & -y
        j = bit.bit_length()-1
        ccap[y] = min(ccap[y^bit],b+p-1-k+qc[j].bit_count())
    pure, mixed = [0]*n,[0]*n
    for l,r in cut_shapes(n,k):
        tails, heads = l & HR, r & HC
        if not tails or not heads:
            continue
        x,y = l & X,(r & Y) >> a
        if q_union[x] & r or heads.bit_count() > rcap[x] or tails.bit_count() > ccap[y]:
            continue
        # A two-vertex side can contain only one high row (on L)
        # or one high column (on R): that endpoint needs the crossing arc.
        if (l.bit_count()==2 and tails.bit_count()!=1) or (r.bit_count()==2 and heads.bit_count()!=1):
            continue
        store = pure if l & ~Y == 0 and r & ~X == 0 else mixed
        for u in ids(tails):
            store[u] |= heads
    return pure,mixed

def relaxation(n,k,a,b,Q,pure,mixed):
    p,t,q = n-a-b,max(0,k-(n-a-b)),len(Q)
    pool = IDPool()
    d = {(i,j):pool.id(('a',i,j)) for i in range(n) for j in range(n) if i!=j}
    cnf = []
    def card(v,lo,hi):
        if lo > hi or lo > len(v) or hi < 0:
            cnf.append([])
            return
        if lo > 0:
            cnf.extend(CardEnc.atleast(v,bound=lo,vpool=pool,encoding=EncType.seqcounter).clauses)
        if hi < len(v):
            cnf.extend(CardEnc.atmost(v,bound=hi,vpool=pool,encoding=EncType.seqcounter).clauses)
    for i in range(a):
        for j in range(b):
            cnf.append([d[i,a+j] if (i,j) in Q else -d[i,a+j]])
    H = {(i,j):v for (i,j),v in d.items() if i>=a and not a<=j<a+b}
    hmin = q+k*p+b+p
    hmax = n+p-1
    card(list(H.values()),hmin,hmax)
    exmax = hmax-q-k*p
    for i in range(n):
        low_o,low_i = i<a,a<=i<a+b
        card([v for (x,y),v in d.items() if x==i],
             k+(not low_o), k if low_o else k+1+exmax-(b+p))
        card([v for (x,y),v in d.items() if y==i],
             k+(not low_i), k if low_i else k+1+exmax-(a+p))
    must_match = {}
    for (i,j),v in H.items():
        if not (mixed[i] >> j & 1):
            if pure[i] >> j & 1:
                must_match[i,j] = v
            else:
                cnf.append([-v])
    # Y->X has a matching of size t: a smaller cover, together with P,
    # would separate the two nonempty surviving classes. In a pure
    # private rectangle P is in S. Each of the t matching edges other
    # than the unique crossing needs an endpoint in S\P, of size t-1.
    # Thus EVERY pure-only critical edge belongs to ONE common matching.
    card(list(must_match.values()),0,t)
    for i in range(n):
        card([v for (x,y),v in must_match.items() if x==i],0,1)
        card([v for (x,y),v in must_match.items() if y==i],0,1)
    # The heavy bipartite graph is a forest, so it has no four-cycle.
    for i,u in combinations(range(a,n),2):
        common = [j for j in range(n) if (i,j) in H and (u,j) in H]
        for j,v in combinations(common,2):
            cnf.append([-H[i,j],-H[u,j],-H[i,v],-H[u,v]])
    with Solver(name='g4',bootstrap_with=cnf) as s:
        s.conf_budget(3000)
        return s.solve_limited()

print("Columns: (n,k), Q-isomorphism classes, excluded by mixed-count,"
      " excluded by SAT relaxation, surviving SAT, budget-unknown.")
for n in range(8,13):
    for k in (3,4,5):
        counts = Counter()
        remaining = Counter()
        for a in range(k+1,n+1):
            for b in range(a,n-a+1):
                p = n-a-b
                t = max(0,k-p)
                # By Mader, a,b >= k+1. Reversal permits a <= b.
                # h=q+kp+(|A|-kn), |A|-kn >= b+p, h <= n+p-1.
                for q in range(t,a-1-(k-1)*p+1):
                    for Q in q_reps(a,b,t,q):
                        counts['all'] += 1
                        pure,mixed = eligible(n,k,a,b,Q)
                        if sum(m.bit_count() for m in mixed)+t < q+k*p+b+p:
                            counts['count'] += 1
                            continue
                        status = relaxation(n,k,a,b,Q,pure,mixed)
                        tag = {True:'survives',False:'unsat',None:'unknown'}[status]
                        counts[tag] += 1
                        if status is not False:
                            remaining[a,b,p,q,tag] += 1
        print((n,k),*[counts[x] for x in ('all','count','unsat','survives','unknown')],
              'remaining',dict(remaining),flush=True)
```
