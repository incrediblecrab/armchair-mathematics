```python
from itertools import combinations
from functools import reduce, lru_cache
from operator import and_
from math import comb
from fractions import Fraction
from collections import Counter

def exact_moving_max(m):
    l = m - 1
    B = (6,) + (1,) * l
    base = 1 << (4*m-1)
    pair = [(1 << ((j+1) % 5)) | (1 << ((j+2) % 5)) for j in range(5)]
    T = [tuple(pair[j] if a == r else 1 << j for r in range(m))
         for a in range(m) for j in range(5)]
    allows = [[sum(1 << k for k,C in enumerate(T) if C[r] & x == C[r])
               for x in range(32)] for r in range(m)]
    def witness(rows):
        return reduce(and_, (allows[r][x] for r,x in enumerate(rows)))
    free = [(r,j) for r in range(m) for j in range(5) if not B[r] >> j & 1]
    n = len(free)
    cubes = [sum(1 << i for i,(r,j) in enumerate(free) if C[r] >> j & 1)
             for C in T]

    @lru_cache(None)
    def up(s,P,Q,b):
        both = 1 << (5-(P|Q|b).bit_count())
        p = (1 << (5-(P|b).bit_count())) - both
        q = (1 << (5-(Q|b).bit_count())) - both
        return sum(comb(l,i)*comb(l-i,k)*p**i*q**k*both**(l-i-k)
                   for i in range(s+1) for k in range(l-s+1))

    @lru_cache(None)
    def single_col_bounds(s,P,Q):
        data = []
        for j in range(5):
            A,N,H = 1,1,0
            for row in [P]*s + [Q]*(l-s):
                z = h = both = 0
                for x in range(1,32,2):
                    y = row & x
                    bit = (y >> j) & 1
                    ok = (y & pair[j]) == pair[j]
                    z += bit
                    h += ok
                    both += bit*ok
                A,N,H = A*z,N*(z-both),H*z+A*(h-both)
            data.append((A,N,H))
        return [min(16**l, sum((A if y & pair[j] == pair[j] else
                                   A-N if y >> j & 1 else 0)
                                  + (H if y >> j & 1 else 0)
                                for j,(A,N,H) in enumerate(data)))
                for y in range(32)]

    def kept(ws):
        # Reduced ordered binary decision diagram on free coordinates only.
        # Each seed clause is an OR of translate cubes; AND over the orbit
        # before counting. Terminals accept/reject a word, not a witness.
        nodes = [(n,0,0),(n,1,1)]
        intern = {}
        def node(i,lo,hi):
            if lo == hi:
                return lo
            triple = (i,lo,hi)
            u = intern.get(triple)
            if u is None:
                intern[triple] = u = len(nodes)
                nodes.append(triple)
            return u
        @lru_cache(None)
        def apply(is_or,u,v):
            if u == v:
                return u
            if u > v:
                return apply(is_or,v,u)
            if u < 2:
                return (v if u == 0 else 1) if is_or else (0 if u == 0 else v)
            i,a,b = nodes[u]
            j,c,d = nodes[v]
            k = min(i,j)
            if k < i:
                a = b = u
            if k < j:
                c = d = v
            return node(k,apply(is_or,a,c),apply(is_or,b,d))
        terms = []
        for mask in cubes:
            u = 1
            while mask:
                i = mask.bit_length()-1
                u = node(i,0,u)
                mask ^= 1 << i
            terms.append(u)
        top = 1
        for w in set(ws):
            clause = 0
            while w:
                bit = w & -w
                clause = apply(True,clause,terms[bit.bit_length()-1])
                w ^= bit
            top = apply(False,top,clause)
        @lru_cache(None)
        def count(u):
            if u < 2:
                return u
            i,a,b = nodes[u]
            return ((count(a) << (nodes[a][0]-i-1)) +
                    (count(b) << (nodes[b][0]-i-1)))
        ans = count(top) << nodes[top][0]
        apply.cache_clear()
        count.cache_clear()
        return ans

    pending = []
    for s in range(1,l//2+1):
        for P in range(32):
            for Q in range(32):
                X = P & Q
                if P == Q or not X:
                    continue
                for E in range(1,32):
                    if witness((E,)+(X,)*l):
                        continue
                    if not all(witness((E,)+(P,)*i+(X,)*(2*(s-i))+
                                       (Q,)*(l-2*s+i)) for i in range(s+1)):
                        continue
                    outside = ((1 << (5-E.bit_count())) * up(s,P,Q,0)
                               - (1 << (5-(E|6).bit_count())) * up(s,P,Q,1))
                    ub = outside + sum(single_col_bounds(s,P,Q)[E&x]
                                       for x in range(32) if x & 6 == 6)
                    pending.append((ub,s,E,P,Q,outside))
    best = checked = 0
    winners = []
    for ub,s,E,P,Q,outside in sorted(pending,reverse=True):
        if ub < best:
            break
        ws = [witness((E,)+tuple(P if r in S else Q for r in range(l)))
              for S in combinations(range(l),s)]
        retained = kept(ws)
        total = retained + outside
        assert total <= ub
        checked += 1
        if total > best:
            winners = []
            best = total
        if total == best:
            winners.append((s,E,P,Q,retained,outside))
    print("m",m,"moving orbits",len(pending),"exact BDD counts",checked,
          "maximum",best,"star",base,"fraction",Fraction(best,base),
          "ties",len(winners),"first (s,E,P,Q,retained,outside)",min(winners),
          flush=True)

for m in (4,6,8):
    exact_moving_max(m)
```
