```python
from itertools import combinations
from collections import Counter
from fractions import Fraction as F
from functools import reduce
from math import lcm
from shutil import which
import numpy as np
from scipy.optimize import linprog

def integers(xs):
    q = [F(float(x)).limit_denominator(10**6) for x in xs]
    d = lcm(*(x.denominator for x in q))
    return d, [int(x*d) for x in q]

def optimum(A, odd):
    n = len(A)-1
    r = linprog(-odd, A_eq=A, b_eq=[1]+[3/8]*n, method="highs-ds")
    if not r.success:
        return None, r.message
    support = np.flatnonzero(r.x > 0)
    d, x = integers(r.x[support])
    S = A[:, support].astype(object)
    totals = list(S @ np.array(x, dtype=object))
    assert min(x) >= 0 and totals[0] == d and all(8*k == 3*d for k in totals[1:])
    value = F(sum(k*int(odd[j]) for j,k in zip(support,x)), d)
    e, y = integers(-r.eqlin.marginals)
    assert np.all(np.array(y, dtype=object) @ A >= e*odd)
    assert F(8*y[0]+3*sum(y[1:]), 8*e) == value
    return value, (support.tolist(), d, x, e, y)

def screen(n):
    V = range(n)
    pairs = list(combinations(V,2))
    cycle = [(i,(i+1)%n) for i in V]
    chords = [(i,j) for i,j in pairs if min(j-i,n-j+i) >= 3]
    index = {p:k for k,p in enumerate(chords)}
    def edge_mask(i,j):
        return (1<<i)|(1<<j)
    C = [edge_mask(i,j) for i,j in chords]
    sets = np.array([s for s in range(1<<n)
                     if all(s & edge_mask(i,j) != edge_mask(i,j) for i,j in cycle)],
                    dtype=np.int64)
    A0 = np.vstack([np.ones(len(sets), dtype=np.int8)]
                   + [((sets>>i)&1).astype(np.int8) for i in V])
    keep = [(sets & c) != c for c in C]
    size = A0[1:].sum(axis=0)
    group = [tuple((a+b*i)%n for i in V) for a in V for b in (-1,1)]
    cross = [sum(1<<k for k,(a,b) in enumerate(chords)
                 if i<a<j<b or a<i<b<j) for i,j in chords]

    hist, kinds = Counter(), Counter()
    best, witness = None, None
    for T in combinations(V,3):
        orbit = [tuple(sorted(g[i] for i in T)) for g in group]
        if min(orbit) != T:
            continue
        stabilizer = [g for g,t in zip(group,orbit) if t == T]
        actions = [[index[tuple(sorted((g[i],g[j])))] for i,j in chords]
                   for g in stabilizer]
        tm = sum(1<<i for i in T)
        odd0 = np.array([(int(s)&tm).bit_count()%2 for s in sets], dtype=np.int8)
        allowed = [k for k,c in enumerate(C) if not c&tm]
        split = sum(1<<k for k,(i,j) in enumerate(chords)
                    if 0 < sum(i<t<j for t in T) < 3)

        def cofacial(M):
            # Two pages of the Hamiltonian cycle. Crossing chords need opposite
            # pages; every chord separating the three ports must avoid their page.
            unseen, red, blue = M, 0, 0
            seeds = M & split
            while unseen:
                a = (seeds & unseen) or (unseen & -unseen)
                side = 0
                while a:
                    if a & (blue if side == 0 else red):
                        return False
                    a &= unseen
                    if not a:
                        break
                    if side:
                        blue |= a
                    else:
                        red |= a
                    unseen &= ~a
                    nxt = 0
                    while a:
                        bit = a & -a
                        a ^= bit
                        nxt |= cross[bit.bit_length()-1]
                    a = nxt & M
                    side ^= 1
            return True

        legal, nonmax = set(), set()
        def visit(pos, used, M):
            legal.add(M)
            bits = M
            while bits:
                b = bits & -bits
                nonmax.add(M^b)
                bits ^= b
            for z in range(pos,len(allowed)):
                k = allowed[z]
                if not C[k]&used:
                    N = M|(1<<k)
                    if cofacial(N):
                        visit(z+1,used|C[k],N)
        visit(0,0,0)

        for M in sorted(legal-nonmax):
            J = [k for k in allowed if M>>k&1]
            if any(sum(1<<act[k] for k in J)<M for act in actions):
                continue
            active = reduce(np.logical_and, (keep[k] for k in J),
                            np.ones(len(sets),dtype=bool))
            alpha = int(size[active].max())
            tight = 8*alpha == 3*n
            if tight:
                active &= size == alpha
            masks, A, odd = sets[active], A0[:,active], odd0[active]
            value, cert = optimum(A,odd)
            E = cycle+[chords[k] for k in J]
            if value is None:
                print("MARGINAL LP FLAG",n,T,E,cert,flush=True)
                return False
            support,d,x,e,y = cert
            if best is None or value < best:
                best = value
                witness = (T,[chords[k] for k in J],alpha,
                           list(zip(map(int,masks[support]),x)),d,y,e)
            if value < F(1,8):
                print("EXACT STRICT HIT",n,T,E,value,witness,flush=True)
                return False
            hist[value] += 1
            kinds["tight" if tight else "nontight"] += 1
    print("n",n,"maximal marked cycle presentations mod dihedral",sum(hist.values()),
          dict(kinds),"optima",{str(k):v for k,v in sorted(hist.items())},
          "minimizer (ports,chords,alpha,(mask,numerator) list,den,dual nums,dual den)",
          witness,flush=True)
    return True

for n in range(4,14):
    if not screen(n):
        break
print("local census tools", {s:bool(which(s)) for s in
      ("plantri","geng","nauty-geng","planarg","nauty-planarg")})
```
