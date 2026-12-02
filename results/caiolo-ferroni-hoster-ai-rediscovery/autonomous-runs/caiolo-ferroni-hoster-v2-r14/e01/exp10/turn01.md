```python
from itertools import combinations_with_replacement
from collections import defaultdict
from math import comb, gcd
from fractions import Fraction

def gamma(flag, r):
    h = list(flag)
    for i in range(r-1):
        for s in range(len(h)):
            if s & (1 << i):
                h[s] -= h[s ^ (1 << i)]
    g = [0]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[(len(h)-1) ^ s]
    return tuple(g)

def primitive(v):
    d = gcd(*v)
    if not d:
        return tuple(v)
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)

def rational_flags(ns, t):
    r = len(ns)
    cols = [(1,)+(0,)*(r-1)]
    for i,n in enumerate(ns):
        e = tuple(int(i==j) if i<r-1 else -1 for j in range(r-1))
        cols.extend((a-(t if i==r-1 else 0),)+e for a in range(n))
    level = {0: ()}
    flats = [(0,0)]
    for k in range(1,r):
        nxt = {}
        for f,orth in level.items():
            groups = defaultdict(int)
            for i,v in enumerate(cols):
                if (f >> i) & 1:
                    continue
                u = v
                for b,b2 in orth:
                    p = sum(a*c for a,c in zip(u,b))
                    if p:
                        u = primitive([b2*a-p*c for a,c in zip(u,b)])
                u = primitive(u)
                assert any(u)
                groups[u] |= 1 << i
            for u,extra in groups.items():
                child = f | extra
                if child not in nxt:
                    nxt[child] = orth+((u,sum(a*a for a in u)),)
        flats.extend((f,k) for f in nxt)
        level = nxt
    chains = [(0,{0:1})]
    flag = [1]+[0]*((1 << (r-1))-1)
    for f,k in flats[1:]:
        counts = defaultdict(int)
        bit = 1 << (k-1)
        for sub,cs in chains:
            if sub & ~f == 0:
                for s,c in cs.items():
                    counts[s|bit] += c
        chains.append((f,counts))
        for s,c in counts.items():
            flag[s] += c
    return flag

def down(ranks):
    v = 1
    for a,b in zip(ranks,ranks[1:]):
        v *= comb(b,a)
    return v

def flag_columns(r):
    # The first r columns multiply elementary symmetric functions e_k(ns).
    # In a baseline flag, the flats avoiding p form an initial segment.
    N = 1 << (r-1)
    f = [[0]*N for _ in range(r)]
    loss = [0]*N
    for s in range(N):
        ranks = [i for i in range(1,r) if s >> (i-1) & 1]
        for j in range(len(ranks)+1):
            k = ranks[j-1] if j else 0
            c = down(ranks[:j])
            prev = k
            for a in ranks[j:]:
                c *= comb(r-prev,a-1-prev)
                prev = a-1
            f[k][s] += c
        if ranks and ranks[-1] == r-1:
            low = ranks[:-1]
            k = low[-1] if low else 0
            loss[s] = (r*comb(r-1,k)-comb(r,k))*down(low)
    return f,loss

def elementary(ns):
    e = [1]+[0]*len(ns)
    for n in ns:
        for i in range(len(ns),0,-1):
            e[i] += n*e[i-1]
    return e

def zlist(ns):
    a = [1]
    for n in ns:
        b = []
        v = 0
        for i in range(len(a)+n-1):
            v += (a[i] if i<len(a) else 0) - (a[i-n] if i>=n else 0)
            b.append(v)
        a = b
    return a

r = 6
F,L = flag_columns(r)
M = [gamma(c,r) for c in F]
loss = gamma(L,r)
print("baseline gamma columns for e_0,...,e_5:", M, "per-transversal loss:", loss)
assert loss == (1,52,136)

for ns,t in [((2,)*6,-1), ((2,)*6,3), ((2,2,2,2,2,3),2)]:
    z = zlist(ns)[t] if t>=0 else 0
    e = elementary(ns)
    f = rational_flags(ns,t)
    assert f == [sum(e[k]*F[k][s] for k in range(r))-z*L[s] for s in range(len(L))]
    A,B,C = gamma(f,r)
    print("rational-rank check:",ns,t,"Z",z,"gamma",(A,B,C),"D",B*B-4*A*C)

best = None
tested = 0
for ns in combinations_with_replacement(range(2,10),r):
    e = elementary(ns)
    base = [sum(e[k]*M[k][i] for k in range(r)) for i in range(3)]
    for t,z in enumerate([0]+zlist(ns),-1):
        A,B,C = [v-z*l for v,l in zip(base,loss)]
        D = B*B-4*A*C
        assert min(A,B,C)>0
        tested += 1
        score = Fraction(B*B,4*A*C)
        if best is None or score < best[0]:
            best = (score,ns,t,z,(A,B,C),D)
        if D<0:
            print("COUNTEREXAMPLE:",ns,t,z,(A,B,C),D)
            raise SystemExit
print("attainable (size tuple,shift) cases:",tested,"smallest B^2/(4AC):",best)

# Every compatible transversal is determined by any five coordinates:
# 6Z <= e_5(ns). Express 6*gamma in the basis e_j(ns-2)
# plus (e_5(ns)-6Z)*loss and look for a common negative separator.
basis = []
for j in range(r):
    w = [comb(r-j,k-j)*2**(k-j) if k>=j else 0 for k in range(r)]
    basis.append(tuple(r*sum(w[k]*M[k][i] for k in range(r))-w[-1]*loss[i]
                       for i in range(3)))
print("6*gamma baseline after subtracting e_5*loss, columns in e_j(ns-2):",basis)
for d in [4,5,6,7,8,9,10,12,16]:
    vals = [d*d*a-d*b+c for a,b,c in basis+[loss]]
    if max(vals)<0:
        print("universal separator y=-1/%d; d^2*g(y) on all seven generators:"%d,vals)
        break
```
