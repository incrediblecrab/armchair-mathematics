```python
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb
import sympy as sp

pairs = [3 << (2*i) for i in range(4)]
nonbases = {pairs[i] | pairs[j] for i, j in combinations(range(4), 2)
            if (i, j) != (2, 3)}
bases = [b for b in range(256) if b.bit_count() == 4 and b not in nonbases]
assert len(bases) == 65
core = [max((m & b).bit_count() for b in bases) for m in range(256)]
sub = [[k for k in range(m+1) if k & m == k] for m in range(64)]

def chow(e, f, s, t):
    rest = [i for i in range(8) if i not in (e, f)]
    old = [sum(1 << rest[h] for h in range(6) if m >> h & 1) for m in range(64)]
    rank = {}
    for i, j, m in product(range(s+1), range(t+1), range(64)):
        C = old[m] | ((i == s) << e) | ((j == t) << f)
        rank[i,j,m] = i + j + m.bit_count() - C.bit_count() + core[C]
    top = (s,t,63)
    R = rank[top]
    assert R == s+t+2
    F = {}
    for (i,j,m), r in rank.items():
        if ((i < s and rank[i+1,j,m] == r) or
            (j < t and rank[i,j+1,m] == r) or
            any(rank[i,j,m | 1<<h] == r for h in range(6) if not m >> h & 1)):
            continue
        if r == 0:
            F[i,j,m] = [1]
            continue
        # L[h] sums F over labelled proper subflats of rank h in this flat.
        L = [[0]*(h+1) for h in range(r)]
        for a,b in product(range(i+1), range(j+1)):
            w = comb(i,a)*comb(j,b)
            for k in sub[m]:
                q = F.get((a,b,k))
                if q is not None:
                    row = L[len(q)-1]
                    for z,c in enumerate(q):
                        row[z] += w*c
        fv = [0]*(r+1)
        for h,row in enumerate(L):
            gap = r-h
            sign = (-1)**(gap+1)
            for z,c in enumerate(row):
                for shift in range(gap+1):
                    fv[z+shift] += sign*c
        assert fv == fv[::-1]
        F[i,j,m] = fv
        if (i,j,m) == top:
            H = fv.copy()
            for h,row in enumerate(L):
                gap = R-h
                for z,c in enumerate(row):
                    H[z+gap] += (-1)**gap*c
    assert H.pop() == 0 and H == H[::-1]
    # Independently check the constant term by the spanning-subset Mobius sum.
    mu = sum((-1)**(i+j+m.bit_count())*comb(s,i)*comb(t,j)
             for (i,j,m), r in rank.items() if r == R)
    assert H[0] == (-1)**R*mu
    residue = H.copy()
    G = []
    for h in range((R-1)//2+1):
        c = residue[h]
        G.append(c)
        for k in range(R-2*h):
            residue[h+k] -= c*comb(R-1-2*h, k)
    assert not any(residue)
    return R, H, G

def hermite(G):
    d = len(G)-1
    assert G[-1] != 0
    a = [sp.Rational(c,G[-1]) for c in G[::-1]]
    p = [d]
    for k in range(1,2*d-1):
        p.append(-sum(a[j]*p[k-j] for j in range(1,min(d,k-1)+1))
                 - (k*a[k] if k <= d else 0))
    K = sp.Matrix(d,d,lambda i,j: p[i+j])
    return [(I,K.extract(I,I).det()) for n in range(1,d+1)
            for I in combinations(range(d),n)]

def value(G,z):
    p = 0
    for c in reversed(G):
        p = p*z+c
    return p

def common_separators(polys):
    d = len(polys[0])-1
    for height in (4,8,16,32,64,128):
        cand = sorted({Fraction(a,b) for a,b in product(range(1,height+1), repeat=2)})
        cuts = []
        for u in cand:
            sign = (-1)**(len(cuts)+1)
            if all(sign*value(g,-u) > 0 for g in polys):
                cuts.append(-u)
                if len(cuts) == d-1:
                    return [str(z) for z in cuts]
    return None

groups = defaultdict(list)
stats = defaultdict(lambda: [0,0,0])
placements = [('AA',0,1),('CC',4,5),('AB',0,2),('CD',4,6),('AC',0,4)]
for label,e,f in placements:
    for s,t in product(range(2,5), repeat=2):
        if label != 'AC' and s > t:
            continue
        R,H,G = chow(e,f,s,t)
        minors = hermite(G)
        for I,v in minors:
            stats[R][0 if v > 0 else 1 if v == 0 else 2] += 1
        groups[R].append(G)
        print(label,s,t,'G',G,flush=True)
        for I,v in minors:
            if v < 0:
                print('FAIL',e,f,s,t,'H',H,'principal indices',I,'det',v,flush=True)
        if label == 'AC' and (s,t) in [(2,2),(4,4)]:
            print('example H',H,'det K',minors[-1][1])
assert sum(map(len,groups.values())) == 33
for R,gs in sorted(groups.items()):
    print('rank',R,'cases',len(gs),'distinct G',len(set(map(tuple,gs))),
          'minors (+,0,-)',stats[R],'least gamma coefficient',min(map(min,gs)),
          'common cuts from 0 toward -infinity',common_separators(gs))
```
