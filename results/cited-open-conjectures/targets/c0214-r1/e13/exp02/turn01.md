```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter
import numpy as np

def mask(parts):
    return sum(1 << (i-1) for i in parts)

def parts(s):
    return tuple(i+1 for i in reversed(range(s.bit_length())) if s >> i & 1)

def sweeps(n):
    # Each edge adds a cell. Group edges by the cell's row and column.
    edges = {}
    for s in range(1 << n):
        for k in range(n):
            if s >> k & 1 or (k and not (s >> (k-1) & 1)):
                continue
            row = (s >> (k+1)).bit_count()
            t = (s | 1 << k) ^ ((1 << (k-1)) if k else 0)
            a,b = edges.setdefault((row,row+k), ([],[]))
            a.append(s)
            b.append(t)
    return [(np.array(a),np.array(b)) for _,(a,b) in sorted(edges.items())]

def direct_linear(n, mu, la):
    # Sublevel ideals give Omega(t) = (Z^t)[mu,la].
    E = sweeps(n)
    v = np.zeros(1 << n, dtype=object)
    v[mu] = 1
    ell = Fraction()
    for k in range(1, sum(parts(la))-sum(parts(mu))+1):
        w = v.copy()
        for a,b in E:
            w[b] += w[a]
        v = w-v
        ell += Fraction((-1)**(k-1)*int(v[la]), k)
    return ell

def kernels(N, pairs):
    # Split the ideal lattice at the marked cell (1,N). Both diagonal
    # zeta blocks are A=Z_(N-1). The deletion equation is
    # (1-x) A K + x K A = X, with X the crossing block.
    # H0=A^-1 X has exactly one 1 per column, at the maximal unmarked
    # ideal below that column. H_i=(1-Ad_{A^-1})^i H0 are the x^i terms.
    n = N-1
    full = (1 << N)-1
    S = 1 << n
    pairs = sorted(set(pairs))
    sources = sorted({u for u,l in pairs} | {full^l for u,l in pairs})
    assert all(0 <= u < S for u in sources)
    ids = {s:i for i,s in enumerate(sources)}
    neg = np.zeros((S,len(sources)), dtype=object)
    for i,s in enumerate(sources):
        neg[s,i] = 1
    pos = neg.copy()
    E = sweeps(n)
    # v encodes the reflected upper ideal; remove its largest part before
    # complementing to get the unique row of H0.
    link = np.array([(S-1) ^ (v ^ (1 << (v.bit_length()-1)) if v else 0)
                     for v in range(S)])
    deg = [sum(parts(l))-sum(parts(u))-1 for u,l in pairs]
    seq = [[] for _ in pairs]
    for q in range(max(deg)+1):
        left = neg[link].T.copy()
        right = pos.T.copy()
        for h,(u,l) in enumerate(pairs):
            if q <= deg[h]:
                seq[h].append(int(left[ids[u]] @ right[ids[full^l]]))
        if q < max(deg):
            for a,b in reversed(E):
                neg[b] -= neg[a]
            for a,b in E:
                pos[b] += pos[a]
    result = {}
    for pair,f in zip(pairs,seq):
        H = []
        while f:
            H.append(f[0])
            f = [a-b for a,b in zip(f,f[1:])]
        while len(H)>1 and H[-1]==0:
            H.pop()
        d = len(H)-1
        B = tuple(sum(H[i]*comb(d-i,j-i) for i in range(j+1))
                  for j in range(d+1))
        result[pair] = B
    return result

def moment(B,p=0,r=0):
    d = len(B)-1
    return sum(Fraction(b,(p+r+d+1)*comb(p+r+d,p+j))
               for j,b in enumerate(B) if b)

assert kernels(4,[(0,mask((4,3,1)))])[(0,mask((4,3,1)))]
assert moment(next(iter(kernels(4,[(0,mask((4,3,1)))]).values()))) == Fraction(13,210)

N=13
full=(1<<N)-1
family={}
for a,b,c,d in product(range(1,7),repeat=4):
    if a+b+c+d==N:
        u=mask(range(b+1,b+a+1))
        l=mask(range(1,c+1)) | mask(range(N-a-b+1,N+1))
        family[u,l]=(a,b,c,d)

seed=mask((10,6,2))
cuts={}
for h,k,j in product(range(9,12),range(5,8),range(1,4)):
    u=mask((h,k,j))
    cuts[u,full^u]=(h,k,j)

allK=kernels(N,set(family)|set(cuts))
for (u,l),B in allK.items():
    assert allK[full^l,full^u] == B[::-1]
B=allK[seed,full^seed]
ell=direct_linear(N,seed,full^seed)
assert ell==moment(B)
print("seed: cells, degree, nonzero (j,B_j), K(1/2), direct linear, (2,2) moment:",
      sum(parts(full^seed))-sum(parts(seed)),len(B)-1,
      [(j,b) for j,b in enumerate(B) if b],Fraction(sum(B),2**(len(B)-1)),
      ell,moment(B,2,2),flush=True)
for name,group in [('dilations',family),('complementary cuts',cuts)]:
    BB=[allK[g] for g in group]
    print(name,"count",len(group),"reflection orbits",
          len({min((u,l),(full^l,full^u)) for u,l in group}),
          "degree histogram",sorted(Counter(len(b)-1 for b in BB).items()),
          "negative Bernstein",sum(min(b)<0 for b in BB),
          "zero kernels",sum(not any(b) for b in BB))
    for label,metric in [('midpoint',lambda b:Fraction(sum(b),2**(len(b)-1))),
                         ('linear',moment)]:
        v=min(metric(allK[g]) for g in group)
        print("min",label,v,"parameters",[group[g] for g in group if metric(allK[g])==v])
    for g in group:
        if min(allK[g])<0:
            print("needs root test:",parts(g[1]),parts(g[0]),allK[g])
```


