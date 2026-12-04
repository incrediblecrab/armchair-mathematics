```python
from itertools import product, permutations
from collections import Counter
from functools import lru_cache
from math import lcm
from fractions import Fraction

# Width three, initial state 0. Repeat one transition pair k times,
# then allow an arbitrary state-dependent Boolean readout of one fresh bit.
states = range(3)
maps = list(product(states, repeat=3))
def conj(f, p):
    return tuple(p[f[p.index(i)]] for i in states)
def canon_pair(f, g):
    return min(tuple(sorted((conj(f,p), conj(g,p))))
               for p in permutations(states) if p[0] == 0)
pairs = sorted({canon_pair(f,g) for f in maps for g in maps})

# b,d are the constant and linear parts of the last transition followed by h.
# Flipping the last input and complementing the output allow independent
# global sign flips of b and d without changing any required absolute value.
def orient(v):
    return max(v, tuple(-x for x in v))
readouts = sorted({(orient(tuple(b)),orient(tuple(d)))
                   for cells in product([(1,0),(-1,0),(0,1),(0,-1)], repeat=3)
                   for b,d in [zip(*cells)]})
def matrix(f,g,sgn):
    return tuple(int(f[i]==j)+sgn*int(g[i]==j) for j in states for i in states)
def step(row,M):
    a,b,c = row
    return (a*M[0]+b*M[1]+c*M[2], a*M[3]+b*M[4]+c*M[5],
            a*M[6]+b*M[7]+c*M[8])
def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]
zero = (0,0,0)

def prefix(f,g,k):
    plus,minus = matrix(f,g,1),matrix(f,g,-1)
    masses = [(1,0,0)]
    singles = []
    for _ in range(k):
        singles = [step(v,plus) for v in singles]+[step(masses[-1],minus)]
        masses.append(step(masses[-1],plus))

    @lru_cache(maxsize=256)
    def flag(weights):
        # Nonempty mask rows have coordinate sum zero. Two independent
        # retained rows therefore suffice at every threshold.
        basis = []
        for i,w in enumerate(weights):
            bit = 1<<i
            cand = [(w,bit,step(masses[i],minus))]
            for cost,mask,v in basis:
                cand.append((cost,mask,step(v,plus)))
                cand.append((cost+w,mask|bit,step(v,minus)))
            basis = []
            for item in sorted(cand,reverse=True):
                v = item[2]
                if v == zero: continue
                if not basis:
                    basis.append(item)
                else:
                    t = basis[0][2]
                    if t[0]*v[1] != t[1]*v[0]:
                        basis.append(item)
                        break
        return basis

    def oracle(b,d,weights):
        bit = 1<<k
        options = [(weights[-1],bit)] if dot(masses[-1],d) else []
        for cost,mask,v in flag(tuple(weights[:-1])):
            if dot(v,b): options.append((cost,mask))
            if dot(v,d): options.append((cost+weights[-1],mask|bit))
        return max(options,default=(0,0))

    def coefficients(b,d):
        return [abs(dot(v,b)) for v in singles]+[abs(dot(masses[-1],d))]
    return coefficients,oracle

def classify(A,den,oracle):
    n = len(A)
    if sum(A) <= den:
        # Use the singleton masks themselves, with masses proportional to A.
        return "l1",0,None
    active = tuple(int(a!=0) for a in A)
    card,mask = oracle(active)
    if card == sum(active):
        assert sum(a*a for a in A) <= den*den
        return "common",1,None
    counts,m = [0]*n,0
    def add(mask):
        nonlocal m
        m += 1
        for i in range(n): counts[i] += (mask>>i)&1
    add(mask)
    while any(a and not c for a,c in zip(A,counts)):
        w = tuple(a*a if not c else 0 for a,c in zip(A,counts))
        val,mask = oracle(w)
        assert val>0
        add(mask)
    while True:
        L = lcm(*(c for a,c in zip(A,counts) if a))
        r = tuple(a*(L//c) if a else 0 for a,c in zip(A,counts))
        z = sum(a*t for a,t in zip(A,r))
        # Equal mass 1/m per selected mask, so q_i = counts[i]/m.
        if m*z <= den**2*L:
            return "mix",m,None
        val,mask = oracle(tuple(t*t for t in r))
        if z*z > den**2*val:
            return "HIT",m,(r,z,val)
        if m>=160:
            return "unresolved",m,(r,z,val)
        add(mask)

print("transition representatives",len(pairs),"readout representatives",len(readouts))
for n in (7,8,9,10,12,16,24):
    stats = Counter()
    active7 = Counter()
    hardest = None
    best = None
    exceptional = []
    den = 1<<(n-1)
    for f,g in pairs:
        coeff, oracle = prefix(f,g,n-1)
        for b,d in readouts:
            A = coeff(b,d)
            opt = lambda w: oracle(b,d,w)
            tag,m,extra = classify(A,den,opt)
            stats[tag] += 1
            if sum(a!=0 for a in A)>=7:
                active7[tag] += 1
                card,_ = opt(tuple(int(a!=0) for a in A))
                ratio2 = Fraction(sum(A)**2,den**2*card)
                if best is None or ratio2>best[0]:
                    best = (ratio2,f,g,b,d,tuple(A),card)
            if tag=="mix" and (hardest is None or m>hardest[0]):
                hardest = (m,f,g,b,d,tuple(A))
            if extra and len(exceptional)<2:
                exceptional.append((tag,f,g,b,d,tuple(A),extra))
    print("n",n,"counts",dict(stats),"at least seven nonzero",dict(active7),
          "best active-unweighted ratio squared",best,"hardest mix",hardest,
          "exceptions",exceptional,flush=True)
```
