```python
from collections import defaultdict
from functools import cache
from math import prod

@cache
def weights(r):
    full = (1 << (r-1)) - 1
    W = [[0] * ((r-1)//2+1) for _ in range(full+1)]
    for S in range(1 << (r-2)):
        if S & (S << 1):
            continue
        T = full ^ S
        U = T
        while True:
            W[U][S.bit_count()] += (-1)**((T ^ U).bit_count())
            if not U:
                break
            U = (U-1) & T
    return [(tuple(j for j in range(1,r) if U & (1 << (j-1))), w)
            for U,w in enumerate(W)]

def differences(xs):
    ans = []
    while xs:
        ans.append(xs[0])
        xs = [b-a for a,b in zip(xs,xs[1:])]
    return ans

def gb(q,n,k):
    if k > n:
        return 0
    return prod(q**n-q**l for l in range(k)) // prod(q**k-q**l for l in range(k))

def direction(q,r,t):
    h = q+1-t
    N = [1]+[gb(q,r,i)-h*gb(q,r-1,i)+(h-1)*gb(q,r-2,i) for i in range(1,r)]
    g = [0]*((r-1)//2+1)
    for ranks,w in weights(r):
        f = N[ranks[0]] if ranks else 1
        f *= prod(gb(q,r-a,b-a) for a,b in zip(ranks,ranks[1:]))
        for k,c in enumerate(w):
            g[k] += c*f
    return g

def deletion_evaluator(q):
    # D times each flag number is polynomial in q, Q=q^n and B=q^s.
    powers = [q**i for i in range(7)]
    D = prod(powers[6]-powers[l] for l in range(6))
    C = defaultdict(lambda: [0]*4)
    for ranks,w in weights(7):
        den = prod(powers[b]-powers[l] for a,b in zip((0,)+ranks,ranks)
                   for l in range(a,b))
        scale,rem = divmod(D,den)
        assert not rem
        ij = (ranks[0],ranks[-1]) if ranks else (0,0)
        for k,c in enumerate(w):
            C[ij][k] += c*scale
    def ev(Q,B):
        Qprod = [1]
        Bprod = [1]
        for p in powers[:6]:
            Qprod.append(Qprod[-1]*(Q-p))
            Bprod.append(Bprod[-1]*(B-p))
        out = C[0,0].copy()
        for (i,j),w in C.items():
            if not i:
                continue
            f = (Qprod[i]-Bprod[i])*(Qprod[j]//Qprod[i])
            for k,c in enumerate(w):
                out[k] += f*c
        return out
    return ev

# Try to certify signs directly instead of expanding a quartic discriminant.
# (a,b,d,sign) requests sign*G(-(a*q+b)/d)>0.
probes = {
    6: [(1,0,3,-1)],
    7: [(1,-1,3,-1),(1,0,3,-1),(2,-1,6,-1),(3,-2,9,-1),
        (1,-1,  2,-1),(1,0,1,1),(2,0,3,1)]
}
seqs = defaultdict(list)
def store(model,r,u,v,q,g):
    for a,b,d,sg in probes[r]:
        p = -a*q-b
        value = sg*sum(c*p**k*d**(len(g)-1-k) for k,c in enumerate(g))
        seqs[model,(a,b,d,sg),u,v].append(value)

for q in range(2,85):
    for r in (6,7):
        for label,t in [('lo',2),('hi',q+1)]:
            store(('dir',r,label),r,0,0,q,direction(q,r,t))
    ev = deletion_evaluator(q)
    if q == 2:
        D = prod(2**6-2**l for l in range(6))
        assert ev(2**8,2**7) == [D*c for c in (78129765,778216375,1214590030,168207435)]
    for s in range(6):
        row = [ev(q**7+v,q**s) for v in range(7)]
        for v,g in enumerate(zip(*(differences(list(col)) for col in zip(*row)))):
            store(('del',7,s),7,0,v,q,g)
    # s>=6: B=q^6+u, Q=q*B+v. Every admissible pair has integer u,v>=0.
    # Convert u,v to the binomial basis by forward differences at zero.
    grid = []
    for u in range(7):
        B = q**6+u
        row = [ev(q*B+v,B) for v in range(7)]
        grid.append(list(zip(*(differences(list(col)) for col in zip(*row)))))
    for v in range(7):
        cols = zip(*(grid[u][v] for u in range(7)))
        for u,g in enumerate(zip(*(differences(list(col)) for col in cols))):
            if u+v > 6:
                assert not any(g)
            else:
                store(('del',7,'large'),7,u,v,q,g)

# Degree in q is <=36 (D/den) + 6*7 (numerator) + 3 (probe) = 81.
# Thus these are all coefficients, not a sample-based positivity heuristic.
summary = defaultdict(lambda: [0,0,0,None,None])
for (model,probe,u,v),values in seqs.items():
    co = differences(values)
    assert co[82] == 0
    rec = summary[model,probe]
    for j,c in enumerate(co[:82]):
        rec[(c>0)-(c<0)+1] += 1   # negative, zero, positive
        if c<0 and rec[3] is None:
            rec[3] = (j,u,v)
    if u==v==0:
        rec[4] = co[0]

for model in dict.fromkeys(k[0] for k in summary):
    print(model)
    for probe in probes[model[1]]:
        neg,zero,pos,first,base = summary[model,probe]
        if not neg and base>0:
            print("  CERTIFIED",probe,"positive coefficients",pos,"base",base)
        else:
            print("  failed",probe,"negative coefficients",neg,"first",first,"base sign",(base>0)-(base<0))
```
