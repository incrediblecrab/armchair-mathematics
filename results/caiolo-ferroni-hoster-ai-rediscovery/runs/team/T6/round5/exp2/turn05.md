```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import permutations
from math import comb
from sympy import ZZ, primerange
from sympy.polys.rings import ring

R,Q,P = ring("Q,P", ZZ)

def gamma(r,a):
    counts = [Counter() for _ in range(3)]
    for w in permutations(range(r)):
        S = [i for i in range(r-1) if w[i]<w[i+1]]
        if r-2 in S or any(v==u+1 for u,v in zip(S,S[1:])):
            continue
        i = sum(w[u]>w[v] and w[v]<a for v in range(r) for u in range(v))
        j = sum(w[u]>w[v] and w[v]>=a for v in range(r) for u in range(v))
        counts[len(S)][i,j] += 1
    return [R.from_dict(dict(c)) for c in counts]

def evaluate(f,q,p):
    return sum(int(c)*q**i*p**j for (i,j),c in f.items())

def ray(f):
    v=Counter()
    for (i,j),c in f.items():
        v[2*i+j]+=int(c)
    return {i:c for i,c in v.items() if c}

def fixed_p(f,p):
    v=Counter()
    for (i,j),c in f.items():
        v[i]+=int(c)*p**j
    return {i:c for i,c in v.items() if c}

def limit(n,d):
    i,j=max(n),max(d)
    assert i<=j
    return Fraction(n[i],d[j]) if i==j else Fraction(0)

def translate(f,origin):
    out=[0]*(max(f,default=0)+1)
    for i,c in f.items():
        for j in range(i+1):
            out[j]+=c*comb(i,j)*origin**(i-j)
    return out

def tail_q(f,p,origin):
    v=translate(fixed_p(f,p),origin)
    return v[0]>0 and min(v)>=0

def tail_p(f,origin):
    # Coefficients after Q=p^2+u and p=origin+v.
    rows=defaultdict(Counter)
    for (i,j),c in f.items():
        for k in range(i+1):
            rows[k][j+2*(i-k)] += int(c)*comb(i,k)
    return (evaluate(f,origin**2,origin)>0
            and all(min(translate(row,origin))>=0 for row in rows.values()))

for r in (5,6):
    for a in range(1,r-1):
        A,B,C=gamma(r,a)
        n,d=4*A*C,B**2
        ray_limit=limit(ray(n),ray(d))
        candidates=[(ray_limit,("p->infty","s=2"))]
        for prime in primerange(2,64):
            p=int(prime)
            candidates.append((limit(fixed_p(n,p),fixed_p(d,p)),(p,"s->infty")))
            for s in range(2,9):
                q=p**s
                candidates.append((Fraction(evaluate(n,q,p),evaluate(d,q,p)),(p,s)))
        bound=max(x for x,_ in candidates)
        gap=bound.numerator*d-bound.denominator*n
        proof=None
        for p0 in (2,3,4,5,6,8,12,16,24,32,64,96):
            if not tail_p(gap,p0):
                continue
            cutoffs=[]
            for prime in primerange(2,p0):
                p=int(prime)
                for s0 in range(2,16):
                    if tail_q(gap,p,p**s0):
                        vals=[evaluate(gap,p**s,p) for s in range(2,s0)]
                        assert min(vals,default=0)>=0
                        cutoffs.append((p,s0,[s for s,x in enumerate(vals,2) if x==0]))
                        break
                else:
                    break
            else:
                proof=(p0,cutoffs)
                break
        print("shape",(a,r-a),"candidate sharp sup for genuine extensions",bound,
              "p->infty with s=2",ray_limit,
              "witnesses",[w for x,w in candidates if x==bound],
              "certificate (uniform p threshold, (smaller prime,s cutoff,equalities))",proof,
              flush=True)
```
