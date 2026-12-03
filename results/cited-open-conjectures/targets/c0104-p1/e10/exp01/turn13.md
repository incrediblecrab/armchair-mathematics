```python
from collections import Counter
from itertools import combinations
from math import comb, factorial
from time import monotonic

# Independent of the spectral expansion: compute every minor on a finite
# column pool directly in Z[b]/(b^5), sharing all its Laplace subminors.
# Recover the entire x-polynomial, not its signs at sample points.
def interpolate(vals):
    n = len(vals)
    dif = vals[:]
    newton = []
    fac = 1
    for d in range(n):
        if d:
            fac *= d
        q, rem = divmod(dif[0], fac)
        assert not rem
        newton.append(q)
        dif = [v-u for u,v in zip(dif,dif[1:])]
    p = []
    for d in reversed(range(n)):
        p = [a-d*b for a,b in zip([0]+p,p+[0])]
        p[0] += newton[d]
    return p

def run(pool, tag):
    m = len(pool)
    N = m-1+max(pool)
    bound = sum(pool)+comb(m,2)-4
    facts = [factorial(i) for i in range(m+1)]
    plans = []
    data = {}
    consecutive = set()
    many_sizes = set()
    for r in range(1,m+1):
        layer = []
        for inds in combinations(range(m),r):
            J = tuple(pool[i] for i in inds)
            mask = sum(1<<i for i in inds)
            S = sum(J)+comb(r,2)
            terms = tuple((mask^(1<<l),r-1+pool[l],1-2*((r-1-t)&1))
                          for t,l in enumerate(inds))
            layer.append((mask,terms))
            data[mask] = (J,S,[])
            if J[-1]-J[0]==r-1:
                consecutive.add(mask)
            if len({j-i for i,j in enumerate(J) if j>i})>=3:
                many_sizes.add(mask)
        plans.append(layer)

    for x in range(max(0,bound)+1):
        P = [(1,0,0,0,0)]
        for n in range(1,N+1):
            a,b,c,d,e = x,0,0,0,0
            for h in range(1,n):
                u,v = x+h,n-h
                a,b,c,d,e = u*a,u*b+v*a,u*c+v*b,u*d+v*c,u*e+v*d
            P.append((a,b,c,d,e))
        dp = {0:(1,0,0,0,0)}
        for layer in plans:
            nxt = {}
            for mask,terms in layer:
                A=B=C=D=E=0
                for previous,n,sign in terms:
                    a,b,c,d,e = dp[previous]
                    u,v,w,y,z = P[n]
                    A += sign*a*u
                    B += sign*(a*v+b*u)
                    C += sign*(a*w+b*v+c*u)
                    D += sign*(a*y+b*w+c*v+d*u)
                    E += sign*(a*z+b*y+c*w+d*v+e*u)
                nxt[mask] = (A,B,C,D,E)
                J,S,vals = data[mask]
                if x<=S-4:
                    vals.append(E)
                elif S<4:
                    assert E==0
            dp = nxt

    lists = Counter()
    signs = Counter()
    support_exceptions = []
    witness = None
    smallest_new = None
    for mask,(J,S,vals) in data.items():
        r=len(J)
        p=interpolate(vals) if vals else []
        # Coefficients with x-degree beyond S-4 vanish by homogeneity.
        buckets = ["all", "rank "+str(r)]
        if mask in many_sizes: buckets.append("at least three positive part sizes")
        if mask in consecutive: buckets.append("consecutive")
        for b in buckets:
            lists[b]+=1
        nz = set()
        for k,c in enumerate(p):
            deg_a=S-4-k
            for b in buckets:
                signs[b,(c>0)-(c<0)]+=1
            if deg_a>=4:
                signs["not excluded by cubic bound",(c>0)-(c<0)]+=1
                if c>0 and (smallest_new is None or c<smallest_new[0]):
                    smallest_new=(c,J,(k,deg_a,4))
            if c: nz.add(k)
            if c<0 and witness is None:
                witness=(tuple(range(r)),J,(k,deg_a,4),c)
        expected=set(range(r-int(J[0]==0),min(sum(J),S-4)+1))
        if nz!=expected and len(support_exceptions)<5:
            support_exceptions.append((J,sorted(expected-nz),sorted(nz-expected)))
        if J in ((1,2,3),(1,3,5)):
            print("cross-check",J,[(k,c) for k,c in enumerate(p) if c],flush=True)

    print("pool",tag,pool,"lists by rank",[lists["rank "+str(r)] for r in range(1,m+1)],
          "coefficient signs (+,0,-), counting 0<=deg_x<=S-4:",
          {b:(lists.get(b),tuple(signs[b,s] for s in (1,0,-1)))
           for b in ("all","consecutive","at least three positive part sizes",
                     "not excluded by cubic bound")},
          "support exceptions (first five)",support_exceptions,
          "smallest positive with a-degree >=4",smallest_new,
          "first actual witness",witness,flush=True)
    return witness

start=monotonic()
for tag,pool in [
    ("dense",tuple(range(13))),
    ("three separated clusters",(4,5,6,13,14,15,28,29,30)),
    ("long consecutive run after a gap",(0,1,18,19,20,21,22,23,24,25)),
    ("alternating gaps",(2,3,8,9,16,17,26,27,38,39)),
]:
    if run(pool,tag) is not None or monotonic()-start>200:
        break
```
