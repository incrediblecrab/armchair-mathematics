```python
from functools import lru_cache
from itertools import product
from math import comb,isqrt

# Extract a short arithmetic certificate for width 5. Pad a compressed
# packing to its upper-bound arity N: no terminal-column condition needed.
# Look for a single type of literal whose per-column capacity cannot pay
# its total, or a small integer linear combination of incidence demands.
@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
def cap(rows):
    E=sum(c*p*m for p,m,c in rows)
    return max(5,(1+isqrt(1+8*E))//2)
def possible(rows,n):
    n=min(n,cap(rows))
    return all(sum(c*C(n-p-m,k-m) for p,m,c in rows)<=C(n,k) for k in range(n+1))
def rows_for(a,b,c,A,B,plus):
    X=(a,b,c)
    return [(5-i,i,X[i]-A[i]-B[i]) for i in range(3)]+(
        [(4-i,i,A[i]) for i in range(3)] if plus else
        [(5-i,i-1,B[i]) for i in (1,2)])
def cols(a,b,c,n):
    for a0,b1 in product(range(a+1),range(min(1,b)+1)):
        for a1 in range(b-b1+1):
            for a2 in range(c+1):
                for b2 in range(c-a2+1):
                    A=(a0,a1,a2);B=(0,b1,b2)
                    if all(possible(rows_for(a,b,c,A,B,s),n-1) for s in (False,True)):
                        yield (a0,a1,a2,b1,b2)
def sep(ts,rhs,n):
    # First try an extremely sparse direction.
    for l1 in range(1,8):
        def walk(v,k):
            if len(v)==5:
                if k==0:yield v
                return
            for i in range(-k,k+1):
                yield from walk(v+(i,),k-abs(i))
        for v in walk((),l1):
            g=sum(i*j for i,j in zip(v,rhs))
            m=max(sum(i*j for i,j in zip(v,t)) for t in ts)
            if g>n*m:return (v,m,g)
for a in (0,1):
    for b in range(6 if a else 10):
        c=26-3*a-2*b
        rows=[(5,0,a),(4,1,b),(3,2,c)]
        n=cap(rows)
        if not possible(rows,n):
            k=next(k for k in range(n+1) if sum(v*C(n-p-m,k-m) for p,m,v in rows)>C(n,k))
            print((a,b,c),"single layer",n,k)
            continue
        ts=list(cols(a,b,c,n))
        rhs=(5*a,4*b,3*c,b,2*c)
        print((a,b,c),"N",n,"#types",len(ts),"certificate",sep(ts,rhs,n) if ts else "empty",
              "types" if len(ts)<15 else "",ts if len(ts)<15 else "",flush=True)
```
