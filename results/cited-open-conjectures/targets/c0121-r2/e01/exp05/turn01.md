```python
from itertools import combinations
from collections import Counter
import sympy as S
import numpy as np

# Verify the marker substitution against Ptolemy in an explicit octagon.
x = S.symbols("x1:6")
s,t,w,z = S.symbols("s t w z")
def P(l,r):
    L,R = (1+z)**l,(1+w)**r
    return (1+s*L)*(1+t*R) + s*t*z*w*L*R
types = [(1,0),(0,1),(1,1)]
polys = [P(*p) for p in types]
seed = [(0,2),(2,7),(3,7),(3,6),(4,6)]
target = [(1,4),(0,5),(1,5)]
D = {(i,i+1):S.Integer(1) for i in range(7)}
D[0,7] = S.Integer(1)
D.update(zip(seed,x))
while any(e not in D for e in target):
    size = len(D)
    for a,b,c,d in combinations(range(8),4):
        sides = [(a,b),(c,d),(a,d),(b,c)]
        if all(e in D for e in sides):
            for e,f in [((a,c),(b,d)),((b,d),(a,c))]:
                if e in D and f not in D:
                    D[f] = S.cancel((D[a,b]*D[c,d]+D[a,d]*D[b,c])/D[e])
    assert len(D)>size
sub = {s:1/(x[0]*x[2]),t:1/(x[2]*x[4]),w:x[3],z:x[1]}
for idx,(e,p) in enumerate(zip(target,polys)):
    pref = x[2]/(x[1]*x[3]) * (x[4] if idx==0 else x[0] if idx==1 else 1)
    assert S.cancel(D[e]-pref*p.subs(sub)) == 0
print("Ptolemy verified:",seed,target,flush=True)

terms = [S.Poly(p,s,t,w,z).terms() for p in polys]
limit = 16
assert 13**limit < 2**63  # even the sum of coefficients fits
def extend(A,h):
    sizes = tuple(max(m[d] for m,_ in terms[h]) for d in range(4))
    B = np.zeros(tuple(n+r for n,r in zip(A.shape,sizes)),dtype=np.int64)
    for m,coef in terms[h]:
        B[tuple(slice(k,k+n) for k,n in zip(m,A.shape))] += int(coef)*A
    return B

stats = Counter()
best = {}
def check(A,abc):
    N = sum(abc)
    stats['products'] += 1
    bn,bd,info = best.get(N,(0,0,None))
    for (i,j,k),row in zip(np.ndindex(A.shape[:-1]),A.reshape(-1,A.shape[-1])):
        u = row.tolist()
        hi = len(u)-1
        while hi>=0 and not u[hi]: hi-=1
        if hi<0: continue
        lo = 0
        while not u[lo]: lo+=1
        v = u[lo:hi+1]
        stats['nonempty rows'] += 1
        stats['interior triples'] += max(0,len(v)-2)
        if 0 in v:
            print("GAP",abc,(i,j,k),lo,v,flush=True)
            raise SystemExit
        for q,(l,m,r) in enumerate(zip(v,v[1:],v[2:]),lo+1):
            num,den = m*m,l*r
            if num < den:
                print("NEGATIVE",abc,(i,j,k),q,num-den,"row start",lo,v,flush=True)
                raise SystemExit
            if not bd or num*bd < bn*den:
                bn,bd,info = num,den,(abc,(i,j,k),q,(l,m,r))
    if bd: best[N] = bn,bd,info

def visit(A,abc,first):
    check(A,abc)
    if sum(abc)==limit: return
    for h in range(first,3):
        v = list(abc)
        v[h]+=1
        visit(extend(A,h),tuple(v),h)
visit(np.ones((1,1,1,1),dtype=np.int64),(0,0,0),0)
print("All passed:",dict(stats))
for N in (2,4,8,12,16):
    u,v,info = best[N]
    print("N",N,"minimum positive-interior ratio",S.Rational(u,v),"at",info)
```
