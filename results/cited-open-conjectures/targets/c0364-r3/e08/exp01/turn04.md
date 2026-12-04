```python
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

# Give the 17 conjugates by parameters rather than by a list of digit strings.
# Use half-size boundaries; put the partition with two leading 2s first
# whenever present (LR is symmetric in the two inner partitions).
cases = []
for n in (9, 10):
    for q in range(1, (n-1)//2+1):
        p = n-1-q
        cases.append(("A", (2,)+(1,)*p, (2,)+(1,)*q, (3,2)+(1,)*(n-2), 1))
for p in range(1, 7):
    q = 7-p
    cases.append(("B", (2,2)+(1,)*p, (2,)+(1,)*q, (3,2,2)+(1,)*6, 1))
for q in range(2, 5):
    p = 9-q
    cases.append(("C", (2,)+(1,)*p, (2,)+(1,)*q, (3,2,2)+(1,)*6, 2))
assert len(cases) == 17

def tableaux(a, mu, v, t):
    n = len(v)
    a = tuple(t*x for x in a) + (0,)*(n-len(a))
    cells = [(r,c) for r in range(n) for c in range(t*v[r],a[r],-1)]
    pos = {p:i for i,p in enumerate(cells)}
    nb = [(pos.get((r-1,c),-1),pos.get((r,c+1),-1),min(r+1,len(mu))) for r,c in cells]
    used, w = [0]*len(mu), [0]*len(cells)
    def visit(i):
        if i == len(w):
            yield tuple(w)
            return
        above,right,hi = nb[i]
        lo = 1 if above < 0 else w[above]+1
        if right >= 0:
            hi = min(hi,w[right])
        for z in range(lo,hi+1):
            if used[z-1] == t*mu[z-1] or (z>1 and used[z-1] == used[z-2]):
                continue
            used[z-1] += 1
            w[i] = z
            yield from visit(i+1)
            used[z-1] -= 1
    return cells, list(visit(0))

def hive(a, n, t, cells, word):
    x = [[0]*(n+1) for _ in range(n)]
    for (r,c),z in zip(cells,word):
        x[r][z] += 1
    return {(i,j): t*sum(a[:j])+sum(sum(row[:i+1]) for row in x[:j])
            for j in range(n+1) for i in range(j+1)}

def rank_mod(A,p=1009):
    A=A.copy()%p
    k=0
    for j in range(A.shape[1]):
        hits=np.flatnonzero(A[k:,j])
        if not len(hits):
            continue
        i=k+hits[0]
        A[[k,i]]=A[[i,k]]
        A[k]=(A[k]*pow(int(A[k,j]),-1,p))%p
        A[k+1:]=(A[k+1:]-A[k+1:,j,None]*A[k])%p
        k+=1
    return k

results=Counter()
for tag,a,mu,v,b in cases:
    n,q=len(v),len(mu)-1
    cells,half=tableaux(a,mu,v,1)
    predicted=[(1,)+tuple(range(1,q+2)),
               tuple(range(1,b+2))+(1,)+tuple(range(b+2,q+2))]
    assert sorted(half)==sorted(predicted)
    F,G=[hive(a,n,1,cells,word) for word in predicted]
    H={p:F[p]+G[p] for p in F}
    cells2,base=tableaux(a,mu,v,2)
    assert {tuple(hive(a,n,2,cells2,u).values()) for u in base} == {
        tuple(2*z for z in F.values()), tuple(H.values()),tuple(2*z for z in G.values())}
    inside={p:k for k,p in enumerate(p for p in F if 0<p[0]<p[1]<n)}
    tight=[]
    end_support=[False,False]
    for i,j in F:
        for (u,y),(w,z) in [((1,0),(1,1)),((1,1),(0,1)),((0,1),(-1,0))]:
            pp=((i+u,j+y),(i+w,j+z),(i,j),(i+u+w,j+y+z))
            if not all(p in H for p in pp):
                continue
            sl=[h[pp[0]]+h[pp[1]]-h[pp[2]]-h[pp[3]] for h in (F,G)]
            assert min(sl)>=0
            if sl==[0,0]:
                row=[0]*len(inside)
                for p,c in zip(pp,(1,1,-1,-1)):
                    if p in inside: row[inside[p]]+=c
                tight.append(row)
            elif min(sl)==0:
                end_support[sl.index(0)]=True
    B=np.asarray(tight,dtype=int)
    r=rank_mod(B)
    assert len(inside)-r==1 and all(end_support)
    lp=linprog(np.ones(len(B)),A_eq=B.T,b_eq=np.zeros(len(inside)),bounds=(1,None),method="highs")
    assert lp.success
    y=[Fraction(float(z)).limit_denominator(10000) for z in lp.x]
    den=lcm(*(x.denominator for x in y))
    Y=np.array([int(x*den) for x in y],dtype=object)
    assert min(Y)>0 and all(B.T.astype(object)@Y==0)
    results[tag,n,q if tag=="A" else 0,len(inside),r]+=1
print("family, rank n, q (0 means pooled), interior coordinates, certified tight rank: number")
for key,m in sorted(results.items()):
    print(key,m)
print("All 17: exhaustive half-scale words verified; base hives exactly 2F,F+G,2G;",
      "F+G is integral relative interior; both endpoints have supporting rhombi.")
```
