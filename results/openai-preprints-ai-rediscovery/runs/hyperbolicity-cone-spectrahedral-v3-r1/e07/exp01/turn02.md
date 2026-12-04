```python
import itertools as it, math
import sympy as S
def setup(k):
    E=[tuple(int(i==j) for j in range(3)) for i in range(3)]
    def plus(a,b): return tuple(x+y for x,y in zip(a,b))
    def mons(n): return [(i,j,n-i-j) for i in range(n+1) for j in range(n-i+1)]
    blocks={}
    for i,a in it.product(range(3),mons(k)):
        if a[i]+a[(i+1)%3]:
            key=tuple(t%2 for t in plus(E[i],a))
            blocks.setdefault(key,[]).append((i,a))
    unknown=[]; matrices=[]; lhs={}; rhs={}; rows=[]
    def idx(i,j,a,b): return tuple(sorted((i,j))),tuple(sorted((a,b)))
    for B in blocks.values():
        M=S.zeros(len(B))
        for l,(i,a) in enumerate(B):
            for m,(j,b) in enumerate(B[:l+1]):
                z=S.Symbol('u'+str(len(unknown))); unknown.append(z)
                M[l,m]=M[m,l]=z
                h=idx(i,j,a,b)
                lhs[h]=lhs.get(h,0)+(1 if l==m else 2)*z
        rows.extend(M*S.ones(len(B),1))
        matrices.append(M)
    for g in mons(k-1):
        w=math.factorial(k-1)//math.prod(math.factorial(t) for t in g)
        for i in range(3):
            a=plus(g,E[i])
            for j in [i,(i-1)%3]:
                h=idx(j,j,a,a); rhs[h]=rhs.get(h,0)+w
            for j in range(i):
                h=idx(i,j,a,plus(g,E[j]));rhs[h]=rhs.get(h,0)-2*w
    eq=[lhs.get(h,0)-rhs.get(h,0) for h in lhs.keys()|rhs.keys()]+rows
    sol=S.linsolve(eq,unknown)
    if not sol: return list(blocks.values()),None,None
    su=dict(zip(unknown,next(iter(sol))))
    M=[m.xreplace(su) for m in matrices]
    free=sorted(set.union(*(m.free_symbols for m in M)),key=str)
    return list(blocks.values()),M,free
for k in (1,2,3):
    B,M,f=setup(k)
    print(k,'inconsistent' if M is None else len(f))
    if k==2 and M:
        for b,m in zip(B,M): print(b,m)
```
