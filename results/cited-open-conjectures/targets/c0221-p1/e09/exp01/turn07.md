```python
from functools import lru_cache, reduce
from itertools import product
from collections import defaultdict
import sympy as S

@lru_cache(None)
def comp(n,d):
    if n==1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(n-1,d-i))

n=5
r=(0,1,1,1,1)
B=2
def orbit(t,b):
    return ((b[0],t[0]),)+tuple(sorted(zip(b[1:],t[1:])))
cols=[(t,b) for t in comp(n,3) for b in comp(n,B)
      if all(t[j]<=r[j]+2*b[j] for j in range(n))]
orbits=sorted({orbit(t,b) for t,b in cols})
ix={a:i for i,a in enumerate(orbits)}
q=S.symbols('q')
rows=defaultdict(lambda: [0]*len(ix))
sep=[0]*len(ix)
for t,b in cols:
    c=ix[orbit(t,b)]
    for j in range(n):
        for k in range(1,b[j]+1):
            h=r[j]+2*(b[j]-k)
            bb=b[:j]+(b[j]-k,)+b[j+1:]
            if k==1 and bb==(1,0,0,0,0) and t[j]==3:
                sep[c]+=1+q*h
            for s in range(min(t[j],2*k)+1):
                if t[j]-s>h: continue
                tt=t[:j]+(t[j]-s,)+t[j+1:]
                rows[k,s,tt,bb][c]+=1+q*h

A=S.Matrix(list(dict.fromkeys(tuple(row) for row in rows.values())))
a=A.subs(q,0)
l=A.diff(q)
v=S.Matrix([sep])
print("S4-fixed block: columns",len(orbits),"distinct physical rows",A.rows,
      "classical rank",a.rank(),"rank with unrestricted (k,s)=(1,3) row",
      a.col_join(v.subs(q,0)).rank(),flush=True)
for degree in range(6):
    M=S.zeros((degree+2)*A.rows,(degree+1)*A.cols)
    for i in range(degree+1):
        cs=slice(i*A.cols,(i+1)*A.cols)
        M[i*A.rows:(i+1)*A.rows,cs]=a
        M[(i+1)*A.rows:(i+2)*A.rows,cs]=l
    candidates=[]
    for h in M.nullspace():
        if not (v.subs(q,0)*h[:A.cols,:])[0]: continue
        den=S.ilcm(*[z.q for z in h])
        h=h*den
        f=sum((q**i*h[i*A.cols:(i+1)*A.cols,:] for i in range(degree+1)),
              S.zeros(A.cols,1))
        terms=[(o,S.factor(z)) for o,z in zip(orbits,f) if z!=0]
        candidates.append((len(terms),sum(abs(int(z)) for z in h),terms,f))
    if candidates:
        _,_,terms,f=min(candidates,key=lambda x:x[:2])
        assert all(S.expand(z)==0 for z in A*f)
        print("degree",degree,"extra harmonic (orbit represented by sorted (b,t) pairs, zero column first):",
              terms,"forbidden row value",S.factor((v*f)[0]),flush=True)
        break
```
