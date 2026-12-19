```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
from itertools import product, permutations, combinations_with_replacement
from math import comb
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def fibres(n):
    return [(a,b,n-a-b) for a in range(n+1) for b in range(n-a+1)]

def mul(x,y):
    a,b=x; c,d=y
    return a*c-b*d,a*d+b*c-b*d

def coeff(p):
    v=[(1,0)]
    for count,z in zip(p,[(1,0),(0,1),(-1,-1)]):
        for _ in range(count):
            v.append((0,0))
            for i in range(len(v)-1,0,-1):
                a,b=mul(z,v[i-1])
                v[i]=(v[i][0]+a,v[i][1]+b)
    return v

# A marked nine of affine rank 7 has just the all-ones affine
# dependency. At affine rank 6 it has one more, u. Up to changing its
# representative, u is classified by its unordered triple of fibre sizes.
# Its evaluation code is the orthogonal complement of these dependencies.
words=np.array(list(product(range(3),repeat=9)),dtype=np.int16)
words=words[words.sum(axis=1)%3==0]
wordshapes=np.sort(np.stack([(words==i).sum(axis=1) for i in range(3)],axis=1),axis=1)
shapes=sorted({tuple(sorted(p)) for p in fibres(9) if (p[1]-p[2])%3==0})
shapeid={p:i for i,p in enumerate(shapes)}
sid=np.array([shapeid[tuple(p)] for p in wordshapes])
def marginals(r):
    ans={}
    for utype in [None]+shapes:
        a=7 if utype is None else 6
        if a>r or utype in [(0,0,9),(0,3,6)]: continue
        take=np.ones(len(words),bool) if utype is None else (
            words@np.repeat(np.arange(3,dtype=np.int16),utype)%3==0)
        counts=np.bincount(sid[take],minlength=len(shapes))*3**(r-a)
        counts[shapeid[(0,0,9)]]-=3
        assert np.all(counts%6==0)
        ans["free" if utype is None else "".join(map(str,utype))]=counts//6
    return ans

def experiment(r,limit):
    start=monotonic()
    n=2*r+3; L=18+n; d=(3**r-1)//2
    P=sorted(u for u in fibres(9) if (u[1]-u[2])%3==0)
    T=sorted(fibres(n)); perm=list(permutations(range(3)))
    images={p:[tuple(p[k] for k in s) for s in perm] for p in P+T}
    profiles=[(p,q,t) for i,p in enumerate(P) for q in P[i:] for t in T
              if not any((min(a,b),max(a,b),c)<(p,q,t)
                         for a,b,c in zip(images[p],images[q],images[t]))]
    rows=[(i,j,K-i-j) for K in (3,21) for i in range(10)
          for j in range(i,10) if 0<=K-i-j<=n]
    desc=rows+[("mark",s) for s in shapes]+[("ordered-equal-pairs",)]
    V={p:coeff(p) for p in P+T}
    # Integer equations H x = rhs. Last row has an additional variable
    # m, the number of doubled sites; its coefficient is -2*3^r.
    H=np.zeros((len(desc),len(profiles)),np.int64)
    rhs0=[2*comb(9,i)*comb(9,j)*comb(n,h) for i,j,h in rows]
    for k,(p,q,t) in enumerate(profiles):
        for v,(i,j,h) in enumerate(rows):
            x=mul(V[p][i],V[q][j]); y=mul(V[p][j],V[q][i])
            a,b=mul((x[0]+y[0],x[1]+y[1]),V[t][h])
            H[v,k]=b-2*a
        for z in [p,q]:
            H[len(rows)+shapeid[tuple(sorted(z))],k]+=1
        a,b,c=map(sum,zip(p,q,t))
        H[-1,k]=2*(a*a+b*b+c*c-a*b-b*c-c*a-L)
    types=marginals(r)
    print("rank",r,"nine shapes",shapes,"exact directional marginals",
          {k:v.tolist() for k,v in types.items()},flush=True)
    pairs=list(combinations_with_replacement(types,2))
    if r==7: pairs.sort(key=lambda t:(-t.count("free"),t))
    for ta,tb in pairs:
        remaining=limit-(monotonic()-start)
        if remaining<4: break
        mg=types[ta]+types[tb]
        rhs=np.array(rhs0+mg.tolist()+[-L*(L-1)],dtype=np.int64)
        keep=np.ones(len(profiles),bool)
        for k,m in enumerate(mg):
            if m==0: keep&=(H[len(rows)+k]==0)
        Q=H[:,keep]
        mcol=np.zeros(len(desc),np.int64); mcol[-1]=-2*3**r
        scl=np.maximum(1,np.maximum(np.max(abs(Q),axis=1),abs(rhs)))
        A=np.column_stack((Q,mcol))/scl[:,None]
        # All positive artificial residuals must disappear for feasibility.
        I=np.eye(len(desc))
        lp=linprog(np.r_[np.zeros(A.shape[1]),np.ones(2*len(desc))],
            A_eq=np.column_stack((A,I,-I)),b_eq=rhs/scl,
            bounds=[(0,None)]*Q.shape[1]+[(0,L//2)]+[(0,None)]*(2*len(desc)),
            method="highs-ds",options={"time_limit":min(13.,remaining-1)})
        if not lp.success:
            print(ta,tb,lp.message,flush=True); continue
        if lp.fun<1e-8:
            x=lp.x[:Q.shape[1]]
            idx=np.flatnonzero(keep)[np.argsort(-x)[:3]]
            print(ta,tb,"numerically survives","doubles",round(lp.x[Q.shape[1]],4),
                  "heaviest profiles",[(profiles[i],round(float(z),3))
                  for i,z in zip(idx,sorted(x,reverse=True)[:3])],flush=True)
        else:
            w=np.array([round(10**16*float(y)/int(s))
                        for y,s in zip(lp.eqlin.marginals,scl)],dtype=object)
            price=w@Q.astype(object); mp=int(w@mcol.astype(object))
            left=int(w@rhs.astype(object)); top=int(max(price))
            gap=left-d*top-(L//2)*max(0,mp)
            print(ta,tb,"exact left/max-column/double-price/gap",left,top,mp,gap,
                  "certificate" if gap>0 else "uncertified",
                  [(i,int(z)) for i,z in enumerate(w) if z] if gap>0 else [],
                  flush=True)

for r,budget in [(7,143),(6,143)]:
    experiment(r,budget)
```
