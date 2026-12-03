```python
import numpy as np, itertools, math
from collections import Counter
from scipy.optimize import minimize

def pre(n):
    x=np.arange(1<<n)
    bits=(x[:,None]>>np.arange(n))&1
    w=bits.sum(1)
    layers=np.array([w==k for k in range(n+1)],dtype=int)
    chars=1-2*(w[x[:,None]&x[None,:]]%2)
    B=np.array([[(-1)**(j-k)*math.comb(n-k,j-k) if k<=j else 0
                 for k in range(n+1)] for j in range(n+1)])
    D=np.array([[(-1)**(j-k)*math.comb(n-1-k,j-k) if k<=j else 0
                 for k in range(n)] for j in range(n)])
    return x,bits,w,layers,chars,B,D

def probe(n,tables):
    x,bits,w,layers,chars,B,D=pre(n)
    stats=Counter(); best=[0,None]; bestW=[0,None]
    for code in tables:
        F=np.array([(code>>int(i))&1 for i in x])
        spec=chars@F
        sup=x[spec!=0]
        d=max(w[sup],default=0)
        if d==0 or d==n: continue
        masks=tuple(s for s in sup if s and not any(s!=t and (s&t)==s for t in sup))
        A=bits[list(masks)]
        c=B@(layers@F); c[1]-=1
        dc=np.array([D@(layers[:n]@((1-bits[:,i])*(F[x^(1<<i)]-F))) for i in range(n)])
        c=np.trim_zeros(c,'b')
        if len(c)==0:
            roots=np.linspace(.005,.995,51); stats['identity']+=1
        else:
            while len(c)>1 and c[0]==0: c=c[1:]
            while len(c)>1 and sum(c)==0: c=np.cumsum(c)[:-1]
            roots=[z.real for z in np.polynomial.polynomial.polyroots(c)
                   if abs(z.imag)<1e-8 and 0<z.real<1]
        stats['gates']+=1
        for p in roots:
            g=abs(dc@(p**np.arange(n))); stats['samples']+=1
            L=g.sum()/math.sqrt(d)
            if L>best[0]: best[:]=[L,(hex(code),p,g.tolist(),d)]
            # Cheap valid dual bounds from a single mask, or its uniform mixture with the rest.
            if any(np.linalg.norm(g[row==0])<1e-12 for row in A): continue
            q=A.mean(0)
            if sum(g[i]**2/q[i] for i in range(n) if g[i]>1e-10)<=1-1e-7: continue
            res=minimize(lambda r:-g@r,np.ones(n)/math.sqrt(d),
                jac=lambda r:-g,bounds=[(0,1)]*n,
                constraints=[dict(type='ineq',fun=lambda r:1-A@(r*r),jac=lambda r:-2*A*r)],
                method='SLSQP',options={'ftol':1e-11,'maxiter':100})
            gain=g@res.x/max(1,math.sqrt(max(A@(res.x**2))))
            stats['optimized']+=1
            if gain>bestW[0]: bestW[:]=[gain,(hex(code),p,g.tolist(),d,res.x.tolist())]
    print(n,stats,'unweighted',best,'optimized',bestW)

def reps4():
    x,bits,*_=pre(4); perms=[bits[:,p]@(1<<np.arange(4)) for p in itertools.permutations(range(4))]
    seen=set()
    for c in range(65536):
        if c in seen: continue
        F=(c>>x)&1
        for a in perms:
            seen.add(int(F[a]@(1<<x)))
            seen.add(int((1-F[a[::-1]])@(1<<x)))
        yield c
probe(4,reps4())
k=0xe0ecea7f01a8c8f8
probe(6,{sum((((k>>(i^t))&1)^s)<<i for i in range(64)) for t in range(64) for s in range(2)})
```
