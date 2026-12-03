```python
# Test a stronger, row-local obstruction, including arities five and six.
# This is an exploratory floating LP; actual Boolean gates are included in its relaxation.
import itertools, math
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from math import comb

def local_max(B, masks, o):
    A,D = np.maximum(0,B)
    # variable t = input gain weight of the biased type / that of the fair type
    tests = [0.,math.inf]
    for a,b in masks:
        if b*A: tests.append(3*a*D/(4*b*A))
        for c,d in masks:
            if d!=b and (a-c)/(d-b)>0:
                tests.append(math.sqrt(.75*(a-c)/(d-b)))
    best=0.
    for t in tests:
        if math.isinf(t):
            den=max(b for a,b in masks)*4/3
            num=D**2
        else:
            den=max(a+4/3*b*t*t for a,b in masks)
            num=(A+D*t)**2
        if den>0: best=max(best,num/(den*(1-.25*o)))
    return best

def profiles(u,m):
    for seq in itertools.combinations_with_replacement(range(-1,m+1),u+1):
        I=seq[::-1]
        if I[0]<int(m>0) or (u and I[1]<0) or I[u]==m: continue
        masks=[(a,b) for a,b in enumerate(I) if b>=0 and (a==u or b>I[a+1])]
        yield I,masks

def projections(u,m,j):
    ns=(u,m-j,j)
    pts=list(itertools.product(*(range(s+1) for s in ns)))
    E=np.array([math.prod(comb(s,k) for s,k in zip(ns,p))*3**(m-p[1]-p[2])
                /2**(u+2*m) for p in pts])
    G=np.array([[4*(a-u/2),16/3*(b-c-(m-2*j)/4)] for a,b,c in pts]).T*E
    # Finite differences of layer averages vanish off the type-count ideal.
    V=np.array([[(-1)**(sum(a)-sum(b))*math.prod(comb(k,l) for k,l in zip(a,b))
                  if all(l<=k for k,l in zip(a,b)) else 0 for b in pts] for a in pts])
    for I,M in profiles(u,m):
        eq=np.vstack((E,V[[b+c>I[a] for a,b,c in pts]]))
        for o in (0,1):
            rhs=np.zeros(len(eq)); rhs[0]=(2-o)/4
            def oracle(x,y):
                rr=linprog(-x*G[0]-y*G[1],A_eq=eq,b_eq=rhs,bounds=(0,1),method='highs')
                assert rr.success, rr.message
                return G@rr.x
            # Find all exposed corners of the upper-right hull, with arbitrary ties allowed.
            R=oracle(1,0); L=oracle(0,1)
            vertices=[R,L]; stack=[(R,L)]
            while stack:
                r,l=stack.pop()
                dx,dy=r[0]-l[0],l[1]-r[1]
                if min(dx,dy)<1e-8: continue
                z=oracle(dy,dx)
                if (dy*(z[0]-r[0])+dx*(z[1]-r[1]))>1e-8*(dx+dy):
                    vertices.append(z); stack.extend(((r,z),(z,l)))
            # Clipping negative coordinates only increases this upper bound.
            v=max((local_max(b,M,o),tuple(b)) for b in vertices)
            yield v,(u,m,j,o,I,M)

for k in range(1,7):
    count=Counter(); worst=(0,None); examples=[]
    for u in range(k+1):
        for j in range(k-u+1):
            for (val,B),ctx in projections(u,k-u,j):
                count["LP hulls"]+=1
                if val>worst[0]: worst=val,(B,ctx)
                if val>1+1e-7:
                    count["locally inconclusive"]+=1
                    if len(examples)<2:examples.append((val,B,ctx))
    print(k,dict(count),"largest local squared ratio",worst,"examples",examples,flush=True)
```
