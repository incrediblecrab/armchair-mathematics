```python
from fractions import Fraction as F
from itertools import permutations, combinations, product
from functools import reduce, lru_cache
from math import gcd, lcm, sqrt
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

# One simultaneous pullback arrangement for the S4-orbits of quotient
# grids, in the fundamental tetrahedron 0 <= a <= b <= c <= d.
# In particular all THREE opposite-edge optimal seams are present.
def primitive(z):
    g=reduce(gcd,z)
    return tuple(i//g for i in z)

def dot(x,y):
    return sum(i*j for i,j in zip(x,y))

def hull(ps):
    def chain(pts):
        h=[]
        for x,y in pts:
            while len(h)>1:
                (u,v),(s,t)=h[-2:]
                if (s-u)*(y-v)>(t-v)*(x-u): break
                h.pop()
            h.append((x,y))
        return h[:-1]
    ps=sorted(set(ps))
    return chain(ps)+chain(ps[::-1])

def clip(ps,j,c,t):
    out=[]
    for p,q in zip(ps,ps[1:]+ps[:1]):
        a=t*(p[j]-c); b=t*(q[j]-c)
        if a>=0: out.append(p)
        if a*b<0:
            out.append(tuple((a*v-b*u)/(a-b) for u,v in zip(p,q)))
    return out

edge='E'
seeds=[edge,(F(1,2),F(1,2)),(0,0),(F(1,4),0),(F(1,2),0),
       (F(1,4),F(1,4)),(F(1,2),F(1,4)),(1,0),(F(3,4),F(1,4))]
def trial(n):
    corners=[tuple(int(i>=j) for i in range(4)) for j in range(4)]
    planes=set(); forms={}; chart=[]
    def form(z):
        den=lcm(*(F(x).denominator for x in z))
        v=tuple(int(x*den) for x in z)
        key=(v,den)
        if key not in forms:
            forms[key]=len(forms)
            vals=[F(n*dot(v,p),den*sum(p)) for p in corners]
            for i in range(min(vals).__floor__()+1,max(vals).__ceil__()):
                h=primitive(tuple(n*t-i*den for t in v))
                planes.add(min(h,tuple(-u for u in h)))
        return forms[key]
    shadows=[]
    for j,d in enumerate(seeds):
        x=(1,1,-1,-1); s=(1,-1,0,0); w=(0,0,1,-1)
        if d==edge: h,t=x,w
        else:
            k,l=d
            h=tuple(si-k*xi for si,xi in zip(s,x))
            t=tuple(wi-l*xi for wi,xi in zip(w,x))
        shadows.append(hull(list(zip(map(F,h),map(F,t)))))
        for perm in permutations(range(4)):
            chart.append((j,form(tuple(h[i] for i in perm)),form(tuple(t[i] for i in perm))))
    cells=[[(p,15^(1<<i)) for i,p in enumerate(corners)]]
    for j,h in enumerate(sorted(planes)):
        bit=1<<(4+j); nex=[]
        for cell in cells:
            vals=[dot(h,p) for p,_ in cell]
            if min(vals)>=0 or max(vals)<=0:
                nex.append(cell); continue
            pos=[]; neg=[]; eq=[]
            for (p,m),v in zip(cell,vals):
                if v>0: pos.append((p,m,v))
                elif v<0: neg.append((p,m,v))
                else: eq.append((p,m|bit))
            for p,m,u in pos:
                for q,k,v in neg:
                    common=m&k
                    if common.bit_count()>=2:
                        r=primitive(tuple(u*t-v*s for s,t in zip(p,q)))
                        eq.append((r,common|bit))
            nex.append([(p,m) for p,m,_ in pos]+eq)
            nex.append([(p,m) for p,m,_ in neg]+eq)
        cells=nex
    keys={}; I=[]; J=[]; V=[]
    for i,cell in enumerate(cells):
        p=tuple(map(sum,zip(*(v for v,_ in cell))))
        sm=sum(p)
        ids=[n*dot(v,p)//(den*sm) for v,den in forms]
        counts=Counter(keys.setdefault((j,ids[r],ids[t]),len(keys)) for j,r,t in chart)
        I.extend([i]*len(counts)); J.extend(counts); V.extend(counts.values())
    A=csr_matrix((V,(I,J)),shape=(len(cells),len(keys)))
    area=[]; label=[]
    for j,u,v in keys:
        poly=shadows[j]
        for t,h in enumerate((u,v)):
            poly=clip(clip(poly,t,F(h,n),1),t,F(h+1,n),-1)
        a=abs(sum(x*v-y*u for (x,y),(u,v) in zip(poly,poly[1:]+poly[:1])))/2
        assert a>0
        area.append(24*a); label.append(j)
    print("grid",n,"planes",len(planes),"regions/columns",A.shape,flush=True)
    for universal in [True,False]:
        price=[1.]
        for k,l in seeds[1:]:
            price.append(float(1/(max(F(1,2),k)+max(F(1,2),l))) if universal
                         else 1/sqrt(.5+float(k*k+l*l)))
        c=np.array([float(a)*price[j] for j,a in zip(label,area)])
        opt=linprog(c,A_ub=-A,b_ub=-np.ones(len(cells)),bounds=(0,None),method='highs-ds')
        assert opt.success,opt.message
        byseed=np.bincount(label,weights=c*opt.x,minlength=len(seeds))
        print("  universal" if universal else "  regular","fractional",opt.fun,
              "cost by chart",np.round(byseed,5).tolist(),flush=True)
for n in [2,4,6,8]:
    trial(n)
```
