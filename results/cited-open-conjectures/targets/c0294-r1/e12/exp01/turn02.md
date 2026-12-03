```python
from itertools import combinations, combinations_with_replacement
from math import comb
from fractions import Fraction as F
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Replay template pricing. The residual digraph contains only reversible arcs.
# A reversal along a path transfers one unit of outdegree between its ends.
E=[(u,v) for u,v in combinations(range(20),2) if u//4!=v//4]
def pricing(rows):
    a=[]; b=[]
    for h,l,r,x in rows:
        a.extend([1]*(h+l)+[0]*(r+x))
        b.extend([1]*h+[0]*l+[1]*r+[0]*x)
    D=[0]*20; adj=[0]*20
    for u,v in E:
        uv=not(a[u] and b[v]); vu=not(a[v] and b[u])
        assert uv or vu
        i,j=(u,v) if uv and (not vu or (v//4-u//4)%5 in (1,2)) else (v,u)
        D[i]+=1
        if uv and vu: adj[i]|=1<<j
    while True:
        order=sorted(range(20),key=D.__getitem__)
        for s in reversed(order):
            low=sum(1<<v for v in order if D[v]+2<=D[s])
            if not low: break
            layers=[1<<s]; seen=layers[0]
            while True:
                z=layers[-1]; nxt=0
                while z:
                    m=z&-z; z-=m; nxt|=adj[m.bit_length()-1]
                nxt &= ~seen
                if not nxt or nxt&low: break
                seen|=nxt; layers.append(nxt)
            if not nxt: continue
            z=nxt&low; t=(z&-z).bit_length()-1; v=t
            for z in reversed(layers):
                while z:
                    m=z&-z; z-=m; u=m.bit_length()-1
                    if adj[u]>>v&1: break
                else: raise AssertionError
                adj[u]^=1<<v; adj[v]|=1<<u; v=u
            assert v==s
            D[s]-=1; D[t]+=1
            break
        else: break
        if not low: break
    return tuple(sum(abs(d-8)==t for d in D) for t in range(9))

def row(h):
    return [(h,l,4-h-x-l,x) for x in range(5-h) for l in range(5-h-x)]
def templates(hall):
    for h in (range(1,5) if hall else (0,)):
        for f in (row(h) if hall else (None,)):
            for rr in combinations_with_replacement(row(0),4 if hall else 5):
                p=(f,)+rr if hall else rr
                x=sum(t[3] for t in p)
                if (x!=h-1 if hall else x>3): continue
                l,r=(sum(t[i] for t in p) for i in (1,2))
                if l>r or (not hall and not l): continue
                if l==r:
                    q=tuple((a,c,b,d) for a,b,c,d in p)
                    key=lambda t:(t[3],t[1])
                    q=(q[0],)+tuple(sorted(q[1:],key=key)) if hall else tuple(sorted(q,key=key))
                    if p>q: continue
                yield x,l,p
H={pricing(p) for x,l,p in templates(True)}
C=[(x,l,p,pricing(p)) for x,l,p in templates(False)]
assert (len(H),len(C))==(637,915)

def feat(h):
    return (sum(h),)+tuple(sum((i-j)*h[i] for i in range(j+1,9)) for j in range(8))
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def rat(v): return F(float(v)).limit_denominator(10**8)
def opt(hist,obj):
    A=sorted(set(map(feat,hist)))
    lp=linprog(list(map(float,obj)),A_ub=-np.array(A),b_ub=-np.ones(len(A)),bounds=(0,None),method="highs")
    assert lp.success
    y=tuple(map(rat,lp.x))
    assert min(y)>=0 and min(dot(a,y) for a in A)>=1
    # Rational dual from its support and complementary slackness if direct
    # continued-fraction recovery loses precision for a finite-r objective.
    inds=[i for i,v in enumerate(lp.ineqlin.marginals) if v< -1e-10]
    z=[rat(-lp.ineqlin.marginals[i]) for i in inds]
    def dualok(z):
        return min(z)>=0 and sum(z)==dot(y,obj) and all(sum(v*A[i][j] for i,v in zip(inds,z))<=obj[j] for j in range(9))
    if not dualok(z):
        import sympy as sp
        tight=[j for j in range(9) if abs(sum(float(v)*A[i][j] for i,v in zip(inds,z))-float(obj[j]))<1e-7]
        eq=sp.Matrix([[A[i][j] for i in inds] for j in tight])
        sol=sp.linsolve((eq,sp.Matrix([obj[j] for j in tight])))
        z=list(map(F,next(iter(sol))))
        assert dualok(z)
    w=tuple(y[0]+sum(y[j+1]*max(t-j,0) for j in range(8)) for t in range(9))
    return dot(y,obj),w
bh=tuple(F(20*(1 if t==0 else 2)*comb(16,8+t),65536) for t in range(9))
obj=feat(bh)
cases=[("all",lambda x,l,p:True),
       ("smaller side >=2",lambda x,l,p:l>=2),
       ("smaller side >=3",lambda x,l,p:l>=3),
       ("smaller side <=2",lambda x,l,p:l<=2),
       ("smaller side <=3",lambda x,l,p:l<=3),
       ("at most 2 deleted",lambda x,l,p:x<=2),
       ("at most 1 deleted",lambda x,l,p:x<=1),
       ("at most 2 deleted or smaller side >=3",lambda x,l,p:x<=2 or l>=3)]
for label,pred in cases:
    hs=H|{h for x,l,p,h in C if pred(x,l,p)}
    val,w=opt(hs,obj)
    print(label,"binomial optimum",str(val),"w",*[str(i) for i in w],flush=True)
    if val<1:
        print("  uncovered",sorted(Counter((x,l) for x,l,p,h in C if dot(w,h)<1).items()),flush=True)

# Exact objectives for all-cut sufficient condition. Check, rather than assume,
# that the most even regular root profile maximizes ALL eight convex hinges.
def finite(r):
    def cv(a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,v in enumerate(a):
            for j,u in enumerate(b): c[i+j]+=v*u
        return c
    def coeff(n,j): return comb(n,j) if 0<=j<=n else 0
    tab=[[coeff(a,j)*coeff(r-a,4-j) for j in range(5)] for a in range(r+1)]
    pairs={(a,b):cv(tab[a],tab[b]) for a in range(r+1) for b in range(a,r+1)}
    def hist(a,b,c,d):
        f=cv(pairs[a,b],pairs[c,d])
        return (f[8],)+tuple(f[8+t]+f[8-t] for t in range(1,9))
    m=r//2; best=feat(hist(m,m,r-m,r-m)); n=0
    for a in range(m+1):
        for b in range(a,r+1):
            for c in range(max(b,r-a-b),(2*r-a-b)//2+1):
                d=2*r-a-b-c
                f=feat(hist(a,b,c,d))
                assert all(i<=j for i,j in zip(f,best)),(r,(a,b,c,d))
                n+=1
    return tuple(F(20*v,comb(r,4)**4) for v in best),n
allh=H|{h for x,l,p,h in C}
for r in (11,12,13,16,20,25,32,48,79):
    ob,n=finite(r)
    v,w=opt(allh,ob)
    print("r",r,"profiles",n,"all-cut optimum",str(v),"w",*[str(i) for i in w],flush=True)
```
