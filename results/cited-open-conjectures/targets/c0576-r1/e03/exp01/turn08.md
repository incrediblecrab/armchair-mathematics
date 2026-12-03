```python
from itertools import combinations
from fractions import Fraction as F
from collections import Counter
from math import comb
from scipy.optimize import linprog

# Rebuild representative near-hits from the previous relaxation, in its
# original mask order. Test each interval independently, and certify both
# sides of its optimum over Q; a floating-point status never decides a case.
E = 255
pts = [1 << i for i in range(8)]
pairs = [17,34,68,136]
X = 85
Q = [p | q for p,q in combinations(pairs,2) if p | q != X]
L = [s for s in range(256) if s.bit_count() == 2]
H = sorted(Q + [s for s in range(256) if s.bit_count() == 3
                and all(s & q != s for q in Q)])
data = [
(7,4,-1,
"2,0,2,0,0,0,1,0,0,0,0,2,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0",
"4,2,0,2,1,2,0,0,0,0,0,5,0,0,2,2,0,0,1,0,2,0,2,4,2,2,2,0,2,0,0,3,0,0,2,0,0,0,2,0,2"),
(7,9,-1,
"2,0,0,0,0,0,1,0,0,0,0,2,2,0,0,0,1,2,0,0,0,0,0,0,0,0,0,0",
"2,2,0,0,1,0,0,0,2,0,2,5,2,0,4,2,0,1,1,1,2,0,0,4,0,0,2,0,0,0,0,3,0,2,2,0,0,1,2,0,0"),
(7,3,-1,
"0,0,2,0,0,0,1,1,0,0,2,2,0,0,0,0,0,2,0,0,1,0,0,0,0,0,0,0",
"2,0,0,2,1,3,1,0,2,2,0,5,0,0,0,2,0,0,1,1,2,0,4,4,1,1,0,0,2,1,0,3,2,0,2,0,0,0,2,0,1"),
(8,8,-1,
"2,0,2,0,0,0,2,0,0,0,0,2,0,0,2,0,0,2,0,0,0,0,0,0,0,0,0,0",
"4,2,0,2,2,2,0,0,0,0,0,6,2,4,2,2,0,0,4,0,2,0,0,4,0,2,2,0,2,0,0,0,0,0,2,2,0,0,2,0,0"),
(8,16,-1,
"2,0,2,0,0,0,2,0,0,0,0,2,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0",
"4,2,0,2,2,2,0,0,0,0,0,6,0,0,2,2,0,0,2,0,2,0,2,4,2,2,2,0,2,0,0,4,0,0,0,0,0,0,2,0,2"),
(9,4,-2,
"2,0,2,0,0,0,3,2,0,0,0,2,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0",
"4,2,0,2,3,4,2,0,0,0,0,7,0,0,2,2,0,0,3,2,2,0,2,4,2,2,2,0,2,2,0,5,0,0,2,0,0,0,2,0,2"),
(9,28,-1,
"2,0,2,0,0,0,3,0,0,0,0,2,0,0,0,0,0,2,0,0,2,0,0,0,0,0,0,0",
"4,2,0,2,3,2,0,0,0,0,0,7,0,0,2,2,0,0,3,0,2,0,2,4,2,2,2,0,2,0,0,5,0,0,2,0,0,0,2,0,2")
]

def vp(ht):
    a=ht[E]
    v=a**3-sum(ht[h]**3 for h in H)
    p=comb(a-1,3)-sum(comb(ht[h],3) for h in H)
    for l in L:
        b=ht[l]; I=[h for h in H if l&h==l]
        d=a+(len(I)-1)*b-sum(ht[h] for h in I)
        v+=(len(I)-1)*b**3-3*d*b*b
        p+=(len(I)-1)*comb(b,3)+(1-d)*comb(b,2)
    return v,p

def check(ht,u,g):
    ps=[p for p in pts if p&g and not p&u]
    req={s:ht[s]-ht[u] for s in ht if s!=u and s!=g
         and (s&g)==s and (u&s)==u and ht[s]>ht[u]}
    A=[[int(bool(p&s)) for p in ps] for s in req]
    if req:
        ans=linprog([1]*len(ps),A_ub=[[-x for x in row] for row in A],
                    b_ub=[-v for v in req.values()],bounds=(0,None),method="highs")
        assert ans.success
        rational=lambda x:F(float(x)).limit_denominator(10000)
        w=list(map(rational,ans.x))
        y=[rational(-x) for x in ans.ineqlin.marginals]
    else:
        w=[F(0)]*len(ps); y=[]
    assert all(x>=0 for x in w+y)
    assert all(sum(x*t for x,t in zip(row,w))>=v for row,v in zip(A,req.values()))
    load=[sum(t*row[j] for t,row in zip(y,A)) for j in range(len(ps))]
    assert all(x<=1 for x in load)
    opt=sum(w)
    assert opt==sum(t*v for t,v in zip(y,req.values()))
    target=ht[g]-ht[u]
    if opt<=target:
        w[0]+=target-opt
        return True,tuple(w)
    # For U=empty or a point the intermediate one-element differences
    # force nonnegative weights. For line->E, the plane differences
    # partition E-U, so allowing signed weights gives the same optimum.
    if u.bit_count()==2 and g==E:
        assert all(x==1 for x in load) or all(ht[h]>=ht[u] for h in H if h&u==u)
    return False,(opt,[(s,str(t),v) for (s,v),t in zip(req.items(),y) if t])

for a,v,p,bb,cc in data:
    ht={0:0, E:a, **dict.fromkeys(pts,0),
        **dict(zip(L,map(int,bb.split(",")),strict=True)),
        **dict(zip(H,map(int,cc.split(",")),strict=True))}
    assert vp(ht)==(v,p),(a,v,p,vp(ht))
    assert any(ht[s]>0 for s in L+H if s&X==s)
    # All positive-rank gaps; gaps with no intermediate flats just
    # require the specified total, and all input heights are monotone.
    bad=[]
    ws={}
    for g in [E]+H+L+pts:
        for u in [0]+pts+L+H:
            if u==g or u&g!=u:continue
            ok,cert=check(ht,u,g)
            if ok:ws[u,g]=cert
            else:bad.append((u,g,cert))
    print("a,V,P",a,v,p,"intervals",len(ws)+len(bad),"failed",
          [(u,g,str(cert[0])) for u,g,cert in bad],flush=True)
    if bad:
        u,g,(opt,t)=bad[0]
        print("dual: U,G,budget,required,[(flat,weight,demand)]",
              u,g,ht[g]-ht[u],str(opt),t,flush=True)
    else:
        print("NEF HIT",ht,"witnesses",
              {k:tuple(map(str,x)) for k,x in ws.items()},flush=True)
```
