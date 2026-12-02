```python
from itertools import combinations, product
from collections import defaultdict, Counter
from fractions import Fraction as Q
from math import comb, gcd, lcm, prod
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

# Is the closest sampled quadratic actually extremal among ALL nine-point
# systems? Enumerate line systems up to relabeling; planes form an exact cover.
n = 9
E = (1 << n) - 1
def masks(s):
    while s:
        e = s & -s
        yield e
        s -= e

def calibrate(a,b):
    cap = (a,b-a,n-b)
    ty = list(product(*(range(k+1) for k in cap)))
    def rk(s):
        return min(sum(s),2+s[1]+s[2],3+s[2],4)
    def dr(s):
        return sum(s)-4+rk(tuple(k-i for k,i in zip(cap,s)))
    def flats(r):
        return sorted(((s,r(s)) for s in ty if all(s[i]==cap[i] or
            r(s[:i]+(s[i]+1,)+s[i+1:])>r(s) for i in range(3))),key=lambda z:z[1])
    def mult(s,t):
        return prod(comb(j,i) for i,j in zip(s,t))
    f = flats(rk)
    I = Counter()
    for u,k in f:
        if k==3:
            for v,j in f:
                if j==2 and (m:=mult(v,u)):
                    I[sum(v),sum(u)] += mult(u,cap)*m
    f = flats(dr)
    def ev(t):
        h=[1,1]
        for j in range(2,6): h.append(h[-1]-t*h[-2])
        D={}
        for u,k in f:
            if k==0: D[u]=(k,1); continue
            z=sum(mult(v,u)*c*h[k-j-int(k==5)] for v,(j,c) in D.items() if mult(v,u))
            if k==5: return z
            D[u]=(k,-z)
    z,p,m=ev(0),ev(1),ev(-1)
    return I,(z,(p-m)//2,(p+m)//2-z)

W={}
for a in range(2,8):
    for b in range(a+1,9):
        I,g=calibrate(a,b)
        k=I.pop((a,b))
        W[a,b]=tuple(Q(c-sum(v*W[h][j] for h,v in I.items()),k) for j,c in enumerate(g))
den=lcm(*(c.denominator for g in W.values() for c in g))
W={h:tuple(int(c*den) for c in g) for h,g in W.items()}

def canon(m,ls):
    lines=frozenset(ls)
    if not lines: return ()
    ee=tuple(1<<j for j in range(m))
    star={e:tuple(l for l in lines if l&e) for e in ee}
    twins={e:{f for f in ee if all((l^(e|f)) in lines for l in lines
                                     if bool(l&e)!=bool(l&f))} for e in ee}
    def search(part):
        while True:
            colors={l:tuple((s&l).bit_count() for s in part) for l in lines}
            new=[]
            for s in part:
                groups=defaultdict(int)
                for e in masks(s):
                    groups[tuple(sorted(colors[l] for l in star[e]))]|=e
                new.extend(groups[k] for k in sorted(groups))
            if len(new)==len(part): break
            part=new
        if len(part)==m:
            return tuple(sorted(sum(1<<i for i,e in enumerate(part) if e&l) for l in lines))
        i=min((i for i,s in enumerate(part) if s&(s-1)),key=lambda i:part[i].bit_count())
        s=part[i]; used=set(); best=None
        for e in masks(s):
            if e in used: continue
            used.update(twins[e])
            ans=search(part[:i]+[e,s^e]+part[i+1:])
            if best is None or ans<best: best=ans
        return best
    return search([(1<<m)-1])

systems={()}
for m in range(1,n):
    out=set()
    pairs=[sum(z) for z in combinations((1<<j for j in range(m)),2)]
    e=1<<m
    for ls in systems:
        # Upon adjoining e, exactly a disjoint collection of old lines is extended.
        lines=list(ls)+[z for z in pairs if not any(z&l==z for l in ls)]
        old=set(ls)
        def extend(i,used,sel):
            out.add(canon(m+1,(old-set(sel))|{e|z for z in sel}))
            for j in range(i,len(lines)):
                z=lines[j]
                if not z&used: extend(j+1,used|z,sel+[z])
        extend(0,0,[])
    systems=out
    print("line systems, m =",m+1,len(out),flush=True)

pairs=[sum(z) for z in combinations(masks(E),2)]
triples=[sum(z) for z in combinations(masks(E),3)]
def plane_system(ls):
    lines=list(ls)+[z for z in pairs if not any(z&l==z for l in ls)]
    tri=[z for z in triples if not any(z&l==z for l in ls)]
    if not tri: return
    def close(s):
        while True:
            old=s
            for l in ls:
                if (l&s).bit_count()>=2: s|=l
            if old==s: return s
    # In any erection, intersecting forced planes sharing an independent
    # triple must coincide. Their union, and its line closure, are forced.
    atoms=set(map(close,tri))
    while True:
        merged=False
        for s,t in combinations(sorted(atoms),2):
            u=s&t
            if u.bit_count()>=3 and not any(u&l==u for l in ls):
                atoms.remove(s); atoms.remove(t); atoms.add(close(s|t))
                merged=True
                break
        if not merged: break
    if E in atoms: return
    atoms=sorted(atoms)
    planes=[]; cols=[]; pol=[]
    for p in range(1,E):
        if p.bit_count()<3 or close(p)!=p: continue
        ix=[i for i,s in enumerate(atoms) if s&p==s]
        if not ix: continue
        if any((u:=s&p)!=s and u.bit_count()>=3 and not any(u&l==u for l in ls)
               for s in atoms): continue
        planes.append(p)
        cols.append(ix)
        pol.append(tuple(map(sum,zip(*(W[l.bit_count(),p.bit_count()]
                                       for l in lines if l&p==l)))))
    return atoms,planes,cols,pol

# At (A0,B0,C0)=(31,357,175), a tangent certificate for the product
# (A/B)(C/B) is 357*(175*A+31*C)-2*31*175*B <= 0.
def score(g):
    a,b,c=g
    return 357*(175*a+31*c)-10850*b

def aslabels(z): return ''.join(str(e.bit_length()-1) for e in masks(z))
stats=Counter()
best=(Q(18207,3100),None)
lp_fail=[]
for ls in sorted(systems):
    S=plane_system(ls)
    if S is None:
        stats['no erection']+=1
        continue
    atoms,planes,cols,pol=S
    mat=np.zeros((len(atoms),len(planes)))
    for j,ix in enumerate(cols): mat[ix,j]=1
    ones=np.ones(len(atoms))
    raw=[score(g) for g in pol]
    div=gcd(*raw) or 1
    w=[v//div for v in raw]
    scale=max(map(abs,w)) or 1
    c=-np.array(w,dtype=float)/scale
    lp=linprog(c,A_eq=mat,b_eq=ones,bounds=(0,None),method='highs')
    assert lp.success
    y=[Q(float(-x*scale)).limit_denominator(10000) for x in lp.eqlin.marginals]
    repair=max([Q(0)]+[(s-sum(y[i] for i in ix))/len(ix) for s,ix in zip(w,cols)])
    upper=sum(y)+len(y)*repair
    if upper<=0:
        stats['exact tangent LP certificate']+=1
        continue
    res=milp(c,integrality=np.ones(len(c)),bounds=Bounds(0,1),
             constraints=LinearConstraint(mat,ones,ones),options={'mip_rel_gap':0})
    assert res.success
    take=[j for j,x in enumerate(res.x) if x>0.5]
    assert sorted(i for j in take for i in cols[j])==list(range(len(atoms)))
    P=[planes[j] for j in take]
    assert all(sum(t&p==t for p in P)==1 for t in triples if not any(t&l==t for l in ls))
    G=tuple(map(sum,zip(*(pol[j] for j in take))))
    assert all(v%den==0 for v in G)
    A,B,C=G=tuple(v//den for v in G)
    ratio=Q(B*B,4*A*C)
    stats['LP unresolved']+=1
    stats['positive realized tangent']+=int(score(G)>0)
    if ratio<=best[0]:
        best=ratio,(G,[aslabels(l) for l in ls],[aslabels(p) for p in P if p.bit_count()>3])
    lp_fail.append((ls,len(atoms),len(planes),upper,score(G),ratio))
print("Totals:",dict(stats))
print("Best realized ratio, G, long lines, nonsmall planes:",best)
print("LP unresolved details (first 20):",lp_fail[:20])
```
