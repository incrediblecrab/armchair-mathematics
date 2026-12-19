```python
from fractions import Fraction as Q
from functools import reduce, lru_cache
from itertools import chain
from collections import Counter, deque
from math import gcd
from random import Random
from time import monotonic
import sympy as sp

def prim(v):
    g=reduce(gcd,v)
    return tuple(a//g for a in v)

def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cyc(v):
    return zip(v,v[1:]+v[:1])

def hull(ps):
    ps=sorted(set(ps),key=lambda v:(Q(v[1],v[0]),Q(v[2],v[0])))
    if len(ps)<=2: return tuple(ps)
    def half(seq):
        s=[]
        for v in seq:
            while len(s)>=2 and dot(cross(s[-2],s[-1]),v)<=0: s.pop()
            s.append(v)
        return s[:-1]
    return tuple(half(ps)+half(reversed(ps)))

def clip(poly,line):
    out=[]
    for a,b in cyc(poly):
        s,t=dot(a,line),dot(b,line)
        if s>=0: out.append(a)
        if s*t<0: out.append(prim(tuple(abs(t)*x+abs(s)*y for x,y in zip(a,b))))
    return tuple(out)

def area2(poly):
    return sum(Q(a[1]*b[2]-a[2]*b[1],a[0]*b[0]) for a,b in cyc(poly))

def cut(P,vals,bit=0,eq=False):
    pos=[i for i,s in enumerate(vals) if s>0]
    neg=[i for i,s in enumerate(vals) if s<0]
    out=[(v,a|bit) for (v,a),s in zip(P,vals) if s==0]
    if not eq: out.extend(P[i] for i in pos)
    if not pos or not neg: return out
    common_all=reduce(int.__and__,(a for _,a in P))
    incidence={}
    for i,(_,a) in enumerate(P):
        a ^= common_all
        while a:
            f=a&-a
            incidence[f]=incidence.get(f,0)|(1<<i)
            a^=f
    allv=(1<<len(P))-1
    for i in pos:
        u,ai=P[i]
        for j in neg:
            v,aj=P[j]
            tight=ai&aj
            s=tight^common_all
            inc=allv
            while s and inc.bit_count()>2:
                f=s&-s
                inc &= incidence[f]
                s ^= f
            if inc.bit_count()==2:
                out.append((prim(tuple(-vals[j]*x+vals[i]*y for x,y in zip(u,v))),tight|bit))
    return out

def shape(rows,ov):
    lam=[0]*len(rows)
    for i in reversed(range(len(ov))):
        assert 0<=ov[i]<=min(rows[i:i+2])
        lam[i]=lam[i+1]+rows[i+1]-ov[i]
    return tuple(lam),tuple(a+b for a,b in zip(lam,rows))

def total(rows,ov):
    lam,_=shape(rows,ov)
    P=[((1,),0)]
    nf=0
    for r,R in enumerate(rows):
        m=min(r+1,3)
        P=[(v+tuple(v[0]*R if j==z else 0 for j in range(3)),
            a|((((1<<m)-1)^(1<<z))<<nf)) for v,a in P for z in range(m)]
        nf+=m
        if not r: continue
        up=1+3*(r-1)
        dn=up+3
        for j in range(3):
            P=cut(P,[(lam[r-1]-lam[r])*v[0]+sum(v[up:up+j])-sum(v[dn:dn+j+1])
                     for v,_ in P],1<<nf)
            nf+=1
        for j in range(2):
            P=cut(P,[sum(v[1+j:dn:3])-sum(v[2+j::3]) for v,_ in P],1<<nf)
            nf+=1
        if len(P)>2400: raise OverflowError(("row vertices",r,len(P)))
    return P

def image(v):
    return prim((v[0],sum(v[1::3]),sum(v[2::3])))

def fiber(P,g):
    p,x,y=g
    S=cut(P,[p*sum(v[1::3])-x*v[0] for v,_ in P],eq=True)
    return cut(S,[p*sum(v[2::3])-y*v[0] for v,_ in S],eq=True)

def basis(poly):
    walls=[cross(a,b) for a,b in cyc(poly)]
    j=poly.index(min(poly))
    poly=poly[j:]+poly[:j]
    cand=set(poly)
    for a,b in zip(poly[1:-1],poly[2:]):
        U=(poly[0],a,b)
        adj=tuple(cross(U[(i+1)%3],U[(i+2)%3]) for i in range(3))
        D=dot(adj[0],U[0])
        assert D>0
        if D>30000: raise OverflowError(("boundary lattice index",D))
        z=(0,0,0)
        seen={z}
        todo=deque([z])
        moves=tuple(zip(*adj))
        while todo:
            t=todo.popleft()
            if t!=z:
                w=tuple(dot(t,col) for col in zip(*U))
                assert all(x%D==0 for x in w)
                cand.add(tuple(x//D for x in w))
            for move in moves:
                s=tuple((x+y)%D for x,y in zip(t,move))
                if s not in seen:
                    todo.append(s)
                    seen.add(s)
        assert len(seen)==D
    H=[]
    slack=[]
    for u in sorted(cand):
        s=tuple(dot(w,u) for w in walls)
        assert min(s)>=0
        if not any(all(a>=b for a,b in zip(s,t)) for t in slack):
            H.append(u)
            slack.append(s)
    return H

def tableaux(rows,ov,g,cap=4):
    p,x,y=g
    mu=(x,y,p*sum(rows)-x-y)
    lam,_=shape(rows,ov)
    @lru_cache(None)
    def visit(r,prev,rem):
        if r==len(rows): return ((),) if rem==(0,0,0) else ()
        R=p*rows[r]
        used=tuple(a-b for a,b in zip(mu,rem))
        bounds=[min(R,rem[j],used[j-1]-used[j] if j else R) if j<=r else 0
                for j in range(3)]
        gap=p*(lam[r-1]-lam[r]) if r else R
        out=[]
        for a in range(max(0,R-bounds[1]-bounds[2]),min(R,bounds[0],gap)+1):
            for b in range(max(0,R-a-bounds[2]),min(R-a,bounds[1],gap+prev[0]-a)+1):
                if r and R>gap+prev[0]+prev[1]: continue
                cur=(a,b,R-a-b)
                nxt=tuple(i-j for i,j in zip(rem,cur))
                for tail in visit(r+1,cur,nxt):
                    out.append(cur+tail)
                    if cap and len(out)>=cap: return tuple(out)
        return tuple(out)
    return visit(0,(0,0,0),mu)

def geometry(T,p,tabs):
    a=T[0][0]
    piv=sp.Matrix([[a[0]*y-v[0]*x for x,y in zip(a[1:],v[1:])] for v,_ in T]).rref()[1]
    d=len(piv)
    if d!=2: return d,None
    i,j=piv
    H=hull(prim((v[0],p*v[i+1],p*v[j+1])) for v,_ in T)
    I=sum(all(dot(cross(u,v),(1,t[i],t[j]))>0 for u,v in cyc(H)) for t in tabs)
    return d,I

def experiment(rows,ov,seconds):
    start=monotonic()
    lam,nu=shape(rows,ov)
    assert reduce(gcd,lam+nu)==1
    P=total(rows,ov)
    images=[image(v) for v,_ in P]
    outer=hull(images)
    target=area2(outer)
    assert target>0
    exterior=[cross(a,b) for a,b in cyc(outer)]
    cache={}
    def chamber(g):
        T=fiber(P,g)
        assert T
        poly=outer
        for m in {a for _,a in T}:
            if m not in cache:
                cache[m]=hull(z for z,(_,mask) in zip(images,P) if mask&m==m)
            H=cache[m]
            if len(H)<3: return None
            for a,b in cyc(H):
                line=cross(a,b)
                if dot(line,g)==0: return None
                assert dot(line,g)>0
                poly=clip(poly,line)
        return hull(poly)
    # Each fiber vertex lifts affinely on the projection of its minimal face:
    # projection is injective there, or it would not be a fiber vertex.
    # On the intersection all lifts remain feasible with all their old tight
    # normals. Their normal cones still cover every objective, certifying
    # Minkowski equality even on the closure, not merely Horn feasibility.
    integer=[]
    for x in range(sum(rows)+1):
        for y in range(x+1):
            if all(dot(w,(1,x,y))>=0 for w in exterior):
                integer.append((x,y,len(tableaux(rows,ov,(1,x,y)))))
    rng=Random(1703)
    dirs=[(7,2),(2,7),(-3,7),(-7,2),(-7,-3),(-2,-7),(3,-7),(7,-2)]
    seeds=[(n!=3,(257,257*x+i,257*y+j)) for x,y,n in integer for i,j in dirs]
    rng.shuffle(seeds)
    seeds.sort(key=lambda t:t[0])
    cells=[]
    types={}
    hist=Counter()
    covered=Q(0)
    frac_example=None
    mixed=0
    print("begin",rows,ov,"lambda,nu",lam,nu,"total vertices",len(P),
          "base-3 unit contents",sum(n==3 for _,_,n in integer),flush=True)
    for _,g in seeds:
        if covered==target or monotonic()-start>seconds: break
        if min(dot(w,g) for w in exterior)<=0: continue
        if any(all(dot(w,g)>=0 for w in W) for W in cells): continue
        C=chamber(g)
        if not C: continue
        H=basis(C)
        cells.append([cross(a,b) for a,b in cyc(C)])
        covered+=area2(C)
        assert covered<=target
        for v in H:
            if v in types: continue
            p,x,y=v
            T=fiber(P,v)
            tabs=tableaux(rows,ov,v)
            assert T and tabs
            frac=any(p%z[0] for z,_ in T)
            typ=geometry(T,p,tabs) if len(tabs)==3 else None
            types[v]=(len(tabs),frac,typ)
            hist[types[v]]+=1
            if frac and frac_example is None:
                z=next(z for z,_ in T if p%z[0])
                frac_example=(v,(x,y,p*sum(rows)-x-y),z)
            if typ and typ not in ((1,None),(2,0)):
                print("EXCEPTIONAL GEOMETRY",v,typ,flush=True)
                for M in range(2,2*max(2,typ[0])+2):
                    F=len(tableaux(rows,ov,tuple(M*a for a in v),cap=None))
                    if F not in (2*M+1,(M+1)*(M+2)//2):
                        print("COUNTEREXAMPLE",tuple(p*a for a in lam),
                              (x,y,p*sum(rows)-x-y),tuple(p*a for a in nu),
                              "unit row multiplicities",tabs,"M,F",M,F,flush=True)
                        return
                raise AssertionError((v,typ))
        if any(types[v][0]==3 for v in H) and any(types[v][1] for v in H):
            mixed+=1
            if mixed==1:
                print("mixed chamber rays",C,"Hilbert basis",[(v,types[v]) for v in H],
                      flush=True)
    print("closed chambers",len(cells),"exact covered area fraction",covered/target,
          "distinct Hilbert generators",len(types),"max scale",max((v[0] for v in types),default=0),
          "histogram (F1 capped at 4,fractional vertex,(d,I))",dict(hist),
          "mixed chambers",mixed,"fractional witness (scale,x,y; content; homogeneous array)",
          frac_example,"base-three examples",[(v,t) for v,t in types.items() if t[0]==3][:6],
          flush=True)

for rows,ov,budget in [
    ((2,2,3,1,1,1),(1,0,0,0,0),62),
    ((4,3,4,3,3,2,2),(2,1,2,2,1,2),62),
    ((2,2,3,1,1,1,1),(1,0,0,0,0,1),72),
    ((3,2,4,2,2,1),(1,1,1,1,0),52),
]:
    try: experiment(rows,ov,budget)
    except OverflowError as e: print("explicit budget stop",e,flush=True)
```
