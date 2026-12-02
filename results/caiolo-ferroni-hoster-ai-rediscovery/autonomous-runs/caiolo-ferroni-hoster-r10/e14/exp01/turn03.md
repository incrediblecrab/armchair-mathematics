```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction as Q
from itertools import combinations as pairs0, product, permutations
from math import comb, factorial, log2
import sympy as sp

def pairs(a): return pairs0(a,2)
def gamma(h):
    assert h==h[::-1]
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return tuple(g)

@cache
def nested(n,l,p):
    sizes=l,p-l,n-p
    states=sorted(product(*(range(k+1) for k in sizes)), key=sum)
    rank={u:min(sum(u),2+u[1]+u[2],3+u[2],4) for u in states}
    def step(u,i,d): return u[:i]+(u[i]+d,)+u[i+1:]
    flats=[u for u in states if all(rank[step(u,i,1)]>rank[u] for i in range(3) if u[i]<sizes[i])]
    lines=[u for u in flats if rank[u]==2]
    def mult(u,v): return comb(v[0],u[0])*comb(v[1],u[1])*comb(v[2],u[2])
    inc=Counter()
    for v in flats:
        if rank[v]==3:
            for u in lines:
                if all(a<=b for a,b in zip(u,v)):
                    inc[sum(u),sum(v)]+=mult(v,sizes)*mult(u,v)
    cyc=[u for u in states if all(rank[step(u,i,-1)]==rank[u] for i in range(3) if u[i])]
    B=1<<(factorial(n).bit_length()+n+1)
    r=n-4; V=[(-B)**d for d in range(r+1)]
    D=[(-1)**d*((B**(d+1)-1)//(B-1)) for d in range(r+1)]
    done=[]
    for u in cyc:
        i,j,k=u; d=sum(u)-rank[u]; sums=[0]*(d+1)
        for a,b,c,z,h in done:
            if a<=i and b<=j and c<=k: sums[d-z]+=comb(i,a)*comb(j,b)*comb(k,c)*h
        h=V[d]-sum(x*y for x,y in zip(D,sums))
        done.append((i,j,k,d,h))
    assert done[-1][3]==r
    H=[]
    for _ in range(r): h,c=divmod(h,B); H.append(c)
    assert h==0
    return gamma(H),inc

@cache
def weight(n,l,p):
    g,inc=nested(n,l,p); a=list(g)
    for (i,j),m in inc.items():
        if (i,j)!=(l,p):
            assert i<=l and j<=p
            for t,v in enumerate(weight(n,i,j)): a[t]-=m*v
    return tuple(Q(v,inc[l,p]) for v in a)

@cache
def frominc(n,inc):
    a=[Q(0)]*((n-5)//2+1)
    for l,p,m in inc:
        for i,v in enumerate(weight(n,l,p)): a[i]+=m*v
    assert all(v.denominator==1 for v in a)
    return tuple(map(int,a))

def pack(c): return tuple(sorted((l,p,m) for (l,p),m in c.items() if m))

@cache
def cuts(n):
    base=nested(n,2,3)[0]
    f=sp.Poly.from_list(list(base[::-1]),sp.Symbol("t"))
    iv=f.intervals(eps=sp.Rational(1,2**70))
    assert len(iv)==len(base)-1 and all(m==1 and b<0 for (a,b),m in iv)
    roots=[(Q(a),Q(b)) for (a,b),m in reversed(iv)]
    out=[Q(0)]
    for (lo,hi),(lo2,hi2) in zip(roots,roots[1:]):
        z=-Q(2)**round((log2(float(-(lo+hi)/2))+log2(float(-(lo2+hi2)/2)))/2)
        out.append(z if hi2<z<lo else (hi2+lo)/2)
    return tuple(out)+(None,)

def val(g,t):
    if t is None: return (-1)**(len(g)-1)*g[-1]
    z=0
    for v in g[::-1]: z=z*t+v
    return z

@cache
def margins(n,g):
    base=nested(n,2,3)[0]
    den=[val(base,t) for t in cuts(n)]
    assert all((-1)**i*v>0 for i,v in enumerate(den))
    return tuple(Q(val(g,t),v) for t,v in zip(cuts(n),den))

def geom(n,key):
    k,h,a,b=key; da=(0,1,2); db=tuple(range(k))+tuple(range(3,6-k))
    selected=list(range(h))+list(range(k,k+a))+list(range(3,3+b))
    selected+=list(range(6,6+n-6-len(selected)))
    pt={d:1<<(6+i) for i,d in enumerate(selected)}
    R=sum(pt.values()); A=R|7; B=R|56; ps={A,B}
    def cosets(ds,d,off):
        s=[1<<(i+off) for i in range(3)]
        if d not in ds: return s
        v=s[ds.index(d)]
        return [v,sum(s)^v]
    for d in set(da+db)|set(selected):
        for u,v in product(cosets(da,d,0),cosets(db,d,3)):
            f=u|v|pt.get(d,0)
            if f.bit_count()>=3: ps.add(f)
    full=(1<<n)-1; ls=set()
    for i,j in pairs(range(n)):
        z=(1<<i)|(1<<j); f=full
        for p in ps:
            if z&p==z: f&=p
        ls.add(f)
    xs=sorted((1<<i)|(1<<j) for i in range(3) for j in range(3,6))
    assert set(xs)<=ls
    bp={p:{l for l in ls if p&l==l} for p in ps}
    bl={l:{p for p in ps if p&l==l} for l in ls}
    gp=sum(pt[d] for d in selected if d>=6)
    group=[]
    for pi,pj,swap in product(permutations(range(3)),permutations(range(3)),range(2)):
        di,dj=(db,da) if swap else (da,db)
        m=list(zip(da,[di[i] for i in pi]))+list(zip(db,[dj[j] for j in pj]))
        dm=dict(m)
        if any(dm[x]!=y or (x in pt)!=(y in pt) for x,y in m) or len(set(dm.values()))!=len(dm): continue
        perm=[1<<(3*swap+i) for i in pi]+[1<<(3*(1-swap)+j) for j in pj]+[pt[dm.get(d,d)] for d in selected]
        mp={f:sum(v for i,v in enumerate(perm) if f>>i&1) for f in ps|ls}
        assert {mp[f] for f in ps}==ps and {mp[f] for f in ls}==ls
        group.append(mp)
    return ls,ps,{A,B},xs,bp,bl,gp,group

def enumerate_cuts(data):
    ls,ps,cover,xs,bp,bl,gp,group=data
    for k in (3,2,1):
        for L in pairs0(xs,k):
            if any(u&v or not(bl[u]&bl[v]) for u,v in pairs(L)): continue
            images=[tuple(sorted(mp[l] for l in L)) for mp in group]
            if min(images)!=L: continue
            stab=[mp for mp,im in zip(group,images) if im==L]
            K=set(L); F=set.union(*(bl[l] for l in L))
            if F&cover or any(p&l not in (0,l) for l in L for p in F): continue
            used=set()
            for p in F:
                res=bp[p]-K
                if used&res: break
                used.update(res)
            else:
                pool={p for p in ps-F-cover if not(bp[p]&used) and all(not(p&l) for l in L)}
                assert all(bp[p].intersection(xs) for p in pool)
                seen=set()
                def sig(S):
                    fixed=[]; classes=defaultdict(list)
                    for p in S:
                        q=p&gp
                        if q:
                            assert q.bit_count()==1
                            classes[q].append(p^q)
                        else: fixed.append(p)
                    return tuple(sorted(fixed)),tuple(sorted(tuple(sorted(t)) for t in classes.values()))
                def visit(i,pool,Y,seenq):
                    if not pool:
                        tag=min(sig(mp[p] for p in Y) for mp in stab)
                        if tag not in seen:
                            seen.add(tag); yield L,F,Y
                        return
                    while i<len(xs) and not any(xs[i] in bp[p] for p in pool): i+=1
                    assert i<len(xs)
                    opts={p for p in pool if xs[i] in bp[p]}
                    yield from visit(i+1,pool-opts,Y,seenq)
                    fresh=gp&~seenq; first=fresh&-fresh
                    for p in sorted(opts):
                        q=gp&p
                        if q and not(q&seenq) and q!=first: continue
                        yield from visit(i+1,{f for f in pool if not(bp[f]&bp[p])},Y+(p,),seenq|q)
                yield from visit(0,pool,(),0)

def flat_extension(n,data,L,cp):
    ls,ps,cover,xs,bp,bl,gp,group=data; e=1<<n
    ll={l|(e if l in L else 0) for l in ls}
    ll.update(e|(1<<i) for i in range(n) if all(not(l>>i&1) for l in L))
    pp={p|(e if p in cp else 0) for p in ps}
    pp.update(e|l for l in ls if not(bl[l]&cp))
    return ll,pp

def incid(ls,ps):
    return Counter((l.bit_count(),p.bit_count()) for p in ps for l in ls if l&p==l)

def search(n,key):
    data=geom(n,key); ls,ps,cover,xs,bp,bl,gp,group=data
    # Extra minimal planes share no line with each other or any forced plane.
    # Selecting one enlarges that plane, and removes exactly one new e+l
    # plane for each old line l it contains.
    delta={}
    for p in ps-cover:
        t=p.bit_count(); c=Counter({(2,t+1):t})
        for l in bp[p]:
            s=l.bit_count()
            c[s,t]-=1; c[s,t+1]+=1; c[s,s+1]-=1; c[2,s+1]-=s
        delta[p]=c
    base={}; hist=Counter(); ex={}; distinct=set(); bad=0
    for L,F,Y in enumerate_cuts(data):
        if L not in base:
            ll,pp=flat_extension(n,data,L,F); base[L]=incid(ll,pp)
        c=base[L].copy()
        for p in Y: c.update(delta[p])
        assert all(m>=0 for m in c.values())
        # For n>=13, any cover must use A, B or R+e (all other planes
        # have size <=6). Each complement contains a spanning set of N.
        assert n>=13
        g=frominc(n+1,pack(c)); vs=margins(n+1,g)
        o=len(L); j=min(range(len(vs)),key=vs.__getitem__); z=(vs[j],j,L,Y,g)
        hist[o,len(Y)]+=1; distinct.add(g); bad+=int(vs[j]<=0)
        if o not in ex or z<ex[o]: ex[o]=z
    # Independently construct every extended flat for each reported extremum.
    for _,_,L,Y,g in ex.values():
        cp=set(Y).union(*(bl[l] for l in L)); ll,pp=flat_extension(n,data,L,cp)
        assert not any(p|q==(1<<(n+1))-1 for p in pp if p.bit_count()*2>=n+1 for q in pp)
        assert frominc(n+1,pack(incid(ll,pp)))==g
    return hist,len(distinct),ex,bad

for n in (13,17,21):
    print("EXTENSION SIZE",n+1,"cuts",tuple(map(str,cuts(n+1))),flush=True)
    for key in ((3,3,0,0),(2,2,1,1),(1,1,2,2)):
        hist,ng,ex,bad=search(n,key)
        print("D",key,"orbits",sum(hist.values()),"hist",sorted(hist.items()),"distinct",ng,"separator failures",bad,flush=True)
        for k,(ratio,i,L,Y,g) in sorted(ex.items()):
            print(" joins",k,"weakest",str(ratio),"at",str(cuts(n+1)[i]),"minimal masks",L,Y,"Gamma",g,flush=True)
```
