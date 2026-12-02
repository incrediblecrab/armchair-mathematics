```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, log2
import sympy as sp

def gamma(h):
    assert h==h[::-1]
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(v*comb(d-2*j,i-j) for j,v in enumerate(g)))
    return tuple(g)

@cache
def nested(n,l,p):
    sizes=l,p-l,n-p
    states=sorted(product(*(range(k+1) for k in sizes)),key=sum)
    rank={u:min(sum(u),2+u[1]+u[2],3+u[2],4) for u in states}
    def step(u,i,d): return u[:i]+(u[i]+d,)+u[i+1:]
    flats=[u for u in states if all(rank[step(u,i,1)]>rank[u] for i in range(3) if u[i]<sizes[i])]
    lines=[u for u in flats if rank[u]==2]
    C=[[comb(i,j) for j in range(i+1)] for i in range(n+1)]
    def mult(a,b): return C[b[0]][a[0]]*C[b[1]][a[1]]*C[b[2]][a[2]]
    inc=Counter()
    for v in flats:
        if rank[v]==3:
            for u in lines:
                if all(a<=b for a,b in zip(u,v)):
                    inc[sum(u),sum(v)]+=mult(v,sizes)*mult(u,v)
    cyc=[u for u in states if all(rank[step(u,i,-1)]==rank[u] for i in range(3) if u[i])]
    bits=factorial(n).bit_length()+n+1; B=1<<bits
    r=n-4; V=[(-B)**d for d in range(r+1)]
    done=[]
    for i,j,k in cyc:
        d=i+j+k-rank[i,j,k]; sums=[0]*(d+1)
        ci,cj,ck=C[i],C[j],C[k]
        for a,b,c,z,h in done:
            if a<=i and b<=j and c<=k: sums[d-z]+=ci[a]*cj[b]*ck[c]*h
        num=sum((-1 if u%2 else 1)*((s<<(bits*(u+1)))-s) for u,s in enumerate(sums) if s)
        h=V[d]-num//(B-1)
        done.append((i,j,k,d,h))
    assert done[-1][-2]==r
    H=[]
    for _ in range(r):
        H.append(h&(B-1)); h>>=bits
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

def polynomial(n,inc):
    g=[Q(0)]*((n-5)//2+1)
    for (l,p),m in inc.items():
        if m:
            for i,v in enumerate(weight(n,l,p)): g[i]+=v*m
    assert all(v.denominator==1 for v in g)
    return tuple(map(int,g))

@cache
def cuts(n):
    base=nested(n,2,3)[0]
    f=sp.Poly.from_list(list(base[::-1]),sp.Symbol("t"))
    iv=f.intervals(eps=sp.Rational(1,2**(2*n+24)))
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

def mul(q,a,b):
    if q!=4: return a*b%q
    r=0
    while b:
        if b&1: r^=a
        a<<=1; b>>=1
        if a&4: a^=7
    return r

def build(q,n):
    m=q*q; d=n-1; s=d-2*m; extra=s-q-1; assert extra>=0
    R=((1<<s)-1)<<(2*m); A=(1<<m)-1; B=A<<m
    cover={R|A,R|B}; ps=set(cover); ls={R}
    def join(i,j): return (1<<i)|(1<<(m+j))
    xs={join(i,j) for i in range(m) for j in range(m)}
    ls.update(xs)
    groups=[]
    for t in range(s):
        z=1<<(2*m+t); part={}
        for i in range(m):
            x,y=divmod(i,q)
            if t<q:
                b=mul(q,t,x); c=y^b if q==4 else (y-b)%q
            else: c=x if t==q else i
            part[c]=part.get(c,0)|(1<<i)
        if t<=q: groups.append([i for i in range(1,m) if part[0]>>i&1])
        for u in part.values():
            ls.update((z|u,z|(u<<m)))
            for v in part.values(): ps.add(z|u|(v<<m))
    assert sorted(sum(groups,[]))==list(range(1,m))
    star={l:{p for p in ps if p&l==l} for l in xs}
    def closure(seeds):
        L=set(seeds)
        while True:
            F=set.union(*(star[l] for l in L))
            forced={p&v for p,v in combinations(F,2) if (p&v).bit_count()>=2}
            assert forced<=xs
            if forced<=L: break
            L|=forced
        assert F.isdisjoint(cover)
        assert all(not(l&k) and star[l]&star[k] for l,k in combinations(L,2))
        assert all(l&p in (0,l) for l in L for p in F)
        opts={p for p in ps-F-cover if all(not(p&l) for l in L)
              and all((p&f).bit_count()<2 for f in F)}
        return L,F,opts
    def incidence(L,F):
        e=1<<d
        ll={l|(e if l in L else 0) for l in ls}
        ll.update(e|(1<<i) for i in range(d) if all(not(l>>i&1) for l in L))
        pp={p|(e if p in F else 0) for p in ps}
        pp.update(e|l for l in ls if all(l&p!=l for p in F))
        assert not any(p|v==(1<<n)-1 for p in pp if p.bit_count()*2>=n for v in pp)
        inc=Counter()
        for p in pp:
            t=p.bit_count()
            for l in ll:
                if l&p==l: inc[l.bit_count(),t]+=1
        return inc
    u=join(0,0)
    L,F,opts=closure((u,))
    assert L=={u}
    # Every optional plane is a generic direction/color plus an edge
    # between nonzero endpoints in different rational direction classes.
    expected={1<<(2*m+t)|join(i,j) for t in range(q+1,s)
              for a,b in product(range(q+1),repeat=2) if a!=b
              for i,j in product(groups[a],groups[b])}
    assert expected==opts
    base=incidence(L,F)
    # A color class must be a matching; an edge can occur only once.
    # A 1-factorization realizes every cardinality up to the exact maximum,
    # by taking prefixes of these disjoint colored perfect matchings.
    Y=[]
    for c,(v,h) in enumerate(product(range(1,q+1),range(q-1))):
        if c>=extra: break
        color=1<<(2*m+q+1+c)
        Y += [color|join(groups[a][j],groups[(a+v)%(q+1)][(j+h)%(q-1)])
              for a,j in product(range(q+1),range(q-1))]
    assert set(Y)<=opts and len(Y)==(m-1)*min(extra,m-q)
    assert all((p&v).bit_count()<=1 for p,v in combinations(Y,2))
    inc=base.copy(); b=len(Y)
    inc[2,3]-=12*b; inc[2,4]+=6*b
    assert incidence(L,F|set(Y))==inc
    feasible=[w for w in xs if not(w&u) and star[w]&star[u]]
    assert len(feasible)==(m-1)*(q-1)
    L,F,opts=closure((u,join(1,1)))
    assert L=={join(i,i) for i in range(m)} and not opts
    return base,b,incidence(L,F)

totals=Counter(); weakest=None
for q,ns in [(2,(12,13,14,18,22,30,38,46,54)),
             (3,(23,24,26,29,30,38,46)),
             (4,(38,39,42,50))]:
    for n in ns:
        base,b,full=build(q,n)
        gs=polynomial(n,base); gm=polynomial(n,full)
        change=polynomial(n,{(2,3):-12,(2,4):6}) if b else (0,)*len(gs)
        ts=cuts(n); uniform=nested(n,2,3)[0]
        den=[val(uniform,t) for t in ts]
        assert all((-1)**i*v>0 for i,v in enumerate(den))
        def evaluate(g): return [Q(val(g,t),v) for t,v in zip(ts,den)]
        allg=[tuple(a+y*c for a,c in zip(gs,change)) for y in range(b+1)]+[gm]
        scores=[evaluate(g) for g in allg]
        best=min((v,i,j) for i,vs in enumerate(scores) for j,v in enumerate(vs))
        z,i,j=best
        print("q,n",q,n,"one-join plane counts 0..",b,"multi joins",q*q,
              "min ratio",z,"for",("full" if i==b+1 else i),"at",ts[j],flush=True)
        if z<=0:
            print("SEPARATOR FAILURE, not a counterexample:",q,n,i,j,allg[i],flush=True)
            raise SystemExit
        if weakest is None or z<weakest[0]: weakest=(z,q,n,i,b,j,allg[i])
        totals["deletions"]+=1; totals["polynomials counted per deletion"]+=len(allg)
        totals["distinct per deletion"]+=len(set(allg)); totals["strict signs"]+=len(allg)*len(ts)
        totals["full below principal"]+=sum(a<b0 for a,b0 in zip(scores[-1],scores[0]))
        totals["full below saturated"]+=sum(a<b0 for a,b0 in zip(scores[-1],scores[-2]))
        totals["comparison signs"]+=len(ts)
        if b:
            totals["extras lower"]+=sum(a>b0 for a,b0 in zip(scores[0],scores[-2]))
            totals["extra comparison signs"]+=len(ts)
print("TOTALS",dict(totals),"WEAKEST",weakest,flush=True)
```
