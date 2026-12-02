```python
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import comb, factorial, log2
import sympy as sp

def gamma(h):
    d=len(h)-1
    assert h==h[::-1]
    g=[]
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

def polynomial(n,ls,ps):
    inc=Counter()
    for p in ps:
        pc=p.bit_count()
        for l in ls:
            if l&p==l: inc[l.bit_count(),pc]+=1
    g=[Q(0)]*((n-5)//2+1)
    for (l,p),m in inc.items():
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

def margins(n,g):
    base=nested(n,2,3)[0]
    den=[val(base,t) for t in cuts(n)]
    assert all((-1)**i*v>0 for i,v in enumerate(den))
    return tuple(Q(val(g,t),v) for t,v in zip(cuts(n),den))

def geom(q,n):
    # Deletion = two affine F_q^2 layers with all their directions on R,
    # and otherwise generic points on R, realized over F_q(T).
    m=q*q; d=n-1; s=d-2*m; assert s>=q+1
    R=((1<<s)-1)<<(2*m)
    A=(1<<m)-1; B=A<<m
    P={R|A,R|B}; L={R}
    xs=[(1<<i)|(1<<(m+j)) for i in range(m) for j in range(m)]
    L.update(xs)
    def mult(a,b):
        if q!=4: return a*b%q
        r=0
        while b:
            if b&1: r^=a
            a<<=1; b>>=1
            if a&4: a^=7
        return r
    def sub(a,b): return a^b if q==4 else (a-b)%q
    for t in range(s):
        z=1<<(2*m+t)
        parts={}
        for i in range(m):
            x,y=divmod(i,q)
            c=sub(y,mult(t,x)) if t<q else x if t==q else i
            parts[c]=parts.get(c,0)|(1<<i)
        for u in parts.values():
            L.update((z|u,z|(u<<m)))
            for v in parts.values(): P.add(z|u|(v<<m))
    return L,P,{R|A,R|B},set(xs)

def close(n,data,seeds):
    ls,ps,cover,xs=data
    star={l:{p for p in ps if p&l==l} for l in xs}
    K=set(seeds)
    while True:
        F=set.union(*(star[l] for l in K)); new=set()
        for p,q in combinations(F,2):
            u=p&q
            if u.bit_count()>=2:
                assert u in xs
                new.add(u)
        if new<=K: break
        K.update(new)
    assert not(F&cover)
    assert all(not(l&k) and star[l]&star[k] for l,k in combinations(K,2))
    assert all(l&p in (0,l) for l in K for p in F)
    # A further minimal plane would be disjoint from every selected line
    # and could share no old line with a forced plane.
    opts=[p for p in ps-F-cover if all(not(p&l) for l in K)
          and all((p&f).bit_count()<2 for f in F)]
    return K,F,len(opts)

def extension(n,data,L,F):
    ls,ps,cover,xs=data; d=n-1; e=1<<d
    ll={l|(e if l in L else 0) for l in ls}
    ll.update(e|(1<<i) for i in range(d) if all(not(l>>i&1) for l in L))
    pp={p|(e if p in F else 0) for p in ps}
    pp.update(e|l for l in ls if all(l&p!=l for p in F))
    assert not any(p|q==(1<<n)-1 for p in pp if p.bit_count()*2>=n for q in pp)
    return ll,pp

def direct(n,ls,ps):
    # Independent inversion on individual dual flats, using subset zeta sums.
    E=(1<<n)-1
    rank=bytearray([4])*(E+1)
    for flats,k in ((ps,3),(ls,2)):
        for f in flats:
            a=f
            while a:
                rank[a]=min(rank[a],k); a=(a-1)&f
    rank[0]=0
    for i in range(n): rank[1<<i]=1
    cyclic=[]
    for u in range(E+1):
        a=u
        while a:
            b=a&-a
            if rank[u^b]!=rank[u]: break
            a-=b
        else: cyclic.append(u)
    r=n-4; B=1<<(factorial(n).bit_length()+n+1)
    D=[(-1)**j*((B**(j+1)-1)//(B-1)) for j in range(r+1)]
    z=[u.bit_count()-rank[u] for u in range(E+1)]
    h={0:1}
    for u in cyclic[1:]:
        j=z[u]; s=(-B)**j-D[j]; v=(u-1)&u
        while v:
            if v in h: s-=D[j-z[v]]*h[v]
            v=(v-1)&u
        h[u]=s
    g=h[E]; out=[]
    for _ in range(r): g,a=divmod(g,B); out.append(a)
    assert g==0
    return len(cyclic),tuple(out),gamma(out)

for n,q in ((12,2),(14,2),(18,2),(22,2),(23,3),(30,2),(30,3),(38,2),(38,3),(38,4)):
    data=geom(q,n); ls,ps,cov,xs=data; m=q*q
    line=lambda i,j: (1<<i)|(1<<(m+j))
    u=line(0,0)
    # Normalize the first join by independent translations. For a second
    # join to be coplanar its two nonzero endpoints must be proportional.
    # Common GL(2,q) and independent scalar layer dilation act transitively.
    feasible=[v for v in xs if not(v&u) and any((v|u)&p==(v|u) for p in ps)]
    assert len(feasible)==(m-1)*(q-1) and line(1,1) in feasible
    record=[]
    for seeds in ((u,),(u,line(1,1))):
        L,F,k=close(n,data,seeds)
        if len(seeds)==2: assert L=={line(i,i) for i in range(m)} and not k
        if n==2*m+q+2: assert k==0
        ll,pp=extension(n,data,L,F)
        g=polynomial(n,ll,pp)
        vs=margins(n,g)
        j=min(range(len(vs)),key=vs.__getitem__); record.append((vs,g))
        print("n,q,joins,extra-plane options remaining",n,q,len(L),k,
              "min ratio",str(vs[j]),"cut",str(cuts(n)[j]),"positive",all(v>0 for v in vs),flush=True)
        if n==12 or min(vs)<=0:
            nf,h,g2=direct(n,ll,pp)
            assert g2==g
            f=sp.Poly.from_list(list(h[::-1]),sp.Symbol("x")).sqf_part()
            print("actual dual flats",nf,"H ascending",h,"Gamma",g,"sqf degree",f.degree(),
                  "nonpositive root count",f.count_roots(-sp.oo,0),flush=True)
        if len(seeds)==2 and n==38: print("Gamma at n=38",g,flush=True)
    s,t=record[0][0],record[1][0]
    print("matching lowered",sum(a>b for a,b in zip(s,t)),"of",len(s),"separator ratios",flush=True)
```
