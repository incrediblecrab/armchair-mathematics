```python
from functools import cache
from itertools import product
from collections import Counter
from fractions import Fraction
from math import gcd, prod
import sympy as sp

def cl(a):
    assert a%5
    return 1 if a%5 in (1,4) else 2
def N(n): return (5**n-1)//4
def dot(x,y): return sum(i*j for i,j in zip(x,y))%5
def block(A,B):
    return tuple(r+(0,)*len(B) for r in A)+tuple((0,)*len(A)+r for r in B)
@cache
def norms(k,e):
    if k==0:
        assert e==1
        return (1,0,0,0,0)
    a=norms(k-1,1)
    return tuple(sum(a[(i-e*j*j)%5] for j in range(5)) for i in range(5))
@cache
def core(T):
    n,k,e,m,t=T
    A=l=w=()
    if m in "RF":
        A=((0,),); l=(int(m=="F"),); w=(1,) if m=="R" else ()
    if m in "DW":
        A=((t,),) if t else ((0,1),(1,0))
        l=A[0]; w=(1,)+(0,)*(len(A)-1) if m=="W" else ()
    j=len(A) if m in "DW" else 0
    return A,l,w,k-j,cl(e*(t if j and t else 1)),n-k-(len(A)-j)
@cache
def model(T):
    A,l,w,k,e,u=core(T)
    D=([1]*(k-1)+[e] if k else [])+[0]*u
    G=tuple(tuple(v if i==j else 0 for j in range(len(D))) for i,v in enumerate(D))
    return block(A,G),l+(0,)*len(D),w+(0,)*len(D) if w else ()
@cache
def classify(G,l,inside,wn):
    nz=any(l); A=[list(r) for r in G]; b=list(l); k=0; e=1; t=0
    while A:
        I=range(len(A))
        i=next((i for i in I if A[i][i]),None)
        if i is None:
            ij=next(((i,j) for i in I for j in range(i) if A[i][j]),None)
            if ij is None: break
            i,j=ij; d=2*A[i][j]%5
            for z in I:
                if z!=i: A[z][i]=A[i][z]=(A[i][z]+A[j][z])%5
            A[i][i]=d; b[i]=(b[i]+b[j])%5
        a=A[i][i]; inv=pow(a,-1,5); J=[j for j in I if j!=i]
        t=(t+b[i]**2*inv)%5; e=cl(e*a); k+=1
        b=[(b[j]-A[j][i]*b[i]*inv)%5 for j in J]
        A=[[(A[h][j]-A[h][i]*A[i][j]*inv)%5 for j in J] for h in J]
    if inside:
        assert not any(b)
        return k,e,"W" if nz else "R",wn
    if any(b): return k,e,"F",0
    return (k,e,"D",t) if nz else (k,e,"Z",0)
@cache
def cut(G,l,w,h,t):
    i=next(i for i,v in enumerate(h) if v)
    J=[j for j in range(len(h)) if j!=i]
    c=[-h[j]*pow(h[i],-1,5)%5 for j in J]
    B=tuple(tuple((G[j][z]+a*G[i][z]+b*G[j][i]+a*b*G[i][i])%5
                  for z,b in zip(J,c)) for j,a in zip(J,c))
    v=tuple((l[j]+a*l[i])%5 for j,a in zip(J,c))
    return classify(B,v,bool(w) and dot(w,h)==0,t if w else 0)
@cache
def hyper(T):
    n,k,e,m,t=T
    if not n: return {}
    A,l,w,j,ed,u=core(T); ans=Counter()
    for s,cnt in [(-1,1)]+[(s,v-(s==0)) for s,v in enumerate(norms(j,ed))]:
        if not cnt: continue
        B=() if s<0 else (((s,),) if s else ((0,1),(1,0)))
        rem=j-len(B); re=cl(ed*(s if s>0 else 1))
        for f,fr in ((0,1),(1,5**u-1)):
            if not fr: continue
            G=block(block(A,B),((0,),) if f else ()); pad=(0,)*(len(B)+f)
            for a in product(range(5),repeat=len(A)):
                h=a+(B[0] if B else ())+((1,) if f else ())
                if not any(h): continue
                kk,ee,mm,tt=cut(G,l+pad,w+pad if w else (),h,t)
                ans[n-1,kk+rem,cl(ee*re),mm,tt]+=cnt*fr
    assert all(v%4==0 for v in ans.values())
    ans={a:v//4 for a,v in ans.items()}
    assert sum(ans.values())==N(n)
    return ans
@cache
def down(T):
    row={T:1}; out=dict(row)
    for d in range(1,T[0]+1):
        a=Counter()
        for u,v in row.items():
            for b,c in hyper(u).items(): a[b]+=v*c
        assert all(v%N(d)==0 for v in a.values())
        row={b:v//N(d) for b,v in a.items()}
        out.update(row)
    return out
@cache
def count(U,m):
    r=0
    for (n,k,e,s,t),v in down(U).items():
        if n==1 and (bool(m & (2*e if k else 1)) if s in "ZR" else not k): r+=v
    return r
@cache
def deficit(U,m):
    return min((count(U,m)-count(K,m) for K in hyper(U)),default=100)
X=1<<320
assert 8**14*prod(N(i) for i in range(1,15))<X
R=[(-X)**d for d in range(15)]
B=[(-1)**d*((X**(d+1)-1)//(X-1)) for d in range(15)]
BOT=(0,0,1,"Z",0)
def upper(T,m):
    size=down(T)
    h={b:R[T[0]-b[0]]*v for b,v in size.items() if deficit(b,m)>0}
    for a in sorted(h,reverse=True):
        n=a[0]; g=h[a]; coeff=[-g*b for b in B[:n+1]]
        for b,v in down(a).items():
            if b!=a and b in h: h[b]+=v*coeff[n-b[0]]
        h[a],r=divmod(g,size[a]); assert r==0
    return h

def indices(bits):
    while bits:
        v=bits&-bits
        yield v.bit_length()-1
        bits-=v
@cache
def proj(n):
    return tuple((0,)*i+(1,)+v for i in range(n) for v in product(range(5),repeat=n-i-1))
@cache
def hypers(n):
    P=proj(n)
    return tuple(sum(1<<j for j,v in enumerate(P) if not dot(u,v)) for u in P)
@cache
def rk(n,E):
    c=sum((E&h)==E for h in hypers(n))
    return n-next(i for i in range(n+1) if N(i)==c)
@cache
def localFH(n,E):
    r=rk(n,E)
    if r==0: return 1,1
    if r==1: return 1+X,1
    if r==2:
        s=E.bit_count()
        return (s-1)*(1+X*X)+(2*s-1)*X,(s-1)*(1+X)
    cuts={E&b for b in hypers(n)}-{E}
    seen=set(cuts); stack=list(cuts)
    while stack:
        b=stack.pop()
        if b.bit_count()<2: continue
        new={a&b for a in cuts}-seen
        seen.update(new); stack.extend(new)
    v=[0]*(r+1)
    for b in seen: v[r-rk(n,b)]+=localFH(n,b)[0]
    f=-sum(a*b for a,b in zip(v,B))
    return f,f+sum(a*b for a,b in zip(v,R))
@cache
def ghost(n,E):
    r=rk(n,E); d=n-r
    assert d>0
    if not r: return -B[n]
    return (-1)**(d+1)*X*((X**d-1)//(X-1))*localFH(n,E)[1]

@cache
def canonical(Qp,Qq,h,l,a,b):
    # w=a*p+b*q, or (5,5) if w is independent. Exact Gram and
    # dependence data classify ordered line pairs by Witt extension.
    return min((i*i*Qp%5,j*j*Qq%5,i*j*h%5,j*l%5,
                5 if a==5 else a*pow(i,-1,5)%5,
                5 if b==5 else b*pow(j,-1,5)%5)
               for i,j in product(range(1,5),repeat=2))
@cache
def local(U,m):
    n=U[0]; G,l,w=model(U); P=proj(n)
    dual=[tuple(dot(r,p) for r in G) for p in P]
    Q=[dot(p,b) for p,b in zip(P,dual)]
    L=[dot(p,l) for p in P]
    wp=() if not w else tuple(v*pow(next(i for i in w if i),-1,5)%5 for v in w)
    typ=[("out" if lq else "w" if p==wp else "iso" if not a else "anis")
         for p,a,lq in zip(P,Q,L)]
    E=sum(1<<i for i,(a,lq) in enumerate(zip(Q,L))
          if (a==0 if lq else bool(m & (2*cl(a) if a else 1))))
    assert E.bit_count()==count(U,m) and rk(n,E)==n
    I=list(indices(E)); A={i for i in I if typ[i]=="anis"}
    def key(i,j):
        a=b=5
        if w:
            p,q=P[i],P[j]
            u=next(k for k in range(n) if p[k])
            v=next(k for k in range(n) if (p[u]*q[k]-p[k]*q[u])%5)
            iv=pow((p[u]*q[v]-p[v]*q[u])%5,-1,5)
            a=(w[u]*q[v]-w[v]*q[u])*iv%5
            b=(p[u]*w[v]-p[v]*w[u])*iv%5
            if any((a*s+b*t-z)%5 for s,t,z in zip(p,q,w)): a=b=5
        return typ[j],canonical(Q[i],Q[j],dot(P[i],dual[j]),L[j],a,b)
    freq=Counter(key(i,j) for i in A for j in I if i!=j) if n==2 else {}
    np=Counter(typ[i] for i in I) if n==1 else {}
    small={E&~b for b in hypers(n) if (E&~b).bit_count()<=2}
    assert 0 not in small
    sg={}; ssum=Counter(); pairs=set()
    for bit in small:
        if bit.bit_count()==1:
            i=bit.bit_length()-1
            g=ghost(n,E^bit); sg[i]=g; ssum[typ[i]]+=g
            pairs.update((p,i) for p in A if p!=i)
            if i in A: pairs.update((i,j) for j in I if j!=i)
        else:
            i,j=indices(bit)
            if i in A: pairs.add((i,j))
            if j in A: pairs.add((j,i))
    psum=Counter()
    for i,j in pairs:
        g=ghost(n,E^(1<<i)^(1<<j))-sg.get(i,0)-sg.get(j,0)
        if g: psum[key(i,j)]+=g
    return np,freq,ssum,psum

def div(a,b):
    q,r=divmod(a,b); assert not r
    return q
def decode(h):
    a=[]
    for i in range(14):
        h,c=divmod(h,X); a.append(c)
    assert h==0 and a==a[::-1] and a[0]>0
    return tuple(a)
def solve(e,t,m):
    T=(14,14,e,"W",t); h=upper(T,m); size=down(T)
    np=Counter(); freq=Counter(); sn=Counter(); pn=Counter(); maxlost=0
    for U,g in h.items():
        n=U[0]
        if not n: continue
        d=deficit(U,m)
        if d<=2: maxlost=max(maxlost,n)
        if n>2 and d>2: continue
        assert n<=5,(U,m,d)
        v=size[U]
        npt,fr,ss,ps=local(U,m)
        for k,b in npt.items(): np[k]+=v*b
        for k,b in fr.items(): freq[k]+=v*b
        for k,b in ss.items(): sn[k]+=v*g*b
        for k,b in ps.items(): pn[k]+=v*g*b
    assert sum(freq.values())==np["anis"]*(sum(np.values())-1)
    assert all(k in freq for k in pn)
    for q in np:
        assert sum(b for (j,key),b in freq.items() if j==q)==np["anis"]*(np[q]-(q=="anis"))
    s={k:div(sn[k],v) for k,v in np.items()}
    base=h[BOT]
    hs=decode(base-s["anis"])
    hp={k:decode(base-s["anis"]-s[k[0]]-div(pn[k],v)) for k,v in freq.items()}
    return decode(base),hs,hp,maxlost

def prim(a):
    while a and not a[-1]: a.pop()
    if a:
        d=0
        for v in a: d=gcd(d,v)
        if d>1: a=[v//d for v in a]
    return a
@cache
def sturm(h):
    a=prim(list(h)); b=prim([i*a[i] for i in range(1,len(a))])
    seq=[a,b]
    while b:
        r=a[:]
        while r and len(r)>=len(b):
            d=len(r)-len(b); c=r[-1]*(1 if b[-1]>0 else -1); v=abs(b[-1])
            r=prim([z*v-(c*b[i-d] if i>=d else 0) for i,z in enumerate(r)])
        if not r: break
        a,b=b,[-v for v in r]; seq.append(b)
    if len(seq[-1])!=1:
        z=sp.Symbol("z"); P=sp.Poly.from_list(h[::-1],z)
        sf=P.sqf_part()
        if sf.degree()<P.degree():
            return sturm(tuple(map(int,sf.all_coeffs()[::-1])))
        raise ArithmeticError("signed PRS")
    def variations(s):
        s=[k>0 for k in s if k]
        return sum(a!=b for a,b in zip(s,s[1:]))
    v=variations([a[-1]*(-1)**(len(a)-1) for a in seq])
    u=variations([a[0] for a in seq])
    assert h[0]!=0
    return len(h)-1,v,u

S=10**20
def signat(h,n):
    a=0
    for i,c in enumerate(reversed(h)):
        a=-n*a+c*S**i
    return (a>0)-(a<0)
def brackets(h):
    z=sp.Symbol("z")
    P=sp.Poly.from_list([(-1)**i*h[i] for i in reversed(range(len(h)))],z)
    v=P.intervals(eps=sp.Rational(1,10**6),inf=0,sup=1)
    assert len(v)==7 and all(k==1 for iv,k in v)
    mid=[int((v[i][0][1]+v[i+1][0][0])*S/2) for i in range(6)]
    return [0]+mid
@cache
def mingap(h,bounds):
    iv=[]
    for l,r in zip(bounds,bounds[1:]):
        s=signat(h,l); assert s*signat(h,r)==-1
        while r-l>1:
            mid=(r+l)//2; v=signat(h,mid)
            if not v: l=r=mid; break
            if v==s: l=mid
            else: r=mid
        iv.append((l,r))
    assert signat(h,S)==0
    iv.append((S,S))
    gaps=[(Fraction(v[0],u[1]),Fraction(v[1],u[0])) for u,v in zip(iv,iv[1:])]
    i=min(range(6),key=lambda j:gaps[j][0])
    assert all(j==i or gaps[i][1]<g[0] for j,g in enumerate(gaps))
    return i+1,gaps[i]
def enc(v,d=15):
    return (v[0]*10**d).__floor__(),(v[1]*10**d).__ceil__()

counts=Counter(); st=Counter(); index=Counter(); extrema=[]; unique=set()
for e,t,m in product((1,2),(0,1,2),(3,5)):
    h,hs,polys,maxlost=solve(e,t,m)
    bd=tuple(brackets(h))
    ib,gb=mingap(h,bd); i1,g1=mingap(hs,bd)
    assert ib==i1==2 and g1[1]<gb[0]
    trend=Counter(); rg=[]
    for k,H in polys.items():
        cert=sturm(H); st[cert]+=1
        if cert[1]-cert[2]<cert[0]:
            print("REBUILD CANDIDATE",e,t,m,k,H,cert,flush=True)
            raise SystemExit
        i,g=mingap(H,bd); index[i]+=1
        trend["narrow" if g[1]<g1[0] else "wide" if g[0]>g1[1] else "overlap"]+=1
        extrema.append((g,e,t,m,k)); rg.append(g)
        unique.add(H)
    counts.update(trend)
    print("det,wn,mask",e,t,m,"max vulnerable rank",maxlost,
          "second orbits",len(polys),dict(trend),"range of closest ratios / 10^15",
          enc(min(rg)),enc(max(rg)),flush=True)
lo=min(extrema); hi=max(extrema)
print("TOTAL",len(extrema),"different H*",len(unique),"trends",dict(counts),
      "min-gap indices",dict(index),"square-free H* Sturm (degree,V(-inf),V(0))",dict(st))
print("MIN",lo[1:],enc(lo[0]),"MAX",hi[1:],enc(hi[0]))
```
