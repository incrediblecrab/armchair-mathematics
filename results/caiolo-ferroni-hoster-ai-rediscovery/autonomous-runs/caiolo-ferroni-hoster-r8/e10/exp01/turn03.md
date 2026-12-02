```python
from functools import cache
from itertools import product
from collections import Counter
from math import comb
from time import monotonic
import numpy as np
import sympy as sp
from scipy.sparse import csr_matrix

start = monotonic()
x = sp.Symbol("x")

@cache
def ch(q,b):
    b %= q
    return 0 if not b else (1 if pow(b,(q-1)//2,q)==1 else -1)

def qi(q,k): return (q**k-1)//(q-1)

@cache
def nv(q,n,d,b):
    b %= q
    if n==0: return int(b==0)
    if n%2: return q**(n-1)+d*ch(q,(-1)**(n//2)*b)*q**(n//2)
    return q**(n-1)+(q-1 if b==0 else -1)*d*ch(q,(-1)**(n//2))*q**(n//2-1)

def normals(q): return (0,1,next(i for i in range(2,q) if ch(q,i)<0))
def dim(T): return T[0]+T[1]
def plain(n,d,v): return (n,0,d,False,v,-2,0,0)

def reps(q,n,d,v,m):
    yield "out",(n,0,d,False,v,-1,0,1)
    for i,b in enumerate(normals(q)):
        if m & (1<<i):
            yield ("in0","in+","in-")[i],(n,0,d,False,v,-1,b,0)
            if i==0 and v==0: yield "normal",(n,0,d,False,v,1,0,0)

# In U = D (+) rad, coordinates for the marks are the dual vector v
# of the functional (zero if it is nonzero on rad), and the projection
# u of p in D.  code=-2: absent, 0: u=0, -1: independent new u,
# c>0: u=c*v. vn=None means there is no nonzero marked v.
def dot(a,b): return sum(i*j for i,j in zip(a,b))
def minus(q,a,c,b): return tuple((i-c*j)%q for i,j in zip(a,b))

@cache
def normal_vectors(q,n,d,vn,code,un,h):
    G=[]
    if vn is not None: G=[[vn]]
    if code==-1: G=[[un]] if not G else [[vn,h],[h,un]]
    k=len(G)
    det=(G[0][0]*G[1][1]-G[0][1]**2)%q if k==2 else 0
    if det:
        I=(0,1)
        inv=[[a*pow(det,-1,q)%q for a in row] for row in
             ((G[1][1],-G[0][1]),(-G[0][1],G[0][0]))]
        sd=ch(q,det)
    else:
        I=tuple(i for i in range(k) if G[i][i])[:1]
        inv=[[pow(G[I[0]][I[0]]%q,-1,q)]] if I else []
        sd=ch(q,G[I[0]][I[0]]) if I else 1
    v=tuple(int(i==0 and vn is not None) for i in range(k+1))
    u=tuple(int(i==k-1) for i in range(k+1)) if code==-1 else tuple(max(code,0)*b for b in v)
    rad=k-len(I); bdim=n-k-rad
    bd=d*sd*ch(q,-1)**rad
    assert bdim>=0 and (bdim or bd==1)
    out=[]; used=Counter()
    for a in product(range(q),repeat=k):
        pair=tuple(dot(row,a)%q for row in G)
        s=dot(a,pair)%q
        used[pair,s]+=1
        out.append((a+(0,),dot(pair,v)%q,dot(pair,u)%q,s,1))
    # For t outside span(v,u), fix its pairings and norm. Splitting
    # hyperbolic partners for the radical of span(v,u) gives this count.
    independent=(0,)*k+(1,)
    for pair in product(range(q),repeat=k):
        proj=tuple(dot(row,[pair[i] for i in I])%q for row in inv)
        free=any((pair[j]-dot([G[j][i] for i in I],proj))%q for j in range(k))
        ss=dot([pair[i] for i in I],proj)%q
        for s in range(q):
            cnt=(q**(rad-1+bdim) if free else q**rad*nv(q,bdim,bd,(s-ss)%q))-used[pair,s]
            assert cnt>=0
            if cnt: out.append((independent,dot(pair,v)%q,dot(pair,u)%q,s,cnt))
    assert sum(a[-1] for a in out)==q**n
    return v,u,out

@cache
def radical_cases(q,a,lr,code,lp):
    ar=int(lr)+int(code==0 and (not lr or lp==0))
    assert ar<=a
    cc=Counter()
    for b in product(range(q),repeat=ar):
        bc=((b[0]*lp if lr else 0)+(b[-1] if code==0 and (not lr or lp==0) else 0))%q
        for extra,wt in ((False,1),(True,q**(a-ar)-1)):
            if not wt: continue
            if not extra and not any(b): key=("zero",0,bc)
            elif not lr: key=("prop",0,bc)
            elif not extra and b[0] and not any(b[1:]): key=("prop",pow(b[0],-1,q),bc)
            else: key=("other",0,bc)
            cc[key]+=wt
    return tuple(cc.items())

@cache
def hyp(q,T):
    n,a,d,lr,vn,code,un,lp=T
    v,u,ts=normal_vectors(q,n,d,vn,code,un,0 if lr else lp)
    out=Counter()
    for t,tv,tu,s,wt in ts:
        for (kind,lam,bc),bw in radical_cases(q,a,lr,code,lp):
            present=code!=-2 and (tu+bc)%q==0
            mod=None
            if kind!="zero":
                nn,aa,dd=n,a-1,d
                ll=kind=="other"
                vv=minus(q,v,lam,t)
                ss=((vn or 0)-2*lam*tv+lam*lam*s)%q
            elif not any(t): continue
            elif s:
                nn,aa,dd=n-1,a,d*ch(q,s)
                ll=lr
                c=tv*pow(s,-1,q)%q
                vv=minus(q,v,c,t); ss=((vn or 0)-c*tv)%q
            else:
                nn,aa,dd=n-2,a+1,d*ch(q,-1)
                ll=lr or bool(tv); vv=v; ss=vn or 0; mod=t
            def red(y):
                if mod is None: return y
                j=next(i for i,c in enumerate(mod) if c)
                return minus(q,y,y[j]*pow(mod[j],-1,q)%q,mod)
            vr=red(vv) if not ll else ()
            vvnorm=ss if any(vr) else None
            newcode=-2
            if present:
                ur=red(u)
                if not any(ur): newcode=0
                else:
                    newcode=-1
                    if any(vr):
                        j=next(i for i,c in enumerate(vr) if c)
                        c=ur[j]*pow(vr[j],-1,q)%q
                        if not any(minus(q,ur,c,vr)): newcode=c
            out[(nn,aa,dd,ll,vvnorm,newcode,un if present else 0,lp if present else 0)]+=wt*bw
    assert all(c%(q-1)==0 for c in out.values())
    ans={t:c//(q-1) for t,c in out.items()}
    assert sum(ans.values())==qi(q,n+a)
    return ans

@cache
def lower(q,T):
    ans=Counter()
    for w,m in hyp(q,T).items():
        for u,k in lower(q,w).items(): ans[u]+=m*k
    n=dim(T)
    for u,k in ans.items():
        div=qi(q,n-dim(u))
        assert k%div==0
        ans[u]=k//div
    ans[T]=1
    return dict(ans)

@cache
def counts(q,T):
    n,a,d,lr,vn,code,un,lp=T
    if lr: i,b,e=n,a-1,d
    elif vn is None: i,b,e=n,a,d
    elif vn: i,b,e=n-1,a,d*ch(q,vn)
    else: i,b,e=n-2,a+1,d*ch(q,-1)
    inside=[q**b*nv(q,i,e,t)-int(t==0) for t in range(q)]
    raw=[q**a*nv(q,n,d,0)-1-inside[0],inside[0],
         sum(inside[t] for t in range(1,q) if ch(q,t)>0),
         sum(inside[t] for t in range(1,q) if ch(q,t)<0)]
    assert all(z%(q-1)==0 for z in raw)
    return tuple(z//(q-1) for z in raw)

@cache
def size(q,t,m):
    c=counts(q,t)
    z=c[0]+sum(c[i+1] for i in range(3) if m&(1<<i))-int(t[5]!=-2)
    assert z>=0
    return z

@cache
def flat(q,t,m): return all(size(q,w,m)<size(q,t,m) for w in hyp(q,t))

# F B = identity, H = F R is the unique solution of B H = R.
@cache
def fh(q,t,m):
    n=dim(t)
    if n==0: return (1,),(1,)
    lo=lower(q,t)
    assert flat(q,t,m)
    sums=[[0]*(i+1) for i in range(n)]
    for s,k in lo.items():
        if s==t or not flat(q,s,m): continue
        row=sums[dim(s)]
        for j,c in enumerate(fh(q,s,m)[0]): row[j]+=k*c
    F=[0]*(n+1); H=[0]*(n+1)
    for i,row in enumerate(sums):
        e=n-i; sign=(-1)**e; acc=0
        for j in range(n+1):
            if j<=i: acc+=row[j]
            if j>e: acc-=row[j-e-1]
            F[j]-=sign*acc
        for j,b in enumerate(row): H[j+e]+=sign*b
    H=[a+b for a,b in zip(H,F)]
    assert H[-1]==0 and H[:-1]==H[-2::-1] and H[0]>0
    return tuple(F),tuple(H[:-1])

def gamma(H):
    h=list(H); d=len(h)-1; G=[]
    for i in range(d//2+1):
        c=h[i]; G.append(c)
        for j in range(d-2*i+1): h[i+j]-=c*comb(d-2*i,j)
    assert not any(h)
    return tuple(G)

def poly(H): return sp.Poly.from_list(list(reversed(H)),x,domain=sp.ZZ)
@cache
def sturm(H):
    p=poly(H); f=p.sqf_part()
    chain=f.sturm()
    def V(ss):
        s=[i for i in ss if i]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return (p.degree(),f.degree(),V([sp.sign(g.LC())*(-1)**g.degree() for g in chain]),
            V([sp.sign(g.eval(0)) for g in chain]))

@cache
def gap(H,prec=18):
    roots=poly(H).intervals(eps=sp.Rational(1,10**prec))
    assert len(roots)==len(H)-1 and all(b<0 and m==1 for (a,b),m in roots)
    bounds=[(b/c,a/e) for ((a,b),_),((c,e),_) in zip(roots,roots[1:])]
    return min(a for a,b in bounds),min(b for a,b in bounds)

def compare(H,P):
    if H==P: return 0
    for prec in (18,32,55):
        a,b=gap(H,prec); c,d=gap(P,prec)
        if b<c: return -1
        if d<a: return 1
    return None

def interval(t):
    return int(sp.floor(t[0]*10**12)),int(sp.ceiling(t[1]*10**12))

def direct6():
    # Build actual subspaces as bitsets of projective points, by taking
    # distinct hyperplane intersections. No orthogonal types are used.
    q=3; n=6
    pts=[v for v in product(range(q),repeat=n) if next((a for a in v if a),0)==1]
    def bits(pred): return sum(1<<j for j,v in enumerate(pts) if pred(v))
    hyper=[bits(lambda v:dot(v,h)%3==0) for h in pts]
    layers=[None]*7; adj=[None]*6
    layers[6]=[(1<<len(pts))-1]
    for k in range(6,0,-1):
        ids={}; ind=[]; ptr=[0]
        for U in layers[k]:
            children={U&W for W in hyper}
            children.discard(U)
            assert len(children)==qi(q,k)
            for W in children: ind.append(ids.setdefault(W,len(ids)))
            ptr.append(len(ind))
        layers[k-1]=list(ids)
        adj[k-1]=csr_matrix((np.ones(len(ind),dtype=np.int64),ind,ptr),
                            shape=(len(layers[k]),len(ids))).T.tocsr()
    w=(0,0,0,1,1,1); m=7
    mask=bits(lambda p:dot(w,p)%3==0 or dot(p,p)%3==0)
    def orbit(p):
        if dot(w,p)%3: return "out"
        if p==w: return "normal"
        return ("in0","in+","in-")[dot(p,p)%3]
    for name,t in reps(3,6,1,0,m):
        j=next(i for i,p in enumerate(pts) if (mask>>i)&1 and orbit(p)==name)
        retained=mask^(1<<j)
        # Each trace has a unique minimum-dimensional representative: its span.
        seen=set(); ok=[]
        for layer in layers:
            traces=[U&retained for U in layer]
            a=np.array([z not in seen for z in traces])
            assert len({z for z,b in zip(traces,a) if b})==sum(a)
            seen.update(traces); ok.append(a)
        S={}
        for i in range(6,-1,-1):
            H=np.zeros((len(layers[i]),7),dtype=np.int64)
            H[:,6-i]=(-1)**(6-i)
            for k in range(i+1,7):
                A=adj[i]; old=S[k]
                assert int(abs(old).max())*int(np.diff(A.indptr).max())<2**60
                Z=A@old; div=qi(3,k-i)
                assert not (Z%div).any()
                Z//=div; S[k]=Z
                assert int(abs(Z).max())*60<2**60
                for j0 in range(k-i+1):
                    H[:,j0:]-=(-1)**(k-i)*Z[:,:7-j0]
            H[~ok[i],:]=0
            S[i]=H
        actual=tuple(map(int,S[0][0,:6]))
        assert actual==fh(3,t,m)[1]
        print("direct6",name,pts[j],"flats",tuple(int(a.sum()) for a in ok),
              "Gamma",gamma(actual),flush=True)

direct6()
print("direct checks seconds",round(monotonic()-start,1),flush=True)
for q in (3,5):
    records=[]
    for d in (1,-1):
        for v in normals(q):
            T=plain(14,d,v)
            pol=[fh(q,T,m)[1] for m in range(8)]
            selected=[]
            for m,P in enumerate(pol):
                a=compare(P,pol[1]); b=compare(gamma(P),gamma(pol[1]))
                if a!=-1 and b!=-1: continue
                selected.append(m)
                for name,t in reps(q,14,d,v,m):
                    H=fh(q,t,m)[1]; G=gamma(H); cert=sturm(G)
                    if cert[1]!=cert[2]-cert[3] or G[0]<=0:
                        f=poly(H).sqf_part()
                        while f.eval(0)==0: f=f.exquo(sp.Poly(x,x))
                        print("CHECK HIT",q,d,v,m,name,H,"sqfree/no-zero degree, count",
                              f.degree(),f.count_roots(-sp.oo,0),flush=True)
                    else:
                        records.append((d,v,m,name,a,b,compare(H,P),compare(G,gamma(P)),
                                        gap(H),gap(G),G,cert))
            print("finished",q,d,v,"selected",selected,"cumulative",len(records),
                  "seconds",round(monotonic()-start,1),flush=True)
    for tag,rr in [("H-selection",[z for z in records if z[4]==-1]),
                   ("Gamma-selection",[z for z in records if z[5]==-1]),("union",records)]:
        print("q,selection",q,tag,"count",len(rr),"Sturm",dict(Counter(z[11] for z in rr)),
              "H change",dict(Counter(z[6] for z in rr)),"Gamma change",dict(Counter(z[7] for z in rr)),
              flush=True)
        for k in (8,9):
            best=min(rr,key=lambda z:z[k][0])
            iv=(min(z[k][0] for z in rr),min(z[k][1] for z in rr))
            print("min",("H","Gamma")[k-8],"bounds / 10^12",interval(iv),
                  "one witness",best[:4],"Gamma coefficients",best[10],flush=True)
    for fun in (fh,flat,size,lower,hyp,normal_vectors,counts,radical_cases,gap,sturm):
        fun.cache_clear()
```
