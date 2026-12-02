```python
from pathlib import Path
import tempfile
work = Path(tempfile.mkdtemp(prefix="quadric_chow_"))
src = r'''
from functools import cache
from itertools import product
from collections import Counter
from math import comb
import sympy as sp

@cache
def ch(q,b):
    b %= q
    return 0 if not b else (1 if pow(b,(q-1)//2,q)==1 else -1)

@cache
def nv(q,n,d,b):
    if n==0: return int(b==0)
    if n%2:
        return q**(n-1)+d*ch(q,(-1)**(n//2)*b)*q**(n//2)
    return q**(n-1)+(q-1 if b==0 else -1)*d*ch(q,(-1)**(n//2))*q**(n//2-1)

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def block(A,B):
    return tuple(tuple(r)+(0,)*len(B) for r in A)+tuple((0,)*len(A)+tuple(r) for r in B)

@cache
def principal(q,A):
    n=len(A)
    m=[list(r) for r in A]
    piv=[]
    for j in range(n):
        k=len(piv)
        h=next((i for i in range(k,n) if m[i][j]%q),None)
        if h is None: continue
        m[k],m[h]=m[h],m[k]
        inv=pow(m[k][j]%q,-1,q)
        rr=[v*inv%q for v in m[k]]
        for i in range(k+1,n):
            c=m[i][j]%q
            if c: m[i]=[(x-c*y)%q for x,y in zip(m[i],rr)]
        piv.append(j)
    # Independent Gram columns give a basis modulo the radical;
    # their principal minor is therefore nonsingular.
    k=len(piv)
    m=[[A[i][j] for j in piv]+[int(t==s) for t in range(k)]
       for s,i in enumerate(piv)]
    det=1
    for j in range(k):
        h=next(i for i in range(j,k) if m[i][j]%q)
        if h!=j: m[h],m[j]=m[j],m[h]; det=-det
        c=m[j][j]%q; det=det*c%q
        m[j]=[x*pow(c,-1,q)%q for x in m[j]]
        for i in range(k):
            if i!=j and m[i][j]:
                c=m[i][j]
                m[i]=[(x-c*y)%q for x,y in zip(m[i],m[j])]
    return tuple(piv),ch(q,det),tuple(tuple(r[k:]) for r in m)

# Type (nondegenerate dimension, radical dimension, determinant character,
# l nonzero on radical, norm of l-dual or None, u-code, <v,u>, Q(u), l(p)).
# u-code -2 = no p, 0 = p projects to zero, -1 = new independent vector,
# otherwise p projects to that scalar times the dual v of l.
@cache
def typ(q,A,l,p):
    I,d,inv=principal(q,A); n=len(I)
    li=tuple(l[i] for i in I)
    v=tuple(dot(row,li)%q for row in inv)
    lr=any((sum(A[j][i]*t for i,t in zip(I,v))-l[j])%q for j in range(len(A)))
    vn=None if lr or not any(l) else dot(v,li)%q
    if p is None: return (n,len(A)-n,d,lr,vn,-2,0,0,0)
    bp=tuple(dot(row,p)%q for row in A)
    un=dot(bp,p)%q; lp=dot(l,p)%q
    code=0 if not any(bp) else -1
    if code==-1 and vn is not None:
        j=next(i for i,x in enumerate(l) if x)
        t=bp[j]*pow(l[j],-1,q)%q
        if all((t*x-y)%q==0 for x,y in zip(l,bp)): code=t
    return (n,len(A)-n,d,lr,vn,code,0 if lr else lp,un,lp)

@cache
def core(q,T):
    n,a,d,lr,vn,code,h,un,lp=T
    G=()
    if vn is not None: G=((vn,),)
    if code==-1: G=((un,),) if not G else ((vn,h),(h,un))
    I,_,_=principal(q,G)
    J=[i for i in range(len(G)) if i not in I]
    c=len(G)+len(J)
    A=tuple(tuple(r)+tuple(int(i==j) for j in J) for i,r in enumerate(G))
    A+=tuple(tuple(int(i==j) for i in range(len(G)))+(0,)*len(J) for j in J)
    assert c<=n
    cd=principal(q,A)[1]
    ar=int(lr)+int(code==0 and (not lr or lp==0))
    assert ar<=a
    A=block(A,tuple((0,)*ar for _ in range(ar)))
    l=list(A[0]) if vn is not None else [0]*len(A)
    if lr: l[c]=1
    p=None
    if code!=-2:
        p=[0]*len(A)
        if code==-1: p[int(vn is not None)]=1
        if code>0: p[0]=code
        if lr: p[c]=lp
        if code==0 and (not lr or lp==0): p[c+int(lr)]=1
        p=tuple(p)
    return A,tuple(l),p,n-c,a-ar,d*cd

@cache
def cut(q,A,l,p,f):
    j=next(i for i,b in enumerate(f) if b)
    I=tuple(i for i in range(len(f)) if i!=j)
    t={i:f[i]*pow(f[j],-1,q)%q for i in I}
    W=tuple(tuple((A[i][k]-t[i]*A[j][k]-t[k]*A[i][j]+t[i]*t[k]*A[j][j])%q
                  for k in I) for i in I)
    ll=tuple((l[i]-t[i]*l[j])%q for i in I)
    pp=None if p is None or dot(f,p)%q else tuple(p[i] for i in I)
    return typ(q,W,ll,pp)

def dim(T): return T[0]+T[1]
def qint(q,i): return (q**i-1)//(q-1)

@cache
def hyp(q,T):
    A,l,p,b,r,bd=core(q,T)
    out=Counter()
    # Orbit of the extra functional on the unmarked nonsingular summand:
    # zero, nonzero isotropic, and each individual nonzero norm.
    for s in [None,*range(q)]:
        cnt=1 if s is None else nv(q,b,bd,s)-int(s==0)
        if not cnt: continue
        Y=() if s is None else (((s,),) if s else ((0,1),(1,0)))
        nb=b-len(Y); nd=bd*principal(q,Y)[1]
        assert nb>=0 and (nb or nd==1)
        for beta in range(1+bool(r)):
            D=block(Y,((0,),) if beta else ())
            M=block(A,D)
            ll=l+(0,)*len(D); pp=None if p is None else p+(0,)*len(D)
            tail=(Y[0] if Y else ())+((1,) if beta else ())
            wt=cnt*(q**r-1 if beta else 1)
            for head in product(range(q),repeat=len(A)):
                f=head+tail
                if not any(f): continue
                W=cut(q,M,ll,pp,f)
                U=(W[0]+nb,W[1]+r-beta,W[2]*nd,*W[3:])
                out[U]+=wt
    assert all(v%(q-1)==0 for v in out.values())
    out={u:v//(q-1) for u,v in out.items()}
    assert sum(out.values())==qint(q,dim(T))
    return out

@cache
def lower(q,T):
    row={T:1}; allrow=dict(row)
    for j in range(1,dim(T)+1):
        nxt=Counter()
        for u,w in row.items():
            for s,k in hyp(q,u).items(): nxt[s]+=w*k
        div=qint(q,j)
        assert all(w%div==0 for w in nxt.values())
        row={u:w//div for u,w in nxt.items()}
        allrow.update(row)
    return allrow

@cache
def counts(q,T):
    n,a,d,lr,vn,code,h,un,lp=T
    if lr: ni,ai,di=n,a-1,d
    elif vn is None: ni,ai,di=n,a,d
    elif vn: ni,ai,di=n-1,a,d*ch(q,vn)
    else: ni,ai,di=n-2,a+1,d*ch(q,-1)
    iso=q**a*nv(q,n,d,0)-1
    inside=[q**ai*nv(q,ni,di,b)-int(b==0) for b in range(q)]
    ans=[iso-inside[0],inside[0],
         sum(inside[b] for b in range(1,q) if ch(q,b)==1),
         sum(inside[b] for b in range(1,q) if ch(q,b)==-1)]
    assert all(z%(q-1)==0 for z in ans)
    return tuple(z//(q-1) for z in ans)

def polynomial(q,top,mask):
    whole=lower(q,top); rank=dim(top)
    sz={u:c[0]+sum(c[i+1] for i in range(3) if mask>>i&1)-int(u[5]!=-2)
        for u in whole for c in [counts(q,u)]}
    assert min(sz.values())>=0
    flats={u for u in whole if all(sz[w]<sz[u] for w in hyp(q,u))}
    assert top in flats
    # h[u] is the SUM of H*_{U,top} over the concrete flats of type u.
    # This downward push of BH*=R needs no transitivity on upper intervals.
    h={}
    for u in flats:
        e=rank-dim(u)
        h[u]=[0]*e+[(-1)**e*whole[u]]
    for t in sorted(flats,key=dim,reverse=True):
        ht=h[t]; m=dim(t)
        for u,k in lower(q,t).items():
            if u==t or u not in flats: continue
            e=m-dim(u); coeff=-(-1)**e*k
            dest=h[u]
            acc=0
            for j in range(len(dest)):
                if j<len(ht): acc+=ht[j]
                if 0<=j-e-1<len(ht): acc-=ht[j-e-1]
                dest[j]+=coeff*acc
    bot=next(u for u in flats if dim(u)==0)
    P=h[bot]
    assert P[-1]==0 and P[:-1]==P[-2::-1] and P[0]>0
    return tuple(P[:-1])

def gamma(P):
    h=list(P); d=len(h)-1; out=[]
    for i in range(d//2+1):
        c=h[i]; out.append(c)
        for j in range(d-2*i+1): h[i+j]-=c*comb(d-2*i,j)
    assert not any(h)
    return tuple(out)

x=sp.Symbol("x")
def aspoly(P): return sp.Poly.from_list(list(reversed(P)),x,domain=sp.ZZ)
@cache
def gap(P,prec=18):
    intervals=aspoly(P).intervals(eps=sp.Rational(1,10**prec))
    assert len(intervals)==len(P)-1 and all(b<0 and m==1 for (a,b),m in intervals)
    bounds=[(b/c,a/e) for ((a,b),_),((c,e),_) in zip(intervals,intervals[1:])]
    return min(l for l,r in bounds),min(r for l,r in bounds)
def compare(P,Q):
    if P==Q: return 0
    for prec in (18,32,55):
        a,b=gap(P,prec); c,d=gap(Q,prec)
        if b<c: return -1
        if d<a: return 1
    return None

def plain(r,d,vn): return (r,0,d,False,vn,-2,0,0,0)
def normals(q): return (0,1,next(i for i in range(2,q) if ch(q,i)==-1))
'''
(work/"engine.py").write_text(src)
print("WORK",work,flush=True)
exec(compile(src,"engine.py","exec"))
import json
selection={}
for q in (3,5):
    for d in (1,-1):
        for v in normals(q):
            top=plain(14,d,v)
            pol=[polynomial(q,top,m) for m in range(8)]
            tests=[(compare(P,pol[1]),compare(gamma(P),gamma(pol[1]))) for P in pol]
            selection[f"{q},{d},{v}"]=tests
            print("q,detchar,Q(w)",(q,d,v),"narrow H / Gamma",
                  [i for i,t in enumerate(tests) if t[0]==-1],
                  [i for i,t in enumerate(tests) if t[1]==-1],
                  "unresolved",sum(None in t for t in tests),flush=True)
(work/"selection.json").write_text(json.dumps(selection))
```
