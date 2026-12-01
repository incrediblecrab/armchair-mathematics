```python
from math import comb, factorial
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
import sympy as sp

# Dense integer polynomials in y=q-q0, ascending coefficients.
Z, I = (), (1,)
def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)
def add(a,b):
    if len(a) < len(b): a,b = b,a
    return trim([a[i]+b[i] for i in range(len(b))]+list(a[len(b):]))
def scale(a,c):
    return tuple(c*v for v in a) if c else Z
def sub(a,b):
    return add(a,scale(b,-1))
def mul(a,b):
    if not a or not b: return Z
    if len(a)>len(b): a,b=b,a
    if len(a)==1: return scale(b,a[0])
    c=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        if v:
            for j,w in enumerate(b):
                c[i+j]+=v*w
    return tuple(c)
def divmonic(a,b):
    assert b[-1]==1
    t=list(a)
    out=[0]*(len(t)-len(b)+1)
    for i in reversed(range(len(out))):
        out[i]=c=t[i+len(b)-1]
        for j,w in enumerate(b):
            t[i+j]-=c*w
    assert not any(t)
    return trim(out)
def coeffpos(p):
    return bool(p) and p[0]>0 and min(p)>=0
def total(seq):
    a=Z
    for b in seq: a=add(a,b)
    return a

@cache
def positivity(p):
    if coeffpos(p): return "coeff"
    if not p or min(p[0],p[-1])<=0: return "unresolved"
    # Bernstein coefficients of (1-z)^n p(z/(1-z)), scaled by n!.
    n=len(p)-1
    def split(row,depth):
        if row[0]<=0 or row[-1]<=0: return False
        if min(row)>=0: return True
        if depth==8: return False
        left,right=[],[]
        for j in range(n+1):
            left.append(row[0] << (n-j)); right.append(row[-1] << (n-j))
            row=[a+b for a,b in zip(row,row[1:])]
        return split(left,depth+1) and split(right[::-1],depth+1)
    b=[v*factorial(i)*factorial(n-i) for i,v in enumerate(p)]
    return "subdiv" if split(b,0) else "unresolved"

def geometry(R,q0,eta):
    q=(q0,1)
    powers,lines=[I],[Z]
    gauss={(0,0):I}
    for n in range(1,R+1):
        lines.append(add(lines[-1],powers[-1]))
        powers.append(mul(q,powers[-1]))
        gauss[n,0]=gauss[n,n]=I
        for j in range(1,n):
            gauss[n,j]=add(gauss[n-1,j-1],mul(powers[j],gauss[n-1,j]))
    pts,jumps,adj={},{},{}
    for n in range(R+1):
        for k in range(n+1):
            for e in ((1,-1) if k else (1,)):
                T=(n,k,e); u=n-k
                z=p=m=Z
                if k:
                    s=e*eta**(k//2)
                    z=scale(lines[k-1],2)
                    if k%2:
                        v=scale(powers[k//2],s)
                        p,m=add(powers[k-1],v),sub(powers[k-1],v)
                    else:
                        v=scale(powers[k//2-1],s)
                        z=add(z,scale(v,2))
                        p=m=sub(powers[k-1],v)
                pts[T]=(add(scale(lines[u],2),mul(powers[u],z)),
                        mul(powers[u],p),mul(powers[u],m))
                assert total(pts[T])==scale(lines[n],2)
                A={}
                for U,w in [((n-1,k,e),scale(mul(powers[k],lines[u]),2)),
                            ((n-1,k-2,e*eta),z),
                            ((n-1,k-1,e),p),((n-1,k-1,-e),m)]:
                    if w:
                        assert U in pts and coeffpos(w)
                        A[U]=add(A.get(U,Z),w)
                adj[T]=A
                J=[{T:I}]
                if n: J.append(A)
                for j in range(2,n+1):
                    nums={}
                    for U,a in A.items():
                        for V,b in jumps[U][j-1].items():
                            nums[V]=add(nums.get(V,Z),mul(a,b))
                    J.append({V:divmonic(w,lines[j]) for V,w in nums.items()})
                jumps[T]=J
                for j,B in enumerate(J):
                    assert total(B.values())==scale(gauss[n,j],2**j)
    return pts,adj,jumps

def gammas(geom,mask):
    pts,adj,jumps=geom
    retained={T:total(v for i,v in enumerate(w) if mask&(1<<i))
              for T,w in pts.items()}
    flats=set()
    for T,P in retained.items():
        diffs=[sub(P,retained[U]) for U in adj[T]]
        assert all(not d or coeffpos(d) for d in diffs)
        if all(diffs): flats.add(T)
    F={(0,0,1):[I]}; out={}
    for T,J in jumps.items():
        n,k,e=T
        if not n or T not in flats: continue
        f=[Z]*(n+1); correction=f[:]
        target=(k==n and n>=5)
        for j,B in enumerate(J[1:],1):
            a=[Z]*(n-j+1)
            for U,b in B.items():
                if U in flats:
                    for i,w in enumerate(F[U]):
                        a[i]=add(a[i],mul(b,w))
            for i,v in enumerate(a):
                if j%2==0: v=scale(v,-1)
                for l in range(j+1): f[i+l]=add(f[i+l],v)
                if target: correction[i+j]=sub(correction[i+j],v)
        assert f==f[::-1]
        F[T]=f  # scaled by 2^n; J[j] was scaled by 2^j
        if target:
            h=[add(a,b) for a,b in zip(f,correction)]
            assert not h.pop() and h==h[::-1]
            g=[]
            for j in range((n-1)//2+1):
                a=h[j]; g.append(a)
                for i in range(n-2*j):
                    h[i+j]=sub(h[i+j],scale(a,comb(n-1-2*j,i)))
            assert not any(h)
            out[n,e]=tuple(g)
    assert len(out)==12
    return out

t=sp.Symbol("t")
@cache
def disc_terms(n):
    v=sp.symbols(f"g:{n+1}")
    d=sp.discriminant(sum(a*t**i for i,a in enumerate(v)),t)
    return [(ex,int(c)) for ex,c in sp.Poly(d,*v).terms()]
@cache
def disc(g):
    powers=[]
    for a in g:
        p=[I]
        for _ in range(2*(len(g)-2)): p.append(mul(p[-1],a))
        powers.append(p)
    terms=[]
    for ex,c in disc_terms(len(g)-1):
        factors=sorted((p[i] for p,i in zip(powers,ex) if i),key=len)
        term=(c,)
        for f in factors: term=mul(term,f)
        terms.append(term)
    return total(terms)

@cache
def base_sturm(g0):
    p=sp.Poly.from_list(g0[::-1],gens=t,domain=sp.QQ)
    chain=p.sturm()
    def V(v):
        w=[a>0 for a in v if a!=0]
        return sum(a!=b for a,b in zip(w,w[1:]))
    return (p.sqf_part().degree(),V([s.LC()*(-1)**s.degree() for s in chain]),
            V([s.TC() for s in chain]),V([s.LC() for s in chain]))

cert=Counter(); gaps=Counter(); limits=defaultdict(list); selected={}
for eta,q0 in ((1,5),(-1,7)):
    geom=geometry(10,q0,eta)
    for mask in range(1,7):
        for (r,e),g in gammas(geom,mask).items():
            key=(r,eta,e,mask)
            st=base_sturm(tuple(a[0] for a in g))
            tests=tuple(positivity(a) for a in (g[0],g[-1],disc(g)))
            cert[r,st,tests]+=1
            if "unresolved" in tests: print("unresolved root ray",key,tests,flush=True)
            if r in (5,6):
                a,b,c=g
                prod=mul(a,c); b2=mul(b,b)
                assert len(prod)<=len(b2)
                limit=Fraction(4*prod[-1],b2[-1]) if len(prod)==len(b2) else Fraction(0)
                limits[r].append((limit,key))
                status=positivity(sub(b2,scale(prod,8 if r==5 else 5)))
                gaps[r,status]+=1
                if status=="unresolved": print("unresolved upper bound",key,limit)
                if eta==1 and e==-1 and mask==3 and r==6:
                    selected={i:sp.Poly.from_list(w[::-1],gens=t).shift(-q0).as_expr()
                              for i,w in enumerate(g)}
    print("finished symbolic branch",eta,"base",q0,flush=True)
print("rank, base Sturm(deg,V-,V0,V+), certificates(constant,leading,discriminant), frequency")
for row in sorted(cert.items()): print(*row)
print("strict ratio bounds 1/2 and 4/5:",sorted(gaps.items()))
for r,rows in limits.items():
    peak=max(v for v,k in rows)
    print("rank",r,"limits and frequencies",sorted(Counter(v for v,k in rows).items()))
    print("limit maximizers (rank,eta,detclass,mask)",[k for v,k in rows if v==peak])
print("rank 6 eta=+ det=nonsq mask=3 exact R(q), variable t=q:",
      sp.factor(4*selected[0]*selected[2]/selected[1]**2))
```
