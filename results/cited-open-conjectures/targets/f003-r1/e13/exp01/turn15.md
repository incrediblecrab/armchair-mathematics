```python
from math import gcd, isqrt
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product as cartesian
import sympy as S
import networkx as nx
from sympy.matrices.normalforms import hermite_normal_form

# Rebuild the Ru virtual-character lattice. Its index is only 8, so its
# dual contains every irreducible in a short, exactly enumerable list.
N = 145926144000
cen = [N,24,24,96,48,7680,24,2160,245760,12,3840,15,300,40,1000,20,
       52,16,64,16,1024,20,20,29,29,28,28,28,28,116480,52,52,52,20,32,512]
ch1 = [783,0,0,3,0,15,0,0,15,0,15,0,3,0,8,0,3,1,3,1,-1,0,0,0,0,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1,-1]
ch2 = [3276,-1,1,2,1,16,-1,9,76,1,4,-1,-4,1,1,1,0,0,0,0,4,-1,-1,-1,-1,0,0,0,0,0,0,0,0,0,2,8]
top = [
 [0,1,2,3,4,1,5,6,7,3,2,6,8,6,2,3,7,6,5,1,4,3,2,1],
 [0,9,4,10,7,9,8,9,7,10,4,9],[0,11,11,12,11,7,12,11,11,12,7,11,12,11,11],
 [0,15,13,15,14,5,13,15,14,15,8,15,14,15,13,5,14,15,13,15],[0]+[16]*12,
 [0,17,18,19,20,17,18,19,8,17,18,19,20,17,18,19],
 [0,21,13,22,14,10,13,22,14,21,8,21,14,22,13,10,14,22,13,21],
 [0,23,24,24,23,23,23,23,24,23,24,24,24,23,24,24,23,24,24,24,23,24,23,23,23,23,24,24,23],
 [0,25,26,27,26,28,26,29,26,28,26,27,26,25],
 [0,30,16,31,16,30,16,32,16,32,16,31,16,29,16,31,16,32,16,32,16,30,16,31,16,30],
 [0,33,12,33,12,29,12,33],[0,34,35,34,8,34,35,34]]
pm = {}
for row in top:
    m = len(row)
    for a,c in enumerate(row):
        p = [row[a*b % m] for b in range(m//gcd(m,a))]
        assert c not in pm or pm[c]==p
        pm[c] = p
D = len(cen)
assert set(pm)==set(range(D)) and sum(N//z for z in cen)==N
def units(m): return [i for i in range(m) if gcd(i,m)==1]
@lru_cache(None)
def ram(m,k):
    g=gcd(m,k)
    return int(S.mobius(m//g)*S.totient(m)/S.totient(m//g))
t=S.Symbol('t')
@lru_cache(None)
def cycl(m):
    f=S.Poly(S.cyclotomic_poly(m,t),t)
    a,z=S.Poly(1,t),S.Poly(t,t)
    cols=[]
    for _ in range(m):
        cols.append([int(a.nth(j)) for j in range(f.degree())])
        a=(a*z).rem(f)
    return S.Matrix(cols).T
def num(q):
    p,d=q.as_numer_denom()
    return int(p) if d==1 else Q(int(p),int(d))
pack,where,grams={},{},[]
offset=0
for r in range(D):
    if r in where: continue
    m=len(pm[r]); F=cycl(m)
    for a in units(m): where[pm[r][a]]=(r,a)
    fixed=[a for a in units(m) if pm[r][a]==r]
    zero=S.zeros(F.rows,1)
    B=S.Matrix.hstack(*(sum((F[:,a*j%m] for a in fixed),zero) for j in range(m)))
    B=B[:,list(B.rref()[1])]
    piv=list(B.T.rref()[1]); d=len(piv)
    E=B*B.extract(piv,range(d)).inv()
    pos=list(range(offset,offset+d))
    pack[r]=(m,F,piv,E,pos); offset+=d
    G=S.Matrix(F.rows,F.rows,lambda i,j:ram(m,int(i-j)))
    grams.append(E.T*G*E*S.Rational(d,F.rows*cen[r]))
W=S.diag(*grams)
def rational(v):
    return tuple(v[r]*int(j==0) for r,(_,_,piv,_,_) in pack.items() for j in piv)
one=rational([1]*D)
seed=[one,rational(ch1),rational(ch2)]
assert S.Matrix(seed)*W*S.Matrix(seed).T==S.eye(3)
for s in pack:
    n=len(pm[s])
    for k in range(n):
        out=[]
        for r,(m,F,piv,E,pos) in pack.items():
            js=[a for a,c in enumerate(pm[s]) if c==r]
            v=sum((F[:,k*(a*m//n)%m] for a in js),S.zeros(F.rows,1))*S.Rational(cen[r],n)
            assert all(q.is_Integer for q in v)
            out.extend(int(v[j]) for j in piv)
        seed.append(tuple(out))
cyclic=S.Matrix(list(dict.fromkeys(seed[3:])))
prod=[[] for _ in range(D)]
for m,F,piv,E,pos in pack.values():
    for i,ii in enumerate(pos):
        for j,jj in enumerate(pos):
            v=sum((E[k,i]*E[l,j]*F[:,(k+l)%m]
                   for k in range(F.rows) if E[k,i]
                   for l in range(F.rows) if E[l,j]),S.zeros(F.rows,1))
            for u,uu in zip(piv,pos):
                if v[u]: prod[uu].append((ii,jj,num(v[u])))
def mult(x,y):
    return tuple(sum(f*x[i]*y[j] for i,j,f in row) for row in prod)
@lru_cache(None)
def adams(k):
    result=[[] for _ in range(D)]
    for r,(m,F,piv,E,pos) in pack.items():
        s,a=where[pm[r][k%m]]
        n,_,_,U,src=pack[s]
        for j,jj in enumerate(src):
            v=sum((U[l,j]*F[:,l*(m//n)*a%m] for l in range(U.rows) if U[l,j]),S.zeros(F.rows,1))
            for u,uu in zip(piv,pos):
                if v[u]: result[uu].append((jj,num(v[u])))
    return result
def psi(x,k):
    return tuple(sum(f*x[j] for j,f in row) for row in adams(k))
def exterior(x,kmax):
    out=[one,x]; ad=[None,x]+[psi(x,k) for k in range(2,kmax+1)]
    for k in range(2,kmax+1):
        ps=[mult(out[k-i],ad[i]) for i in range(1,k+1)]
        v=tuple(sum((-1)**i*a for i,a in enumerate(col)) for col in zip(*ps))
        assert all(a%k==0 for a in v)
        out.append(tuple(int(a//k) for a in v))
    return out[2:]
for x in seed[1:3]: seed.extend(exterior(x,10))

def gs(g):
    mu=[[Q(0)]*D for _ in range(D)]; B=[]
    for i in range(D):
        for j in range(i):
            mu[i][j]=(Q(g[i,j])-sum(mu[i][a]*mu[j][a]*B[a] for a in range(j)))/B[j]
        B.append(Q(g[i,i])-sum(mu[i][a]**2*B[a] for a in range(i)))
        assert B[-1]>0
    return mu,B
def reduce(M):
    G=M*W*M.T
    ix=sorted(range(D),key=lambda j:G[j,j])
    X=[list(map(int,M.row(i))) for i in ix]
    mu,B=gs(G.extract(ix,ix)); k=1
    while k<D:
        for j in range(k-1,-1,-1):
            q=round(mu[k][j])
            if q:
                X[k]=[a-q*b for a,b in zip(X[k],X[j])]
                for i in range(j): mu[k][i]-=q*mu[j][i]
                mu[k][j]-=q
        u=mu[k][k-1]
        if B[k]>=(Q(99,100)-u*u)*B[k-1]:
            k+=1; continue
        X[k],X[k-1]=X[k-1],X[k]
        mu[k][:k-1],mu[k-1][:k-1]=mu[k-1][:k-1],mu[k][:k-1]
        v=B[k]+u*u*B[k-1]
        mu[k][k-1]=s=u*B[k-1]/v
        B[k],B[k-1]=B[k]*B[k-1]/v,v
        for i in range(k+1,D):
            t0=mu[i][k]; mu[i][k]=mu[i][k-1]-u*t0; mu[i][k-1]=t0+s*mu[i][k]
        k=max(1,k-1)
    return S.Matrix(X)
M=S.Matrix(list(dict.fromkeys(seed))).T
det=abs(int(M[:,list(M.rref()[1])].det(method="domain-ge")))
for step in range(4):
    H=hermite_normal_form(M,D=det); det=abs(int(H.det()))
    X=reduce(H.T); G=X*W*X.T
    delta=G.det(method="domain-ge")
    print("Squared index",delta,flush=True)
    if delta<=64: break
    rows=[tuple(map(int,X.row(i))) for i in range(D)]
    extra={mult(a,b) for a,b in combinations_with_replacement(rows,2)}
    for a in rows: extra.update(exterior(a,6))
    M=S.Matrix(rows+sorted(extra)).T
assert delta==64

# In the reverse dual basis the Gram-Schmidt squared lengths are the
# reciprocals of those of the reduced primal basis, in reverse order.
rev=list(reversed(range(D)))
Gi=G.inv()
Y=(Gi*X).extract(rev,range(D))
mu,B=gs(Gi.extract(rev,rev))
z=[0]*D; allunits=[]
def enum(i,room):
    if i<0:
        if room==0: allunits.append(tuple(z))
        return
    shift=sum((mu[j][i]*z[j] for j in range(i+1,D) if z[j]),Q(0))
    radius=room/B[i]
    v=shift.denominator
    lim=isqrt(radius.numerator*v*v//radius.denominator)
    lo=-((lim+shift.numerator)//v)
    hi=(lim-shift.numerator)//v
    for a in range(lo,hi+1):
        z[i]=a
        enum(i-1,room-B[i]*(a+shift)**2)
    z[i]=0
enum(D-1,Q(1))
print("Exhaustive dual norm-one enumeration:",len(allunits),"signed vectors",flush=True)
assert len(allunits)>=2*D
C=S.Matrix(allunits)*Y
C=S.Matrix([list(v) for v in C.tolist() if v[0]>0 and all(q.is_Integer for q in v) and N%int(v[0])==0])
# True irreducibles have positive restriction multiplicities on cyclic groups,
# indicator in {-1,0,1}, and algebraic-integer values in each cyclotomic field.
A=C*W*cyclic.T
rr=[]
for i in range(C.rows):
    v=tuple(map(int,C.row(i)))
    if any(q<0 or not q.is_Integer for q in A.row(i)): continue
    if any(not q.is_Integer for m,F,piv,E,pos in pack.values()
           for q in E*S.Matrix([v[j] for j in pos])): continue
    indicator=(S.Matrix([psi(v,2)])*W*S.Matrix(one))[0]
    if indicator not in (-1,0,1): continue
    rr.append(v)
C=S.Matrix(rr); cross=C*W*C.T
assert all(cross[i,i]==1 for i in range(C.rows))
print("Eligible candidates:",len(rr),"degrees",sorted(v[0] for v in rr),flush=True)

# Every true character basis chooses an orthonormal basis of the span of
# each component. Enumerate all such choices, not just one LLL completion.
conflict=nx.Graph()
conflict.add_nodes_from(range(len(rr)))
conflict.add_edges_from((i,j) for i in range(len(rr)) for j in range(i) if cross[i,j])
options=[]
for comp in nx.connected_components(conflict):
    u=sorted(comp); rank=C.extract(u,range(D)).rank()
    orth=nx.complement(conflict.subgraph(u))
    opts=[sorted(cl) for cl in nx.find_cliques(orth) if len(cl)==rank]
    assert opts
    options.append(opts)
print("Ambiguous components (candidate count, number of orthobases):",
      [(len(set().union(*map(set,o))),len(o)) for o in options if len(o)>1],flush=True)

@lru_cache(None)
def at(v,c,n):
    r,a=where[c]; m,F,piv,E,pos=pack[r]
    assert n%m==0
    return tuple((j*(n//m)*a%n,num(q)) for j,q in enumerate(E*S.Matrix([v[i] for i in pos])) if q)
@lru_cache(None)
def term(i,c,h,n):
    v=rr[i]; a,b=at(v,c,n),at(v,h,n)
    return Q(sum(x*y*z*ram(n,(j-k-l)%n) for j,x in a for k,y in a for l,z in b),
             int(S.totient(n))*v[0])
certs=[]
for c in (13,15,21,22,33):
    # Minimum-order target first; every one has h=s^(|s|/2).
    m=len(pm[c]); b=m//2; h=pm[c][b]
    certs.append((c,c,1,b,h))
count=0; answers=set()
for opt in cartesian(*options):
    ids=sorted(i for sub in opt for i in sub)
    assert len(ids)==D
    # Positivity/integrality of the representation-ring structure constants
    # is necessary even if an orthobasis has every correct cyclic restriction.
    Z=C.extract(ids,range(D))
    M=S.Matrix([mult(rr[i],rr[j]) for i,j in combinations_with_replacement(ids,2)])*W*Z.T
    if any(q<0 or not q.is_Integer for q in M): continue
    led=[]
    for c,d,a,b,h in certs:
        k=Q(N,cen[c]**2)*sum(term(i,c,h,len(pm[d])) for i in ids)
        if k.denominator!=1 or not 0<=k<=N//cen[c]: break
        led.append(int(k))
    if len(led)==len(certs): answers.add(tuple(led)); count+=1
print("Admissible ordinary tables",count,"distinct collision ledgers",len(answers),flush=True)
assert answers
for cert,ks in zip(certs,zip(*sorted(answers))):
    vals=sorted(set(ks))
    print("EXACT" if len(vals)==1 else "AMBIGUOUS",("Ru",*cert),vals,flush=True)
```
