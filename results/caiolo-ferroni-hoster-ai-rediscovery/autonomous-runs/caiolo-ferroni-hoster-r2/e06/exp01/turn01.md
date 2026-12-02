```python
from math import comb, gcd, lcm, log2, floor, sqrt
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
import numpy as np
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def add(v,p,c):
    if c:
        for i,b in enumerate(p):
            v[i] += c*b

@cache
def times_q(p,j):
    # Multiply by 1+x+...+x^(j-1), using running sums.
    assert j >= 1
    s=0
    out=[]
    for i in range(len(p)+j-1):
        if i<len(p): s+=p[i]
        if i>=j: s-=p[i-j]
        out.append(s)
    return tuple(out)

def sign(e):
    return 1 if e%2 else -1

@cache
def FB(r):
    if r==0: return (1,)
    v=[0]*(r+1)
    for i in range(r):
        add(v,times_q(FB(i),r-i+1),sign(r-i)*C(r,i))
    return tuple(v)

@cache
def FP(a,m):
    # F* for B_a times L(U_{m-1,m}); m=1 is a loop.
    if m<=2: return FB(a+m-1)
    r=a+m-1
    v=[0]*(r+1)
    for u in range(r):
        count=C(a+m,u)-m*C(a,u-m+1)-C(a,u-m)
        add(v,times_q(FB(u),r-u+1),sign(r-u)*count)
    for i in range(a):
        add(v,times_q(FP(i,m),a-i+1),sign(a-i)*C(a,i))
    return tuple(v)

def gamma(p):
    assert list(p)==list(reversed(p))
    r=len(p)-1
    g=[]
    for j in range(r//2+1):
        g.append(p[j]-sum(b*C(r-2*i,j-i) for i,b in enumerate(g)))
    return tuple(g)

def table(n):
    base=[0]*(n-3)
    span={k:times_q(FB(n-k),k-3) for k in range(4,n+1)}
    for k,p in span.items():
        add(base,p,sign(k-3)*C(n,k))
    D={}
    for l in range(3,n):
        v=[0]*(n-3)
        for k in range(4,l+2):
            add(v,span[k],-sign(k-3)*(C(l,k)+(n-l)*C(l,k-1)))
        for k in range(3,l+1):
            add(v,times_q(FP(l-k,n-l),k-2),sign(k-2)*C(l,k))
        D[l]=gamma(v)
        if l<n-1: assert D[l][0]==-C(l,3)
    assert base[0]==C(n-1,3)
    return gamma(base),D

def direct(n,lines):
    # Independently enumerate flats via dual rank, build mu, then invert
    # the reduced sign-twisted reversed characteristic kernel.
    full=(1<<n)-1
    lm=[sum(1<<i for i in b) for b in lines]
    assert all((a&b).bit_count()<=1 for a,b in combinations(lm,2))
    def rankN(a):
        if a.bit_count()<=2: return a.bit_count()
        return 2 if any((a&b)==a for b in lm) else 3
    r=[a.bit_count()-3+rankN(full^a) for a in range(full+1)]
    flats=sorted((a for a in range(full+1) if all(r[a|1<<i]>r[a] for i in range(n) if not a>>i&1)),key=int.bit_count)
    bot=flats[0]
    below={b:[a for a in flats if a!=b and a&b==a] for b in flats}
    H={bot:[1]}
    mu={}
    for b in flats:
        mu[b,b]=1
        if b==bot: continue
        v=[0]*r[b]
        for a in below[b]:
            e=r[b]-r[a]
            p=[0]*(e+1)
            for w in below[b]:
                if a&w==a: p[r[w]-r[a]]+=mu[a,w]
            mu[a,b]=-sum(p)
            p[e]=mu[a,b]
            assert sum(p)==0
            s=0
            for j in range(e):
                s-=p[j]
                for i,z in enumerate(H[a]): v[i+j]+=(-1)**e*s*z
        H[b]=v
    return H[full],len(flats)

def vertices(n,base,D):
    # Fix one largest line. All other long lines have nonnegative
    # multiplicities, with at most P pairs total and B outside pairs.
    yield (2,(),1,base)
    for L in range(3,n):
        a=tuple(x+y for x,y in zip(base,D[L]))
        P=C(n,2)-C(L,2)
        B=C(n-L,2)
        sizes=list(range(3,min(L,n-L+1)+1))
        cost={i:(C(i,2),C(i-1,2)) for i in sizes}
        def vertex(items):
            den=lcm(*(q.denominator for _,q in items)) if items else 1
            g=[den*z for z in a]
            for i,q in items: add(g,D[i],q.numerator*(den//q.denominator))
            return L,tuple(items),den,tuple(g)
        yield vertex([])
        for i in sizes:
            u,v=cost[i]
            q=min(Q(P,u),Q(B,v))
            if q: yield vertex([(i,q)])
        for i,j in combinations(sizes,2):
            u,v=cost[i]; w,z=cost[j]
            det=u*z-v*w
            qi=Q(P*z-B*w,det); qj=Q(B*u-P*v,det)
            if qi>0 and qj>0: yield vertex([(i,qi),(j,qj)])

def rational_between(lo,hi):
    if not 0<lo<hi: return None
    mid=sqrt(lo*hi)
    k=floor(log2(mid))
    for bits in range(24):
        unit=Q(2)**(k-bits)
        num=round(mid/float(unit))
        if num and lo<float(num*unit)<hi:
            return num*unit
    return Q(mid)

def ev_neg(g,q):
    # q.denominator^deg times Gamma(-q)
    a=-q.numerator; b=q.denominator
    v=g[-1]; h=1
    for z in reversed(g[:-1]):
        h*=b
        v=v*a+h*z
    return v

def certificate(rows):
    d=len(rows[0][3])-1
    low=[float('inf')]*d
    high=[0.0]*d
    for L,items,den,g in rows:
        if g[0]<=0 or g[-1]<=0: return None,('endpoint',L,items)
        # Numerical roots ONLY propose rational separators, never certify.
        rr=np.roots(np.array(g[::-1],dtype=float)/float(max(map(abs,g))))
        if any(z.real>=0 or abs(z.imag)>1.e-6*abs(z.real) for z in rr):
            return None,('proposal',L,items)
        mag=sorted(-z.real for z in rr)
        low=list(map(min,low,mag)); high=list(map(max,high,mag))
    sep=[rational_between(high[i],low[i+1]) for i in range(d-1)]
    if None in sep: return None,('no common numerical gap',sep.index(None))
    mins=[None]*(d+1)
    for L,items,den,g in rows:
        vals=[g[0]]+[(-1)**j*ev_neg(g,q) for j,q in enumerate(sep,1)]+[g[-1]]
        for j,v in enumerate(vals):
            if v<=0: return None,('exact sign failure',j,L,items)
            if mins[j] is None or v*mins[j].denominator<den*mins[j].numerator:
                mins[j]=Q(v,den)
    return (sep,mins),None

x=sp.Symbol('x')
sample=[(0,1,2,3),(3,4,5),(0,6,7),(1,4,6)]
for lines in (sample,[tuple(range(7))]):
    p,nf=direct(8,lines)
    g,D=table(8)
    gg=list(g)
    for line in lines: add(gg,D[len(line)],1)
    assert gamma(p)==tuple(gg)
    poly=sp.Poly.from_list(p[::-1],gens=x)
    chain=poly.sqf_part().sturm()
    def variations(minus):
        signs=[int(sp.sign(f.LC()))*((-1)**f.degree() if minus else 1) for f in chain]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    print('DIRECT',lines,'flat count',nf,'H ascending',p,'gamma',gg,'sqf degree',poly.sqf_part().degree(),'Sturm +/- ordered from -inf',variations(True),variations(False),flush=True)

total=0
for n in range(8,41):
    base,D=table(n)
    rows=list(vertices(n,base,D))
    total+=len(rows)
    cert,reason=certificate(rows)
    if cert is not None:
        sep,mins=cert
        print('PASS',n,'vertices',len(rows),'min margin',str(min(mins)),'separators magnitudes',','.join(map(str,sep)) if n in (8,16,24,32,40) else '-',flush=True)
        if n==8: print('n=8 exact LP minima',list(map(str,mins)),'base',base,'D',D,flush=True)
    else:
        failures=[]
        for L in range(2,n):
            sub=[v for v in rows if v[0]==L]
            c,bad=certificate(sub)
            if bad: failures.append((L,bad))
        print('STRATIFIED',n,'vertices',len(rows),'global issue',reason,'failed strata',failures,flush=True)
print('TOTAL VERTICES',total)
```
