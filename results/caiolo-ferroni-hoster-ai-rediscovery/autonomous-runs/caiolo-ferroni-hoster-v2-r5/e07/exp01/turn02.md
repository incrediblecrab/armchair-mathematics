```python
from functools import cache
from math import comb, factorial, gcd
from fractions import Fraction
from collections import Counter
from time import monotonic

@cache
def Q(n,k,q):
    if k==0 or k==n: return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

@cache
def span(j,k,s):
    N=(s**j-1)//(s-1)
    if k<j or k>N: return 0
    return comb(N,k)-sum(Q(j,h,s)*span(h,k,s) for h in range(j))

@cache
def adm(j,k,e,s):
    return sum(Q(j,h,s)*span(h,k,s)
               for h in range(max(0,k-e+1),min(j,k)+1))

@cache
def L(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))

def rows(n):
    return [[0]*(i//2+1) for i in range(n)]

def add(row,p,m):
    for i,c in enumerate(p): row[i]+=c*m

def finish(R,dual):
    n=len(R)
    g=[0]*((n-dual)//2+1)
    for h,row in enumerate(R):
        d=n-h
        for j,c in enumerate(L(d-dual)):
            z=c if d%2 else -c
            for i,v in enumerate(row): g[i+j]+=z*v
    return tuple(g)

@cache
def lower(f,k,q):
    if not f+k: return (1,)
    R=rows(f+k)
    for p in range(f+1):
        for h in range(k+1):
            if (p,h)!=(f,k):
                add(R[p+h],lower(p,h,q),Q(f,p,q)*comb(k,h))
    return finish(R,0)

def gamma(a,b,q,s):
    U=[]
    for j in range(b+1):
        R=rows(a+j)
        for f in range(a):
            cf=Q(a,f,q)
            for k in range(a+j-f):
                m=adm(j,k,a-f,s)
                if m: add(R[f+k],lower(f,k,q),cf*m)
        for h,p in enumerate(U): add(R[a+h],p,Q(j,h,s))
        U.append(finish(R,int(j==b)))
    return U[-1]

def prim(p):
    p=list(p)
    while p and not p[-1]: p.pop()
    if not p: return ()
    g=gcd(*p)
    return tuple(v//g for v in p)

def sturm(g):
    p=prim(g)
    seq=[p,prim([i*p[i] for i in range(1,len(p))])]
    while seq[-1]:
        a,b=seq[-2:]
        while len(a)>=len(b):
            k=len(a)-len(b)
            c=a[-1] if b[-1]>0 else -a[-1]
            z=[abs(b[-1])*v for v in a]
            for j,v in enumerate(b): z[k+j]-=c*v
            a=prim(z)
        seq.append(tuple(-v for v in a))
    h=seq[-2]
    if len(h)>1:
        z=list(p)
        out=[0]*(len(p)-len(h)+1)
        for k in reversed(range(len(out))):
            out[k],m=divmod(z[k+len(h)-1],h[-1])
            assert not m
            for j,v in enumerate(h): z[k+j]-=out[k]*v
        assert not any(z)
        return sturm(out)
    def V(vals):
        s=[x>0 for x in vals if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(p)-1,V([(-1)**(len(a)-1)*a[-1] for a in seq[:-1]]),V([a[0] for a in seq[:-1]])

# Recover the entire bivariate coefficient table for (r-1)! G.
# deg_q <= max_f f(a-f)+binom(f,2) <= binom(a,2) by flag counting.
# Signed digit packing in s: after factorial clearing, |coefficient| < 2^240.
# Indeed each flag has <=16^3 transition profiles; its lower/upper flag
# factors have l1 norms <=15! each. The transition Gaussian factors and
# spanning-subset Mobius inversion have norm <=2^15*3^13*2^27:
# ||binom(N_l,k)||_1 <= binom(l+k-1,k). Summing over S and subflags
# adds at most 2^28, and clearing denominators adds at most 14!.
BITS=256
BASE=1<<BITS
MASK=BASE-1

def coefficients(a,b):
    D=comb(a,2)
    K=factorial(a+b-1)
    vals=[gamma(a,b,z,BASE) for z in range(D+1)]
    polys=[]
    for col in zip(*vals):
        col=list(col)
        newton=[]
        for j in range(D+1):
            c,rem=divmod(col[0],factorial(j))
            assert rem==0
            newton.append(c)
            col=[v-u for u,v in zip(col,col[1:])]
        z=[]
        for j in reversed(range(D+1)):
            z=([newton[j]-j*z[0]]+[x-j*y for x,y in zip(z,z[1:])]+[z[-1]]
               if z else [newton[j]])
        terms={}
        for p,w in enumerate(z):
            w*=K
            h=0
            while w:
                c=w&MASK
                if c>=BASE//2: c-=BASE
                if c: terms[p,h]=c
                w=(w-c)>>BITS
                h+=1
            assert h<=(b-1)*(a+b-1)+1
        polys.append(terms)
    assert [sum(c*2**p*3**h for (p,h),c in T.items()) for T in polys]==[
        K*v for v in gamma(a,b,2,3)]
    return polys

def hull(T):
    top={}
    for p,h in T: top[p]=max(h,top.get(p,-1))
    out=[]
    for P in sorted(top.items()):
        while len(out)>=2:
            (p,h),(q,k)=out[-2:]
            if (k-h)*(P[0]-q)>(P[1]-k)*(q-p): break
            out.pop()
        out.append(P)
    return out

def leading(T,top,u,v):
    D=max(u*p+v*h for p,h in top)
    c=sum(z for (p,h),z in T.items() if u*p+v*h==D)
    if c: return D,c,False
    groups=Counter()
    for (p,h),z in T.items(): groups[u*p+v*h]+=z
    d=max(e for e in groups if groups[e])
    return d,groups[d],True

start=monotonic()
rays={}
slopecount=Counter()
edgecounts=Counter()
bad=[]
endpointbad=[]
cancellations=0
chambers=walls=0
example=None
for r in range(5,16):
    for a in range(2,r-1):
        b=r-a
        T=coefficients(a,b)
        tops=[hull(t) for t in T]
        slopes=sorted({Fraction(h-k,q-p) for H in tops
                       for (p,h),(q,k) in zip(H,H[1:]) if h>k})
        rays[a,b]=slopes
        slopecount.update(slopes)
        boundaries=[(0,1)]+[(s.numerator,s.denominator) for s in slopes]+[(1,0)]
        checks=[(u,v,'wall') for u,v in boundaries[1:-1]]
        checks += [(u+w,v+z,'open') for (u,v),(w,z) in zip(boundaries,boundaries[1:])]
        # Endpoints constrain degree concavity on the full open chambers,
        # since every D_i is linear between successive walls.
        for u,v in boundaries:
            D=[max(u*p+v*h for p,h in H) for H in tops]
            if any(2*y<x+z for x,y,z in zip(D,D[1:],D[2:])):
                endpointbad.append((a,b,u,v,D))
        for u,v,kind in checks:
            walls+=kind=='wall'
            chambers+=kind=='open'
            info=[leading(t,H,u,v) for t,H in zip(T,tops)]
            cancellations+=sum(c for d,z,c in info)
            D=[d for d,c,can in info]
            C=[c for d,c,can in info]
            if min(C)<=0 or any(2*y<x+z for x,y,z in zip(D,D[1:],D[2:])):
                bad.append((a,b,u,v,kind,'degree/lead',D,C))
                continue
            i=0
            while i<len(C)-1:
                j=i+1
                while j+1<len(C) and D[j+1]-D[j]==D[j]-D[j-1]: j+=1
                g=prim(C[i:j+1])
                d,vm,vz=sturm(g)
                edgecounts[kind,j-i,d,vm-vz]+=1
                if d!=j-i or vm-vz!=d:
                    bad.append((a,b,u,v,kind,'edge',i,j,D,g,d,vm,vz))
                if kind=='wall' and (example is None or j-i>example[0]):
                    example=(j-i,a,b,u,v,i,j,D,g,d,vm,vz)
                i=j
    print("symbolic rank",r,"walls",walls,"chambers",chambers,
          "issues",len(bad),"seconds",round(monotonic()-start,1),flush=True)

print("wall slope -> number of rank pairs",sorted(slopecount.items()))
print("edge tests by (kind,degree,squarefree degree,negative roots)",sorted(edgecounts.items()))
print("degree concavity endpoint violations",len(endpointbad),endpointbad[:2])
print("leading cancellations",cancellations,"edge issues",len(bad),bad[:2])
print("largest wall edge example (degree,a,b,u,v,i,j,D,primitive coefficients,d,V-,V0)",example,flush=True)

finite=Counter()
fail=[]
first=None
for scale in (1,2,4,8):
    for (a,b),ss in rays.items():
        for slope in ss:
            u,v=slope.numerator,slope.denominator
            q,s=1<<(scale*u),1<<(scale*v)
            g=gamma(a,b,q,s)
            d,vm,vz=sturm(g)
            finite[scale,len(g)-1,d,vm-vz]+=1
            if vm-vz!=d:
                fail.append((a,b,q,s,g,d,vm,vz))
                print("FINITE DEFICIT pending independent kernel inversion",fail[-1],flush=True)
            if first is None and (q>64 or s>64):
                first=(a,b,q,s,g,d,vm,vz)
        if monotonic()-start>260: break
    print("finite scale",scale,"counts so far",sum(finite.values()),
          "seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>260: break
print("finite Sturm counts",sorted(finite.items()))
print("finite deficits",len(fail),"first outside grid checkpoint",first)
```
