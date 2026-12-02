```python
from functools import cache
from math import comb, factorial, gcd
from collections import Counter
from time import monotonic

# Balanced Kronecker encoding of the entire t-polynomial, not a fit to samples.
# Multiplying by 19! clears denominators: a flag selects its largest open
# Y only once; all smaller Y's are selected inside that fixed finite set.
BITS = 304
BASE = 1 << BITS
DEN = factorial(19)
try:
    from gmpy2 import mpz
except ImportError:
    mpz = int

@cache
def ga(n,k,s):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return mpz(1)
    return ga(n-1,k-1,s) + (ga(n-1,k,s) << (s*k))

def fold(rows,r,aug):
    n = r+int(aug)
    p = [0]*(n+1)
    for m in range(r):
        h = r-m
        for i,c in enumerate(rows[m]):
            v = c if h&1 else -c
            p[i] += v
            p[i+h+int(aug)] -= v
    for i in range(1,n): p[i] += p[i-1]
    return tuple(p[:n])

def accum(row,p,c):
    for i,v in enumerate(p): row[i] += c*v

@cache
def open_aug(f,j,s):
    if f+j == 0: return (1,)
    rows = [[0]*(m+1) for m in range(f+j)]
    for i in range(f+1):
        for v in range(j+1):
            if i+v < f+j:
                accum(rows[i+v],open_aug(i,v,s),ga(f,i,s)*comb(j,v))
    return fold(rows,f+j,True)

@cache
def eligible(k,j,L,s):
    if L > min(k,j): return 0
    if L == 0: return comb(int(((mpz(1)<<(s*k))-1)//((mpz(1)<<s)-1)),j)
    return eligible(k,j,L-1,s)-ga(k,L-1,s)*eligible(L-1,j,L-1,s)

def encoded(u,v):
    s,h = BITS*u,BITS*v
    for a in range(2,11):
        closed = []
        for b in range(11):
            n = a+b
            rows = [[0]*(i+1) for i in range(n)]
            for f in range(a):
                for j in range(n-f):
                    c = eligible(b,j,max(0,j-a+f+1),h)
                    if c: accum(rows[f+j],open_aug(f,j,s),ga(a,f,s)*c)
            for k,p in enumerate(closed): accum(rows[a+k],p,ga(b,k,h))
            closed.append(fold(rows,n,True))
            for r in range(a+2,n+1):
                H = fold(rows,r,False)
                assert H == H[::-1]
                R = r-1
                g = []
                for i in range(R//2+1):
                    g.append(H[i]-sum(c*comb(R-2*j,i-j) for j,c in enumerate(g)))
                yield (a,b,r),tuple(DEN*c for c in g)

# Bound on ||19! g_i||_1 in the variable t, valid also after t -> t^u,t^v
# in the two field sizes. For any one rank flag, choose the open/closed
# transition and the nondecreasing first ranks; closed ranks are forced.
# Two extra second ranks select the closure and the Mobius inversion term.
# The resulting two subspace flags have Gaussian multinomials of norms
# <=10! each. The Mobius power has norm 1. The spanning-subset binomial
# has norm <= binom(10+19-1,19); nested subsets inside it cost <=19!.
# Finally there are <=4^19 terms in the flag-h formula for any g_i.
BOUND = (DEN*20*comb(29,10)*121*factorial(10)**2*
         comb(28,19)*factorial(19)*4**19)
assert 4*BOUND < BASE

def leading(x):
    assert x>0
    e = int(x.bit_length())//BITS
    c = int((x+(mpz(1)<<(BITS*e-1)))>>(BITS*e)) if e else int(x)
    assert 0 < c <= BOUND
    return e,c

def prim(p):
    while p and not p[-1]: p.pop()
    d = gcd(*p)
    return [c//d for c in p] if d else []

def changes(seq):
    seq=[x>0 for x in seq if x]
    return sum(a!=b for a,b in zip(seq,seq[1:]))

@cache
def edge_sturm(poly):
    A=prim(list(poly))
    B=prim([i*A[i] for i in range(1,len(A))])
    C=[A]
    while B:
        C.append(B)
        rem=A
        while len(rem)>=len(B):
            shift=len(rem)-len(B)
            lc=B[-1]
            c=rem[-1] if lc>0 else -rem[-1]
            rem=[abs(lc)*v for v in rem]
            for j,v in enumerate(B): rem[shift+j]-=c*v
            rem=prim(rem)
        A,B=B,[-v for v in rem]
    return (len(poly)-len(C[-1]),
            changes([p[-1]*(-1)**(len(p)-1) for p in C]),
            changes([p[0] for p in C]))

def edges(L):
    hull=[]
    for j,(y,_) in enumerate(L):
        while len(hull)>=2:
            i,k=hull[-2:]
            if (L[k][0]-L[i][0])*(j-k) > (y-L[k][0])*(k-i): break
            hull.pop()
        hull.append(j)
    for i,k in zip(hull,hull[1:]):
        dy=L[k][0]-L[i][0]
        p=[c if (y-L[i][0])*(k-i)==dy*(j-i) else 0
           for j,(y,c) in enumerate(L[i:k+1],i)]
        yield i,k,dy,tuple(prim(p))

start=monotonic()
for u,v in [(1,1),(1,2),(2,1),(1,3),(3,1)]:
    stat=Counter()
    slopes=Counter()
    issues=[]
    sample=None
    for key,g in encoded(u,v):
        stat["cases"]+=1
        L=[leading(x) for x in g]
        ee=list(edges(L))
        sample=(key,[l[0] for l in L],[(i,k,p) for i,k,dy,p in ee])
        for i,k,dy,p in ee:
            stat["edges"]+=1
            g0=gcd(abs(dy),k-i)
            slopes[(dy//g0,(k-i)//g0)]+=1
            sf,vm,vz=edge_sturm(p)
            if 0 in p or sf!=k-i or vm-vz!=sf:
                stat["edges_with_gaps"]+=int(0 in p)
                stat["multiple_root_edges"]+=int(sf!=k-i)
                stat["not_all_negative_edges"]+=int(vm-vz!=sf)
                if len(issues)<6: issues.append((key,i,k,dy,p,(sf,vm,vz)))
    print("rates",u,v,dict(stat),"slopes",dict(sorted(slopes.items())),
          "issues",issues,"last case",sample,"seconds",round(monotonic()-start,1),flush=True)
```
