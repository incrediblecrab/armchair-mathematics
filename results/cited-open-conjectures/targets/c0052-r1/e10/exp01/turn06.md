```python
from collections import defaultdict
from functools import lru_cache
from fractions import Fraction
from math import comb, factorial, gcd
from time import monotonic

# A large block in any position: (prefix, 2h+epsilon, suffix).
# Exhaust all prefix/suffix pairs of combined size <=4 and test d=1,...,6.
D = 6
LMAX = 2*(D+2)
E = 3*(LMAX//2)-2
H = 192

def choose(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def insert(F,r):
    # y,z-degree only increases, so truncation at LMAX is exact.
    G=defaultdict(int)
    for (a,b,c),weight in F.items():
        for u in range(min(r,(LMAX-b-c)//2)+1):
            L=b+c+2*u
            A=a+r-u
            U,uu=choose(A,u),choose(A-1,u-1)
            if not U: continue
            for y in range((b+r)%2,L+1,2):
                z=L-y
                j=(b+r-y)//2
                k=(c+r-z)//2
                if min(j,k)<0: continue
                assert j+k==r-u
                B,C=b+r-j,c+r-k
                V,v=choose(B,y),choose(B-1,y) if j else 0
                W,w=choose(C,z),choose(C-1,z) if k else 0
                e=(U*V-uu*v)*W-(uu*V+U*v+2*uu*v)*w
                if e:
                    assert e>0 and A-u>=0
                    G[A-u,y,z]+=weight*e
    return dict(G)

@lru_cache(None)
def base(p):
    return insert(base(p[:-1]),p[-1]) if p else {(1,0,0):1}

def getrows(p,h,eps,q):
    # The unique smallest nonroot label in (1,r-1) is the first
    # child of the root. Recoloring it gives a bijection with (r).
    F=insert(base(p or (1,)),2*h+eps-int(not p))
    for r in q: F=insert(F,r)
    N=2*h+eps+sum(p)+sum(q)
    b=N%2
    R=[[F.get((N+1-2*(d+b),2*j+b,2*(d-j)+b),0)
        for j in range(d+1)] for d in range(1,D+2)]
    return b,R

@lru_cache(None)
def mat(d):
    return tuple(tuple(sum((-1)**(j-k)*choose(j,k)*choose(d-j,i-k)
                           for k in range(j+1)) for j in range(d+1))
                 for i in range(d+1))

def angular(R):
    return tuple(sum(x*y for x,y in zip(row,R)) for row in mat(len(R)-1))

def curvature(K,b):
    return tuple(4*(((j+1)*(j+2)*K[j+2] if j+2<len(K) else 0)
                    -(j+b)**2*x) for j,x in enumerate(K))

def val(a,s):
    m,n=s.numerator,s.denominator
    x,g=a[-1],1
    for c in a[-2::-1]:
        g*=n; x=x*m+g*c
    return x

@lru_cache(None)
def mesh(d,b):
    grid=[Fraction(j,128) for j in range(-128,129)]
    def approximations(k):
        L=2*(k+b)
        a=angular([comb(L,2*j+b) for j in range(k+1)])
        vs=[val(a,s) for s in grid]
        roots=[l if x==0 else (l+r)/2 for l,r,x,y in
               zip(grid,grid[1:],vs,vs[1:]) if x==0 or x*y<0]
        assert len(roots)==k
        return roots
    A,K=approximations(d),approximations(d+1)
    pts=[Fraction(-1)]
    for j in range(d):
        assert K[j]<A[j]<K[j+1]
        pts += [(K[j]+A[j])/2,(A[j]+K[j+1])/2]
    return pts+[Fraction(1)]

def comps(k):
    if not k: yield ()
    for j in range(1,k+1):
        for p in comps(k-j): yield (j,)+p

cases=[(p,q) for n in range(5) for k in range(n+1)
       for p in comps(k) for q in comps(n-k)]

def delta(seq):
    return [v-u for u,v in zip(seq,seq[1:])]

def ray(p,eps,q):
    T2=sum(v for (a,b,c),v in base(p or (1,)).items() if b+c==2)
    assert T2>0
    coeffs=defaultdict(list)
    signs=defaultdict(list)
    for h in range(H,H+E+2):
        b,R=getrows(p,h,eps,q)
        V=[angular(row) for row in R]
        for d,row in enumerate(R,1):
            for j,x in enumerate(row): coeffs[d,j].append(x)
        for d in range(1,D+1):
            A,K=V[d-1:d+1]
            C=curvature(K,b)
            pts=mesh(d,b)
            for k,s in enumerate(pts):
                orient=(-1)**(d+1+(k+1)//2)
                signs[d,k,'K'].append(orient*val(K,s))
                signs[d,k,'C'].append(-orient*val(C,s))
                if 0<k<len(pts)-1:
                    signs[d,k,'A'].append((-1)**(d+k//2)*val(A,s))
    # For L fixed, a big insertion from S=b_old+c_old uses u=(L-S)/2
    # x-splits. Its coefficient has degree <=L+u-1 in h: the top
    # terms UVW and Uvw cancel. Only S=2 reaches 3L/2-2. For a fixed
    # subsequent block, u x-splits cost at most u extra powers of h.
    # Check the EXACT predicted harmonic leading coefficient, including
    # its scale, before using that degree bound for sign certification.
    for (d,j),seq in coeffs.items():
        L=2*(d+b); m=L//2; g=3*m-2; y=2*j+b
        scale=2**m*T2
        for r in q: scale*=comb(L+r-1,r)
        expected=Fraction(factorial(g)*scale,
                          factorial(m-1)*factorial(y)*factorial(L-y))
        for _ in range(g): seq=delta(seq)
        assert all(x==expected for x in seq),(p,eps,q,d,j,seq,expected)
    nz=0
    for key,seq in signs.items():
        assert seq[0]>0,(p,eps,q,key,"mesh failed at threshold")
        for j in range(E+2):
            assert seq[0]>=0 and (j<=E or seq[0]==0),(p,eps,q,key,j)
            nz+=int(bool(seq[0]))
            seq=delta(seq)
    return len(coeffs),len(signs),nz

def primitive(a):
    a=list(a)
    while a and not a[-1]: a.pop()
    g=gcd(*a)
    return tuple(x//g for x in a)

def product(a,b):
    if not a or not b: return ()
    c=[0]*(len(a)+len(b)-1)
    for j,x in enumerate(a):
        for k,y in enumerate(b): c[j+k]+=x*y
    return primitive(c)

def rem(a,b):
    if b[-1]<0: b=tuple(-x for x in b)
    while len(a)>=len(b):
        k=len(a)-len(b); g=gcd(a[-1],b[-1])
        q,v=b[-1]//g,a[-1]//g
        a=[q*x for x in a]
        for j,y in enumerate(b): a[k+j]-=v*y
        a=primitive(a)
    return a

def variations(lst):
    s=[v>0 for v in lst if v]
    return sum(a!=b for a,b in zip(s,s[1:]))

def taq(a,h):
    if len(a)==1: return 0
    assert a[0] and sum(a)
    a=primitive(a)
    u,v=a,rem(product(tuple(j*a[j] for j in range(1,len(a))),rem(h,a)),a)
    left,right=[a[0]],[sum(a)]
    while v:
        left.append(v[0]);right.append(sum(v))
        u,v=v,tuple(-x for x in rem(u,v))
    return variations(left)-variations(right)

def run():
    tally=[0,0,0]
    for p,q in cases:
        for eps in (0,1):
            tally=[x+y for x,y in zip(tally,ray(p,eps,q))]
    print("mixed rays",2*len(cases)*D,"h >=",H,
          "exact leading coefficients, positive mesh polynomials, positive differences",tally,flush=True)
    ct=anc=0
    start=monotonic()
    for h in range(1,H):
        for p,q in cases:
            for eps in (0,1):
                N=2*h+eps+sum(p)+sum(q)
                b,R=getrows(p,h,eps,q)
                V=[angular(row) for row in R]
                for d in range(1,min(D+1,N//2)):
                    A,K=V[d-1:d+1]
                    C=curvature(K,b)
                    e=d%2
                    A,K,C=primitive(A[e::2]),primitive(K[1-e::2]),primitive(C[1-e::2])
                    if (len(A)!=1+d//2 or taq(A,product(K,C))!=-(d//2)
                            or (e and K[0]*C[0]>=0)):
                        print("finite exception",p,2*h+eps,q,"d",d,
                              "prefix angular anchor, preceding row, curvature",A,K,C,flush=True)
                        return
                    ct+=1; anc+=d
        if monotonic()-start>165:
            print("finite h completed 1 through",h,"pairs",ct,"anchors",anc,flush=True)
            return
    print("all finite h below threshold: pairs",ct,"anchors",anc,flush=True)
run()
```
