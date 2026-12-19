```python
from collections import defaultdict, Counter
from functools import cache
from itertools import product
from math import comb, factorial
from fractions import Fraction

@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

# At fixed g (number of D copies marked s), f marked F copies leave
# N-m+f slots available for c. Vandermonde plus the binomial moment
# identity removes f. Crucially, G-m+g now cancels, regardless of its
# size relative to g. This chart has no restriction m<=G.
def cweight(D,E,F,g,m,k):
    N,G=D+E,E+F
    lhs=sum(C(E,m-g-f)*C(F,f)*C(N-m+f,k) for f in range(F+1))
    rhs=sum(C(F,b)*C(N-m,k-b)*C(G-b,m-g-b) for b in range(F+1))
    assert lhs==rhs
    return lhs

identities=0
for D,E,F in product(range(6),repeat=3):
    for g,m,k in product(range(D+1),range(D+E+1),range(D+E+1)):
        cweight(D,E,F,g,m,k)
        identities+=1
print("exact Vandermonde identities:",identities,flush=True)

def paths(case,r,i,k,l,m,h):
    A,D,E,F=case
    N,G=D+E,E+F
    normal=m<=N
    assert normal or E==0
    out={}
    for g in range(max(0,m-G),min(m,D)+1):
        cs=( [(b,C(D,g)*C(F,b)*C(N-m,k-b)*C(G-b,m-g-b))
               for b in range(max(0,k-N+m),min(F,k,m-g)+1)] if normal
             else [(0,C(D,k)*C(D-k,g)*C(G,m-g))] )
        for v in range(max(0,h-G),min(l,h-m+g,A+r)+1):
            free=C(A+r-v+g,l-v)*C(G-m+g,h-m+g-v)
            for p in range(max(0,v-A),min(r,v)+1):
                walk=free*C(A,v-p)*C(r,p)*C(A+G-h+p,i)
                for b,s in cs:
                    if walk*s:
                        out[b,-g,r-p,r-v]=walk*s
    return out

def weight(case,r,i,k,l,m,h,key):
    A,D,E,F=case
    N,G,H=D+E,E+F,h-r
    b,ng,pi,nu=key
    g=-ng
    top=factorial(A)*factorial(D)*C(A+G-H-pi,i)*factorial(A+nu+g)
    den=[H-m+nu+g,G-H-nu,pi-nu,A-pi+nu,r-pi,pi,l-r+nu,A-l+r+g,g]
    if m<=N:
        top*=factorial(F)*factorial(N-m)*factorial(G-b)
        den.extend([F-b,b,k-b,N-m-k+b,m-g-b,D-g])
    else:
        assert E==0 and b==0
        top*=factorial(G)
        den.extend([k,D-k-g,m-g])
    for n in den:
        top=Fraction(top,factorial(n))
    return top

def sparse(case,r):
    polys=(("", "a", "u", "au", "ut"),("", "c", "s", "su"),
           ("", "a", "t", "c", "ca", "ct", "st"),("", "a", "t", "st"),
           ("", "u", "ut"))
    W={(0,)*5:1}
    for terms,e in zip(polys,(*case,r)):
        shifts=[tuple(w.count(v) for v in "acust") for w in terms]
        for _ in range(e):
            V=defaultdict(int)
            for pt,v in W.items():
                for q in shifts:
                    V[tuple(i+j for i,j in zip(pt,q))]+=v
            W=V
    return W

def check(case,stop):
    A,D,E,F=case
    N,G=D+E,E+F
    stats=Counter()
    first=None
    def layer(r):
        actual=sparse(case,r)
        ts={}
        for load,val in actual.items():
            i,k,l,m,h=load
            if h-r>A+m or (m>N and E):
                continue
            table=paths(case,r,*load)
            assert sum(table.values())==val
            for key,v in table.items():
                assert weight(case,r,*load,key)*factorial(r)==v
            stats["factorial weights"]+=len(table)
            ts[load]=table
        return actual,ts
    left,mid=layer(0),layer(1)
    for r in range(1,stop+1):
        right=layer(r+1)
        for (i,k0,l,m,h0),L in left[0].items():
            k,h=k0+1,h0+1
            q0,q,q1=(i,k0,l,m,h0),(i,k,l,m,h),(i,k+1,l,m,h+1)
            R=right[0].get(q1,0)
            if not R:
                continue
            M=mid[0].get(q,0)
            assert (r+1)*M*M>=r*L*R
            if q0 not in left[1]:
                if G<=3:
                    assert h-r>A+m and i+m<G
                    assert m==0 or i==0 or (G==3 and i==m==1 and h+i==A+r+G)
                    stats["previous high-t charts"]+=1
                else:
                    stats["outside this chart"]+=1
                continue
            stats["joins"]+=1
            if m>G:
                stats["joins with m>G"]+=1
            if m>N:
                stats["joins using E=0 exception"]+=1
            tab=mid[1].get(q,{})
            for x,v in left[1][q0].items():
                for y,w in right[1][q1].items():
                    lo=tuple((a+b)//2 for a,b in zip(x,y))
                    hi=tuple(a+b-z for a,b,z in zip(x,y,lo))
                    assert (r+1)*tab.get(lo,0)*tab.get(hi,0)>=r*v*w
                    stats["midpoint pairs"]+=1
            if first is None and m>G+2:
                first=(r,q,(L,M,R))
        left,mid=mid,right
    print(case,dict(stats),"first m>G+2 join",first,flush=True)

# For G<=3, positive endpoints force m<=N+F-2. Thus either m<=N
# or F=3,E=0. Together with the preceding high-t charts this removes
# the bound on D completely for G=3.
for case in [(1,9,1,2),(2,8,2,1),(0,10,3,0),(1,8,0,3),
             (1,6,2,3),(2,4,1,4),(1,2,4,2)]:
    check(case,3)
```
