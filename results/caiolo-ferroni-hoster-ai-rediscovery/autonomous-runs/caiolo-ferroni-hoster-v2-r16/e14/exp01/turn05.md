```python
from functools import cache
from itertools import product
from math import comb, isqrt
from time import monotonic
from collections import Counter
import sympy as sp

# Same family, higher truncation ranks. Work directly in the gamma basis:
# J_h is the gamma polynomial of 1+x+...+x^h at center h/2.
@cache
def J(h):
    return tuple((-1)**i * comb(h-i, i) for i in range(h//2+1))

@cache
def gb(v,n,k):
    if not 0 <= k <= n:
        return 0
    k = min(k,n-k)
    if k == 0:
        return 1
    return gb(v,n-1,k-1) + v**k*gb(v,n-1,k)

def add_product(out, a, b, sign):
    for i,c in enumerate(a):
        if c:
            c *= sign
            for j,v in enumerate(b):
                out[i+j] += c*v

def engine(p,q):
    @cache
    def inW(s,h,j):
        row = []
        for b in range(min(j,h)+1):
            N = gb(p,h,b)*sum((-1)**i*p**comb(i,2)*gb(p,h-b,i)*
                              gb(q,s-b-i,j-b-i)
                              for i in range(min(h-b,j-b)+1))
            if N:
                row.append((b,N))
        return row

    def proper_rows(s,h,l,cap):
        rows = [[0]*(z//2+1) for z in range(cap+1)]
        for j in range(min(s,cap)+1):
            for b,N in inW(s,h,j):
                for k in range(min(l,cap-j)+1):
                    count = N*gb(p,l,k)*p**((h-b)*k)
                    row = rows[j+k]
                    for i,c in enumerate(F(j,b,k)):
                        row[i] += count*c
        return rows

    @cache
    def F(s,h,l):
        r=s+l
        if not r:
            return (1,)
        out=[0]*(r//2+1)
        for z,row in enumerate(proper_rows(s,h,l,r-1)):
            add_product(out,row,J(r-z),(-1)**(r-z+1))
        return tuple(out)

    def gammas(m,d,ranks):
        rows=proper_rows(d,d,m-d,max(ranks)-1)
        for r in ranks:
            out=[0]*((r-1)//2+1)
            for z in range(r):
                # U_g-D_g=(-1)^(g+1)(1+...+x^(g-1)).
                add_product(out,rows[z],J(r-z-1),(-1)**(r-z+1))
            yield r,tuple(out)
    return gammas

def dyadic_sqrt(a,b):
    # Positive rational within 2^-15 relative error of sqrt(a/b).
    shift=16-(a.bit_length()-b.bit_length())//2
    if shift>=0:
        return isqrt((a<<(2*shift))//b),1<<shift
    return isqrt(a//(b<<(-2*shift)))<<(-shift),1

def homogeneous_at_minus(g,num,den):
    v,power=g[-1],1
    for c in reversed(g[:-1]):
        power *= den
        v = -num*v+c*power
    return v

X=sp.Symbol("t")
def certify(g):
    assert min(g)>0
    k=len(g)-1
    if k==2:
        delta=g[1]**2-4*g[0]*g[2]
        return ("quadratic",None) if delta>=0 else ("FAIL",delta)
    # Strictly ordered rational sign separators suffice; otherwise run
    # exact real-root isolation, counting multiplicities, before deciding.
    last,ld=0,1
    for i in range(1,k):
        n,d=dyadic_sqrt(g[i-1],g[i+1])
        if n*ld<=last*d or (-1)**i*homogeneous_at_minus(g,n,d)<=0:
            break
        last,ld=n,d
    else:
        return "rational separators",None
    P=sp.Poly.from_list(list(reversed(g)),gens=X,domain=sp.ZZ)
    intervals=P.intervals(sup=0)
    if sum(mult for _,mult in intervals)!=k:
        return "FAIL",intervals
    return "root isolation",None

assert dict(engine(2,4)(5,4,[5]))[5] == (65536,204352,31000)
assert dict(engine(2,8)(13,7,[5]))[5] == (570629889284112384,2482856454701705216,476095180586417344)

start=monotonic()
fields=[(p,e) for e in (2,3,4,6,10,20) for p in (2,3,5,11)]
fields += [(31,2),(31,3),(101,2),(101,3),(2,40),(3,32),(5,24)]
stats=Counter()
rankcounts=Counter()
weakest={}
completed=[]
for p,e in fields:
    q=p**e
    gamma=engine(p,q)
    geometries=0
    for m in (*range(6,16),18,24):
        dims=range(2,m) if m<=15 else (2,3,4,5,6,8,m//2,m-4,m-3,m-2,m-1)
        for d in sorted(set(dims)):
            ranks=range(6,min(15,m)+1)
            for r,g in gamma(m,d,ranks):
                how,detail=certify(g)
                if how=="FAIL":
                    print("COUNTEREXAMPLE (p,m,d,e,R)",(p,m,d,e,r),
                          "gamma ascending",g,"exact discriminant or nonpositive real isolators with multiplicities",detail,flush=True)
                    raise SystemExit
                stats[how]+=1
                rankcounts[r]+=1
                # Track the tightest normalized Newton inequality at each rank.
                k=len(g)-1
                for i in range(1,k):
                    num=g[i]**2*i*(k-i)
                    den=g[i-1]*g[i+1]*(i+1)*(k-i+1)
                    floor=10000*num//den
                    if r not in weakest or floor<weakest[r][0]:
                        weakest[r]=(floor,(p,m,d,e,i))
            geometries+=1
    completed.append((p,e))
    print("finished (p,e)",(p,e),"geometries",geometries,
          "cumulative rank tuples",sum(stats.values()),"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>210:
        break
print("completed (p,e)",completed)
print("exact certificate counts",dict(stats),"rank totals",dict(rankcounts))
print("smallest floor(10000*normalized Newton ratio) and witness (p,m,d,e,i) at each R:",weakest)
```
