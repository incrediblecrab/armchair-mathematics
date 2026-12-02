```python
from functools import cache
from itertools import combinations
from math import comb, lcm

# J(C): dualize the rank-four nested matroid with just the inequalities
# |I intersect F| <= rk(F) for F in C, then truncate to r.
# In the dual the nested cuts are on complements, with caps
# |E-F| - 4 + rk(F). Z packs the nonnegative gamma coefficients exactly.
Z = 1 << 180
D = [1, -1]
for i in range(2, 22):
    D.append(-D[-1]-Z*D[-2])

@cache
def boolean(d):
    if not d:
        return 1
    return -sum(comb(d,i)*boolean(i)*D[d-i] for i in range(d))

@cache
def row(n, cuts, d, j):
    # Sum of normalized F*([0,F] x Boolean(j)) over rank-d flats.
    if not cuts:
        return comb(n,d)*boolean(d+j) if d <= n else 0
    p,b = cuts[-1]
    if n > p:
        return sum(comb(n-p,u)*row(p,cuts,d-u,j+u)
                   for u in range(min(n-p,d)+1))
    if d < b:
        return row(n,cuts[:-1],d,j)
    if d > b:
        return 0
    if b == 0:
        return boolean(j)
    return -sum(comb(j,h)*row(n,cuts[:-1],e,h)*D[b-e+j-h]
                for e in range(b) for h in range(j+1)) - sum(
                    comb(j,h)*row(n,cuts,b,h)*D[j-h] for h in range(j))

@cache
def nested(n,r,cuts):
    enc = sum(row(n,cuts,d,0)*D[r-d-1] for d in range(r))
    ans = []
    for _ in range((r-1)//2+1):
        enc, v = divmod(enc,Z)
        ans.append(v)
    assert enc==0 and sum(ans)<=n**r
    return tuple(ans)

@cache
def increment(n,r,chain):
    cuts = tuple((n-f,n-f-4+i) for i,f in reversed(chain))
    if any(b>=r for _,b in cuts):
        return (0,)*((r+1)//2)
    assert all(0<=b for _,b in cuts)
    ans = [0]*((r+1)//2)
    for k in range(len(cuts)+1):
        for sub in combinations(cuts,k):
            for i,v in enumerate(nested(n,r,sub)):
                ans[i] += (-1)**(len(cuts)-k)*v
    return tuple(ans)

def verify_checkpoint():
    sizes=(2,1,1,1,2,1,2,1)
    n,r=sum(sizes),7
    A,B=7,56
    def rk(x):
        return min(2,(x&A).bit_count())+min(2,(x&B).bit_count())+(x>>6).bit_count()
    size=[sum(a for i,a in enumerate(sizes) if x>>i&1) for x in range(256)]
    flats=[x for x in range(1,255) if 1<=rk(x)<=3 and
           all(rk(x|1<<i)>rk(x) for i in range(8) if not x>>i&1)]
    for chosen,expected in [((),(105,7701,35997,10712)),
                            ((79,),(95,6801,31549,9354)),
                            ((151,),(95,6801,31549,9354)),
                            ((79,151),(85,5901,27101,7996))]:
        fs=sorted([(rk(x),x) for x in flats if rk(x)<3 or
                   not any(x&h==x for h in chosen)]+[(3,h) for h in chosen])
        def chains(start,last,C):
            yield C
            for j in range(start,len(fs)):
                i,x=fs[j]
                if x!=last and x&last==last:
                    yield from chains(j+1,x,C+((i,size[x]),))
        g=tuple(map(sum,zip(*(increment(n,r,C) for C in chains(0,0,())))))
        assert g==expected,(chosen,g,expected)
    print("nested-chain expansion matches all four direct checkpoint polynomials",flush=True)

# For the rank-word valuation, expand over chains C of internal primal
# flats, summing increment(C). Equivalently, the coefficient of J(C)
# is sum_{D containing C} (-1)^(|D|-|C|).
#
# Distribute each partial chain over saturated flags extending it.
# Within each gap, choose successive points uniformly outside the
# preceding flat in the gap's restriction. For a fixed point of size a
# on a fixed line of size b, the increments j=c-b of the planes through
# this line partition h=n-b. This enforces the shared-line constraint
# even in the optimization over a superset of realizable packings.
def test(n,r,tests):
    L=lcm(*range(1,n+1))**2
    worst=[]
    for order,(u,v) in enumerate(tests,1):
        degree=(r-1)//2
        factors=[(-1)**order*(-u)**i*v**(degree-i) for i in range(degree+1)]
        @cache
        def value(C):
            return sum(x*y for x,y in zip(factors,increment(n,r,C)))

        def minpart(total,weights):
            dp=[0]+[None]*total
            for i in range(1,total+1):
                dp[i]=min((x+dp[i-j] for j,x in weights.items()
                           if j<=i and dp[i-j] is not None),default=None)
            return dp

        pt={}
        for a in range(1,min(8,n-7)+1):
            # There are at least 7 other simple points. Through this point
            # at most one line can have increment >8 (its original block).
            pc=((1,a),)
            line={}
            for q in range(1,min(32,n-a-5)+1):
                b=a+q
                h=n-b
                lc=((2,b),)
                pre=(L//(n*(n-a))*a*q*value(())
                     +L//(n-a)*q*value(pc)
                     +L//b*a*value(lc)
                     +L*value(pc+lc))
                corr={}
                for j in range(max(1,h-r),h):
                    c=b+j
                    hc=((3,c),)
                    corr[j]=(L//(c*(c-a))*a*q*value(hc)
                             +L//(c-a)*q*value(pc+hc)
                             +L//b*a*value(lc+hc)
                             +L*value(pc+lc+hc))
                if h>2*r:
                    # At most one active part; singleton fillers are free.
                    penalty=min(0,min(corr.values(),default=0))
                else:
                    penalty=minpart(h,{j:corr.get(j,0) for j in range(1,h)})[-1]
                line[q]=pre+penalty
            small=minpart(n-a,{q:w for q,w in line.items() if q<=8})
            candidates=[small[-1]] if small[-1] is not None else []
            candidates += [w+small[n-a-q] for q,w in line.items()
                           if q>8 and small[n-a-q] is not None]
            if candidates:
                pt[a]=min(candidates)
        bound=minpart(n,pt)[-1]
        assert bound is not None
        worst.append((bound,L))
    return worst

verify_checkpoint()
tests_by_rank={
    5:((1,4),),6:((1,8),),
    7:((1,8),(1,1)),8:((1,8),(1,2)),
    9:((1,32),(1,4),(2,1)),10:((1,32),(1,5),(1,1))
}
from fractions import Fraction
for r,tests in tests_by_rank.items():
    fail=[]
    mins=[None]*len(tests)
    top=120 if r<=6 else 42
    for n in range(r+4,top+1):
        out=test(n,r,tests)
        bad=tuple(i+1 for i,(w,L) in enumerate(out) if w<=0)
        if bad:
            fail.append((n,bad))
        for i,(w,L) in enumerate(out):
            pair=(Fraction(w,L),n)
            if mins[i] is None or pair<mins[i]:
                mins[i]=pair
        increment.cache_clear()
        nested.cache_clear()
        row.cache_clear()
    print("rank",r,"n through",top,"separators",tests,
          "failed bounds",fail,"minimum signed bounds",mins,flush=True)
```
