```python
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import lru_cache
from math import isqrt
from time import monotonic
import numpy as np
import sympy as sp

# Test J1, a sporadic group not yet screened. No subgroup catalogue is
# needed for a negative result: if n=[G:H], each distance layer is a
# union of H-orbits of sizes dividing |H|, with at most 12 orbits in total.
# Sieve a superset of the arrays of ALL such coset actions. A surviving
# formal win would require a subsequent double-coset realization.
G = 175560
x = sp.Symbol("x")
X = sp.Poly(x, x, domain=sp.QQ)
ONE = sp.Poly(1, x, domain=sp.QQ)

@lru_cache(maxsize=60000)
def divisors(n):
    low = [i for i in range(1, isqrt(n)+1) if n%i == 0]
    return tuple(low + [n//i for i in reversed(low) if i*i != n])

def full_intersections(b, c, sizes):
    d, k = len(b)-1, b[0]
    a = [k-i-j for i,j in zip(b,c)]
    T = np.diag(a) + np.diag(b[:-1],1) + np.diag(c[1:],-1)
    prev, cur = np.eye(d+1,dtype=np.int64), T
    remaining = np.array(sizes)[None,:] - prev - cur
    if (remaining<0).any(): return False
    for i in range(1,d):
        v = T@cur - a[i]*cur - b[i-1]*prev
        den = c[i+1]
        if (v<0).any() or (v>den*remaining).any() or (v%den).any():
            return False
        prev, cur = cur, v//den
        remaining -= cur
    return not remaining.any()

def certificate(b,c,sizes):
    d,k,n = len(b)-1,b[0],sum(sizes)
    a = [k-i-j for i,j in zip(b,c)]
    def continuant(start):
        p,q = ONE,X-a[start]
        for j in range(start+1,d+1):
            p,q = q,(X-a[j])*q-b[j-1]*c[j]*p
        return q
    chi,tail = continuant(0),continuant(1)
    factors = chi.factor_list()[1]
    # The trace of the resolvent is n times its base diagonal entry.
    # Every residue of n*tail/chi must therefore be a positive integer.
    dim = 0
    for f,m in factors:
        assert m==1
        den,num = chi.diff().rem(f),(n*tail).rem(f)
        mult = num.LC()/den.LC()
        if not (mult.is_Integer and mult>0 and num==mult*den):
            return None
        dim += int(mult)*f.degree()
    assert dim==n
    iso = chi.intervals(eps=sp.Rational(1,10**9))
    assert len(iso)==d+1 and all(m==1 for _,m in iso)
    lo,hi = iso[-2][0]
    f, = [v for v,_ in factors if
          (v.eval(lo)==0 if lo==hi else v.count_roots(lo,hi))]
    u = [ONE,X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    def compare(i,j):
        p = (i*i*(ONE-u[j])-j*j*(ONE-u[i])).rem(f)
        if p.is_zero: return 0
        if p.degree()==0 or lo==hi: return int(sp.sign(p.eval(lo)))
        l,h = lo,hi
        while True:
            low=high=0
            for z in p.all_coeffs():
                v = low*l,low*h,high*l,high*h
                low,high = min(v)+z,max(v)+z
            if low>0: return 1
            if high<0: return -1
            l,h = f.refine_root(l,h,eps=(h-l)/8)
    return (f.as_expr(),(lo,hi),
            [(i,compare(i,d-1),compare(i,d)) for i in range(d//2+1,d-1)],
            compare(d-1,d))

class Cutoff(Exception):
    pass

def sieve(group,n,deadline):
    H,rem = divmod(group,n)
    assert rem==0
    ds = [t for t in divisors(H) if t<n]
    cost = [0]
    for v in range(1,n+1):
        cost.append(1+min(cost[v-t] for t in ds if t<=v))
    stats,signs,ends = Counter(),Counter(),Counter()
    survivors = []
    calls = 0

    # For s<=j and s+j<=d, k_j>=k_s: in k_j/k_s pair b_h with
    # c_{s+j-h} and use b_h>=c_{s+j-h}. This bounds both the remaining
    # vertex budget and k itself, since all nonterminal k_j>=k.
    for d in range(5,12):
        if 1+cost[n-1]>12: break
        for k in range(2,(n-2)//(d-1)+1):
            if monotonic()>deadline: raise Cutoff
            if (n*k)%2 or 1+cost[k]+d-1>12: continue
            def extend(b,c,a,sz,used,spent):
                nonlocal calls
                calls += 1
                if calls%1024==0 and monotonic()>deadline: raise Cutoff
                i=len(b)
                if i==d:
                    ai=k-c[i]
                    if ai>=sz[i] or (sz[i]*ai)%2: return
                    bb=b+(0,)
                    stats["local"]+=1
                    if not full_intersections(bb,c,sz): return
                    stats["all_intersections"]+=1
                    cert=certificate(bb,c,sz)
                    if cert is None: return
                    stats["integral_multiplicities"]+=1
                    survivors.append((b,c[1:],sz,cert))
                    signs.update((s,t) for _,s,t in cert[2])
                    ends[cert[3]]+=1
                    return
                j=i+1
                ni=sz[i]
                repeat=1+max(0,d-2*j)
                rest=sum(sz[d-t] for t in range(max(j+1,d-j+1),d+1))
                upper=min((n-used-rest)//repeat,(12-spent-(d-j))*H)
                lower=sz[min(i,d-j)]
                if j==d: lower=upper=n-used
                if lower<=0 or lower>upper: return
                for bi in range(max(1,c[min(i,d-i)],k-c[i]-ni+1),
                                min(b[-1],k-c[i])+1):
                    ai=k-bi-c[i]
                    if ni*ai%2: continue
                    a1=ai if i==1 else a[1]
                    # Two nonadjacent neighbors of a base point have at
                    # least 2a1-(k-2) common neighbors inside its neighborhood.
                    low=max(c[i],(ni*bi+upper-1)//upper,
                            2*a1-k+3 if i==1 else 1)
                    high=min(ni,ni*bi//lower,
                             bi if d-j>=i else b[d-j])
                    if low>high: continue
                    div=divisors(ni*bi)
                    for cj in div[bisect_left(div,low):bisect_right(div,high)]:
                        nj=ni*bi//cj
                        ns=spent+cost[nj]
                        if ns+d-j>12 or n-used-nj>(12-ns)*H or (n*nj)%2: continue
                        c2=cj if i==1 else c[2]
                        # Entries of B_2=(T^2-a1*T-kI)/c2 that are now
                        # determined. B_0,B_1,B_2 have disjoint support
                        # as vertex relations; their quotient row sums
                        # into a shell cannot exceed that shell's size.
                        mix=ai+a[-1]-a1
                        if mix<0: continue
                        diag=c[i]*b[-1]+ai*ai+bi*cj-a1*ai-k
                        if not 0<=diag<=c2*(ni-1-ai) or diag%c2: continue
                        v=b[-1]*bi
                        if v>c2*nj or v%c2: continue
                        v=cj*c[i]
                        if v>c2*sz[i-1] or v%c2: continue
                        v=c[i]*mix
                        if v>c2*(sz[i-1]-c[i]) or v%c2: continue
                        v=b[-1]*mix
                        if v>c2*(ni-b[-1]) or v%c2: continue
                        extend(b+(bi,),c+(cj,),a+(ai,),sz+(nj,),used+nj,ns)
            extend((k,),(0,1),(0,),(1,k),1+k,1+cost[k])
    return stats,signs,ends,survivors

start=monotonic()
test=sieve(64*720,64,start+25)
assert any(b==(6,5,4,3,2,1) and c==(1,2,3,4,5,6)
           for b,c,_,_ in test[3])
print("Positive control: recovered Q6 on 64 vertices.",flush=True)

# Degree <=64 was already resolved without any group hypothesis. For
# larger degrees n-1<=11|H| is necessary even if all other suborbits
# are regular. 266 and 1045 are prioritized; no assumption about a list
# of maximal subgroups or about which divisors are realized is needed.
degrees=[n for n in divisors(G) if n>64 and n-1<=11*(G//n)]
todo=list(dict.fromkeys([266,1045]+degrees))
assert set(todo)==set(degrees)
finished=[]; timed=[]; total=Counter(); sign=Counter(); ends=Counter()
for n in todo:
    if monotonic()-start>235: break
    before=monotonic()
    try:
        C,S,E,arr=sieve(G,n,min(start+250,before+(55 if n in (266,1045) else 18)))
    except Cutoff:
        timed.append(n)
        print("Degree cutoff; excluded from totals:",n,flush=True)
        continue
    finished.append(n); total.update(C); sign.update(S); ends.update(E)
    print("J1 degree",n,"stabilizer order",G//n,"array sieve",dict(C),
          "same-index sign pairs",dict(S),"endpoints",dict(E),flush=True)
    for b,c,sz,cert in arr:
        print("  Arithmetic survivor only:",b,c,sz,"theta1 factor/isolation and signs",cert,
              flush=True)
print("All degree-eligible divisors above 64:",degrees)
print("Complete:",sorted(finished),"unresolved degrees:",sorted(set(degrees)-set(finished)))
print("Complete-degree totals:",dict(total),"D(i,d-1),D(i,d) signs:",dict(sign),
      "D(d-1,d) signs:",dict(ends))
```
