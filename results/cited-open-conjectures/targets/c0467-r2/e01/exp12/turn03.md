```python
from math import comb
from itertools import permutations
from collections import Counter
import sympy as sp

# Check p=2 separately: an even-cycle translation has no singleton.
# Its signed homogeneous determinant is (1-t)(1-t^2)^2/(1+t).
t = sp.symbols("t")
det = [(1-t)**4,(1-t**2)**2,(1-t)*(1-t**3),
       (1-t)*(1+t)**3,(1-t)**3*(1+t),(1-t)*(1+t**3)]
dc = [[int(sp.expand(v).coeff(t,i)) for i in range(5)] for v in det]
def fixed(u):
    ident = sum(comb(3,i)**2*comb(u+3-i,3) for i in range(min(3,u)+1))
    return [ident,1+2*(u//2),1+2*(u//3),1,1+2*u*(u+1),1]
def phi(m):
    F = [fixed(m*k) for k in range(28)]
    a = [[sum(dc[j][i]*F[k-i][j] for i in range(min(4,k)+1))
          for j in range(6)] for k in range(28)]
    # For k>=4 these are quasipolynomials of degree <=3 and period |6.
    assert not any(any(v) for v in a[4:])
    mults = []
    for v in a[:4]:
        row = []
        for s in [1,-1]:
            x,y,z = [v[i]+s*v[i+3] for i in range(3)]
            nums = [x+3*y+8*z,x+3*y-4*z,x+3*y-4*z,3*x-3*y]
            assert all(i%24==0 for i in nums)
            row.extend(i//24 for i in nums)
        mults.append(row)
    V = list(map(sum,zip(*a[:4])))
    assert V == [20*m**3,4*m,2*m,8,8*m*m,2]
    return V,mults

# Exhaust all subgroups of A4 x C2 and compute coset characters directly.
perms = [a for a in permutations(range(4)) if
         sum(a[i]>a[j] for i in range(4) for j in range(i+1,4))%2==0]
G = [(a,s) for s in range(2) for a in perms]
def mul(g,h):
    a,s=G[g]; b,u=G[h]
    return G.index((tuple(a[b[i]] for i in range(4)),s^u))
M = [[mul(i,j) for j in range(24)] for i in range(24)]
inv = [r.index(0) for r in M]
def gen(gens):
    H={0}; queue=[0]
    for g in queue:
        for h in gens:
            v=M[g][h]
            if v not in H:
                H.add(v); queue.append(v)
    return frozenset(H)
subs={frozenset([0]):()}; work=list(subs)
for H in work:
    for g in range(24):
        if g not in H:
            gs=subs[H]+(g,)
            K=gen(gs)
            if K not in subs:
                subs[K]=gs; work.append(K)
reps = [next(i for i,(a,u) in enumerate(G) if u==s and
             sum(i==j for i,j in enumerate(a))==f)
        for s in range(2) for f in (4,0,1)]
cols={}
for H in subs:
    v=tuple(sum(M[M[inv[x]][g]][x] in H for x in range(24))//len(H)
            for g in reps)
    cols.setdefault(v,subs[H])
from functools import lru_cache
vectors=sorted(cols, key=lambda a:(sum(a[1:]),a),reverse=True)
@lru_cache(None)
def fit(v,i=0):
    if not any(v): return ()
    if i==len(vectors): return None
    c=vectors[i]
    for u in range(min(a//b for a,b in zip(v,c) if b),-1,-1):
        nxt=tuple(a-u*b for a,b in zip(v,c))
        sol=fit(nxt,i+1)
        if sol is not None: return (((c,u),) if u else ())+sol
    return None
diff=[phi(m)[0] for m in range(1,5)]
print("p=2 subgroup count",len(subs),"distinct columns",len(cols))
for k in range(4):
    v=tuple(diff[0]); sol=fit(v)
    print("p=2 difference",k,v,"decomposition",sol,flush=True)
    diff=[[b-a for a,b in zip(u,w)] for u,w in zip(diff,diff[1:])]
print("p=2 m=1 multiplicities",phi(1)[1])

# Test a uniform construction for odd primes.  Use words on C_n, n=p^2-1,
# with m symbols of each weight +/-1 and 2m of weight zero, total weight zero.
# z reverses weights and fixes exactly two zero symbols. Remove z-fixed words.
# Each other orbit with nontrivial stabilizer has graph H -> C2. For h=p-1,
# a guaranteed supply comes from length-(p+1) words with one +, one -, and
# remaining labels chosen among the two fixed zero symbols.
for p in list(sp.primerange(5,1000)):
    n=p*p-1
    cap=(p-1)//2*2**(p-1)
    B=p*comb(2*p-2,p-1)-2**(p-1)
    assert cap>=n-1 and B>=2*(p+1)*(n-1)
    # This inequality dominates all words with nontrivial multiplier stabilizer.
    assert 2**n >= (2*n+1)*(1+2*n*(n+1))
    # Rank-one and full translation lifts of those identical graph orbits
    # differ by two in their nonidentity translation mark.
    used0=2*p*(n-1)
    s=((B-used0)//2)%n
    assert 0<=s<=n-1 and (B-used0-2*s)%(2*n)==0 and B>=used0+2*s
print("odd-prime uniform lifting inequalities checked through 997")
```
