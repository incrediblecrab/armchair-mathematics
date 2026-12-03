```python
from math import comb, gcd, isqrt
from fractions import Fraction as Q
from functools import reduce, lru_cache
from collections import Counter
from itertools import permutations
import numpy as np
import networkx as nx

# Test the unique surviving D=9 shell profile using Booleanity in the
# Fourier basis, not just integrality of shell counts in the value basis.
n,D = 28,9
K = 1 << (D-1)
L = [1,28,210,700,2520,23940,177870,840500,2767065,6793640,12978140,
     19806360,24509240,24690120,20058300,12752040,5912515,1667820,
     144970,113260,341040,343540,198870,74340,17955,2576,168,0,0]

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def kw(l,k,j):
    return sum((-1)**i*C(k,i)*C(l-k,j-i) for i in range(j+1))

bias = [Q(2*s,C(n,k))-1 for k,s in enumerate(L)]
def layer_totals(l,i):
    # Randomly permute the coordinates, fix i pins to true and n-l-i to
    # false, leave l free. Return expected sums of scaled Walsh coefficients.
    return [Q(K,2**l)*sum(C(l,k)*bias[k+i]*kw(l,k,j) for k in range(l+1))
            for j in range(min(D,l)+1)]

A = layer_totals(n,0)
assert all(x.denominator==1 for x in A)
A = list(map(int,A))
print("scaled Fourier totals",A,"objective",Q(A[0]+A[1],K),flush=True)

# For any nonempty mask, write b=(1+f)/2 in its integral Newton basis.
# Expanding a degree-h monomial in Walsh signs uses denominator 2^h.
# Thus every Walsh coefficient of f, constant included, is in K^{-1} Z.
# This holds on each restriction above. For an integer z and any integer a,
# z² >= (2a+1)z-a(a+1). Apply the tightest such tangent at each mean.
def energy_lower(l,i):
    aa = layer_totals(l,i)
    energy = Q(0)
    for j,x in enumerate(aa):
        cap = C(l,j)
        a = x//cap
        energy += (2*a+1)*x-cap*a*(a+1)
    return energy

bounds = [(energy_lower(l,i),l,i) for l in range(D,n+1)
          for i in range(n-l+1)]
E,l,i = max(bounds)
print("unrestricted integer lower bound",energy_lower(n,0),"budget",K*K,
      "strongest random-restriction lower bound",E,"free,present",l,i,flush=True)

# Compute the exact shell-by-shell minimum Fourier energy compatible with
# the *actual* eight-vertex orbit sizes. Within one orbit the scaled Walsh
# coefficient must be the same integer. Rooted orbit inventory as in turn 2.
def ei(i,j):
    a,b=sorted((i,j))
    return b*(b-1)//2+a
def edges(m):
    return [(i,j) for j in range(m) for i in range(j)]
def inventory():
    gs=[g for g in nx.graph_atlas_g() if len(g)==7]
    parent=np.array([sum(1<<ei(i,j) for i,j in g.edges()) for g in gs],np.int32)
    perms=np.array(list(permutations(range(7))),np.int32)
    pe=np.array([[1<<ei(p[i],p[j]) for i,j in edges(7)] for p in perms],np.int32)
    inv=np.argsort(perms,axis=1)
    back=np.zeros((5040,128),np.uint8)
    for s in range(1,128):
        b=s&-s
        back[:,s]=back[:,s-b] | (1<<inv[:,b.bit_length()-1])
    ci=np.full(1<<21,-1,np.int16)
    pi=np.zeros(1<<21,np.int16)
    seq=np.arange(5040,dtype=np.int16)
    stars=np.zeros((len(gs),128),np.uint8)
    sz=np.zeros(len(gs),np.int32)
    for g,M in enumerate(parent):
        ix=[i for i in range(21) if (M>>i)&1]
        images=np.bitwise_or.reduce(pe[:,ix],axis=1,initial=0)
        aut=np.flatnonzero(images==M)
        sz[g]=5040//len(aut)
        ci[images],pi[images]=g,seq
        stars[g]=back[aut].min(axis=0)
    assert np.all(ci>=0)
    H=((np.arange(128,dtype=np.int32)[None,:]<<21)|parent[:,None]).ravel()
    key=np.full(len(H),2**30,np.int32)
    for r in range(8):
        def sw(i):return 7 if i==r else r if i==7 else i
        M=np.zeros_like(H)
        for t,(i,j) in enumerate(edges(8)):
            M|=((H>>t)&1)<<ei(sw(i),sw(j))
        lo,hi=M&((1<<21)-1),M>>21
        g=ci[lo].astype(np.int32)
        key=np.minimum(key,128*g+stars[g,back[pi[lo],hi]])
    keys,idx=np.unique(key,return_inverse=True)
    sizes=np.zeros(len(keys),np.int64)
    np.add.at(sizes,idx,np.repeat(sz,128))
    assert len(keys)==12346 and sum(map(int,sizes))==1<<28
    reps=parent[keys//128]|((keys%128)<<21)
    hist=[Counter() for _ in range(29)]
    for h,v in zip(reps,sizes):
        hist[int(h).bit_count()][int(v)]+=1
    assert all(sum(s*c for s,c in row.items())==C(n,j) for j,row in enumerate(hist))
    return hist

hist=inventory()
def orbit_minimum(h,S,budget):
    # Since |z|<=z² for integers, every partial signed orbit sum has
    # absolute value at most budget along any feasible assignment.
    g=reduce(gcd,h)
    if S%g or abs(S)>budget:return budget+1
    R=budget//g
    inf=2*budget+1
    dp=np.full(2*R+1,inf,dtype=np.int64)
    dp[R]=0
    for s,m in sorted(h.items(),reverse=True):
        nxt=dp.copy()
        # For t=sum of m integers, the minimum square cost is attained
        # by two consecutive integers. For -t it is the same.
        for t in range(1,isqrt(m*(budget//s))+1):
            a,b=divmod(t,m)
            cost=s*((m-b)*a*a+b*(a+1)**2)
            if cost>budget:break
            shift=t*(s//g)
            if shift>=len(dp):break
            nxt[shift:]=np.minimum(nxt[shift:],dp[:-shift]+cost)
            nxt[:-shift]=np.minimum(nxt[:-shift],dp[shift:]+cost)
        dp=np.minimum(nxt,inf)
    return min(int(dp[R+S//g]),budget+1)

energies=[orbit_minimum(hist[j],S,K*K) for j,S in enumerate(A)]
print("minimum orbit energies per level (budget+1 if over)",energies,
      "sum",sum(energies),"Parseval budget",K*K,flush=True)

# A second exact necessary condition before looking at individual parities:
# applying inverse Walsh to the integer Newton coefficients gives
# a_T = (-1)^|T| sum_{S >= T} 2^(D-|S|) u_S (T nonempty);
# hence every Fourier integer has parity determined by top-degree orbits.
# At the global level, the weighted sum of squares is congruent mod orbit
# size gcds, and z²-z is even. Track exact possible residual energies,
# given the forced totals, when only a small Parseval slack remains.
if sum(energies)<=K*K:
    slack=K*K-sum(energies)
    mods=[2*reduce(gcd,hist[j]) for j in range(D+1)]
    print("slack",slack,"layer energy moduli",mods)
    fixed_single_orbit=sum(energies[j] for j in range(D+1) if sum(hist[j].values())==1)
    mod=reduce(gcd,[mods[j] for j in range(D+1) if sum(hist[j].values())>1])
    offset=fixed_single_orbit+sum(A[j] for j in range(D+1) if sum(hist[j].values())>1)
    print("whole energy residue",offset%mod,"required",(K*K)%mod,"modulus",mod)
```
