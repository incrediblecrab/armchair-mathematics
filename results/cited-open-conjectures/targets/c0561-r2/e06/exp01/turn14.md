```python
from math import comb, factorial
from fractions import Fraction
from itertools import combinations
import numpy as np
import time

# Certify a uniform-layer stability margin, then apply it to the actual
# nine-point credit inequality. If G is the rank-4 or rank-5 part of B,
# each exceptional shattered four-set of B is unshattered by G: its only
# full (rank 4) or empty (rank 5) witness would be the forbidden endpoint.
# Therefore D9(B)-t/6 >= D9(G) + t/6 - |B\G|.
start = time.monotonic()
INF = 10**12
L = {}
def ballot(n,i):
    return comb(n,i)-(comb(n,i-1) if i else 0)

def direct_table(n,k,extra):
    # Return exact minima at the specified sizes. Element complementation
    # preserves every shattered probe. For the larger layers only enumerate
    # small selections and small deletions, with no sampling.
    layer=[x for x in range(1<<n) if x.bit_count()==k]
    M=len(layer)
    if M>63: return {}
    full=(1<<M)-1
    data=[]
    for y in range(1<<n):
        i=y.bit_count()
        if i>min(k,n-k): continue
        masks={}
        for j,x in enumerate(layer):
            r=x&y
            masks[r]=masks.get(r,0)|(1<<j)
        assert len(masks)==1<<i
        data.append((factorial(n)*ballot(n,i)//comb(n,i),
                     np.array(list(masks.values()),dtype=np.uint64)))
    def evals(U):
        ans=np.zeros(len(U),dtype=np.int64)
        for c,cs in data:
            ok=np.ones(len(U),dtype=bool)
            for mask in cs:
                ok &= (U&mask)!=0
            ans+=c*ok
        return ans
    out={}
    if M<=21:
        for j in range(0,1<<M,65536):
            u=np.arange(j,min(1<<M,j+65536),dtype=np.uint64)
            s=np.fromiter((i.bit_count() for i in range(j,j+len(u))),
                          dtype=np.int16,count=len(u))
            val=evals(u)-factorial(n)*s.astype(np.int64)
            for i in np.unique(s):
                out[int(i)]=min(out.get(int(i),INF),int(val[s==i].min()))
    else:
        for d in range(M//2+1):
            if comb(M,d)>extra: break
            u=np.fromiter((sum(1<<j for j in js) for js in combinations(range(M),d)),
                          dtype=np.uint64,count=comb(M,d))
            for s,z in ((d,u),(M-d,u^np.uint64(full))):
                out[s]=int(evals(z).min())-factorial(n)*s
    return out

# D_n(G) is the ballot-weighted number of shattered probes minus |G|.
# In a one-coordinate split it is at least the average sum of the two
# slice deficits. Indeed a core probe shattered by both slices pays twice
# via its one-tag extension, except possibly at core rank (n-1)/2 for
# odd n. At that rank both slices would need to be uniform of that SAME
# rank on n-1 coordinates, impossible since their ranks differ by one.
# Directly enumerated bottom tables and exact min-plus induction follow.
def get(n,k):
    if not 0<=k<=n: return [0]
    return L[n,min(k,n-k)]

def propagate(n,k,s):
    M=comb(n,k)
    if s in (0,1,M): return 0
    H=get(n-1,k-1); G=get(n-1,k)
    a=max(0,s+1-len(G)); b=min(s,len(H)-1)
    prices=[H[v]+G[s-v] if a<=v<=b else INF for v in range(b+1)]
    # Sort the n coordinate degrees decreasingly. For any set of j
    # coordinates the sum of its degrees is at most that of the s rank-k
    # masks meeting it most often. This majorization applies independently
    # of the labels and no regularity of G is assumed.
    caps=[]
    for j in range(n+1):
        remain=s; cap=0
        for z in reversed(range(min(j,k)+1)):
            if not 0<=k-z<=n-j: continue
            q=min(remain,comb(j,z)*comb(n-j,k-z))
            cap+=z*q; remain-=q
        assert remain==0
        caps.append(cap)
    target=k*s
    dp=np.full((target+1,b+1),INF,dtype=np.int64)
    dp[0,b]=0
    for j in range(1,n+1):
        prev=np.minimum.accumulate(dp[:,::-1],axis=1)[:,::-1]
        dp.fill(INF)
        for v in range(a,b+1):
            # Future degrees lie in [a,v].
            lo=max(v,target-(n-j)*v)
            hi=min(caps[j],target-(n-j)*a)
            if lo<=hi:
                dp[lo:hi+1,v]=prev[lo-v:hi-v+1,v]+prices[v]
    val=int(dp[target].min())
    assert val<INF
    # Numerator in units 1/n!: summing n estimates in 1/(n-1)!
    # and dividing by n requires no further arithmetic.
    return val

for n in range(6,10):
    for k in range(0,n//2+1):
        M=comb(n,k)
        seed=direct_table(n,k,150000)
        assert n!=6 or len(seed)==M+1
        L[n,k]=[0]*(M+1)
        for s in range(M+1):
            if n>6:
                lower=propagate(n,k,s)
                if s in seed:
                    assert lower<=seed[s],(n,k,s,lower,seed[s])
            L[n,k][s]=seed[s] if s in seed else lower
        assert min(L[n,k])>=0
        print("dimension,rank,number of exact base sizes,largest lower margin:",
              n,k,len(seed),str(Fraction(max(L[n,k]),factorial(n))),flush=True)

D=L[9,4]
# Tighten by the attainable lattice of actual D9(G), whose denominator
# divides 252. A certificate needs only the validated lower bound.
numer=[(v*252+factorial(9)-1)//factorial(9) for v in D]
def runs(ids):
    out=[]
    for j in ids:
        if out and out[-1][1]==j-1: out[-1]=(out[-1][0],j)
        else: out.append((j,j))
    return out
print("certified 252 D9(G) lower bounds by middle-layer size 0..126:",
      numer,flush=True)
for outsiders in range(1,11):
    domain=[s for s in range(127) if 25<=s+outsiders<=114]
    safe=[s for s in domain if numer[s]+42>=252*outsiders]
    print("members off a middle layer",outsiders,
          "all t>=1 certified for total sizes",runs([s+outsiders for s in safe]),
          "not excluded by this bound",runs([s+outsiders for s in domain if s not in safe]),
          flush=True)
if len(D)>113:
    j=min(range(24,114),key=numer.__getitem__)
    print("single outsider, worst size of uniform part and guaranteed scaled slack:",
          j,numer[j]+42-252,flush=True)
print("elapsed seconds",round(time.monotonic()-start,1),flush=True)
```
