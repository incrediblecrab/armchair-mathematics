```python
from math import comb, factorial
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

# Test the same ratio-and-pairing certificate on the previously unsearched
# rectangle 256 <= n <= 512, 22 <= t <= 129. No extrapolation past 512.
N, Kmax, first_n = 512, 128, 256
M = N + Kmax
fact = [Z(1)]
sq, half = [], []
for s in range(M+1):
    if s:
        fact.append(s*fact[-1])
    b = [Z(1)]
    for i in range(1,s+1):
        b.append(b[-1]*(s+1-i)//i)
    sq.append([v*v for v in b])
    half.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(s//2+1)])

old, cur = [Z(1)]+[Z(0)]*M, [Z(1)]*(M+1)
h = [None, [Z(0)]+[Z(1)]*(N+1)]
known = [0,1,4,6,8,10,12,14,16,18,19,21,23,25,27,29,31,33,35,37,39]
starts = [0,1]
counts = dict(degrees=0, triples=0, suffixes=0, zero_suffixes=0,
              failed_suffix_rays=0, direct_positive=0, direct_zero=0)
S = 1

for k in range(2,Kmax+1):
    # Gessel's adjacent-minor recurrence; for s <= k, F_k(s)=s!.
    nxt = fact[:k+1]
    for s in range(k+1,len(cur)-1):
        val = sum(w*cur[i]*cur[s+1-i] for i,w in enumerate(half[s]))
        if k>2:
            val -= sum(sq[s][i]*old[i]*nxt[s-i] for i in range(1,s+1))
        nxt.append(val)
    hk = [nxt[s]-cur[s] for s in range(N+2)]
    old,cur = cur,nxt
    h.append(hk)
    assert hk[k]==1 and hk[k+1]==k*k and all(x>0 for x in hk[k:])
    if k==2:
        assert all(cur[s]==comb(2*s,s)//(s+1) for s in range(N+2))

    # Each bad index invalidates monotonicity at that index only. Test through
    # r_k(N), including adjacent-width ordering at the last index.
    p = h[k-1]
    e = k
    for s in range(k,N+1):
        if ((s<N and hk[s]*hk[s+2]<hk[s+1]**2)
                or hk[s+1]*p[s]<p[s+1]*hk[s]):
            e = s+1
    starts.append(e)
    S = max(S,e)
    assert S<N
    if k<len(known):
        assert e==known[k]
        continue

    t = k+1
    assert hk[S+1]>hk[S]  # strictness of the (1,k) pair when m-1 >= S
    counts["degrees"] += 1
    counts["triples"] += sum(n-1 for n in range(first_n,N+1))

    for m in range(2,S+1):
        suffix = 0
        ok = True
        for j in range(k,0,-1):
            suffix += h[t-j][m-1]*h[j][S+1]-h[t-j][m]*h[j][S]
            counts["suffixes"] += 1
            counts["zero_suffixes"] += suffix==0
            ok &= (suffix>=0)
        # A positive total suffix at j=1 makes the anchored bound strict.
        ok &= (suffix>0)
        counts["failed_suffix_rays"] += not ok
        stop = S if ok else N+1
        for n in range(max(first_n,m),stop):
            a = sum(h[i][m-1]*h[t-i][n+1] for i in range(1,min(k,m)+1))
            b = sum(h[i][m]*h[t-i][n] for i in range(1,min(k,m)+1))
            if a<b:
                print("COUNTEREXAMPLE m,n,t,A,B,D:",m,n,t,a,b,a-b,flush=True)
                raise SystemExit
            counts["direct_positive"] += a>b
            counts["direct_zero"] += a==b
    if k in (21,40,64,96,128):
        print("width, local start, common start, cumulative counts:",
              k,e,S,counts,flush=True)

print("Departures from local start 2k-1 for widths 21..128:",
      [(k,starts[k]) for k in range(21,Kmax+1) if starts[k]!=2*k-1])
print("Final finite-horizon certificate:",counts,flush=True)
```
