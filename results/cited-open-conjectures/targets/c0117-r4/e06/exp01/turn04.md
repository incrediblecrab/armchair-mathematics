```python
from math import comb

# Reuse the infinite ratio certificates already established through width 20.
# Test whether those same ratios also certify every short-m ray from n=S,
# without waiting for the highest-width moment to dominate the remainder.
known = [0,1,4,6,8,10,12,14,16,18,19,21,23,25,27,29,31,33,35,37,39]
Kmax, N = 40, 125
M = N + Kmax
sq, dsq = [], []
for s in range(M+1):
    b = [comb(s,i) for i in range(s+1)]
    sq.append([v*v for v in b])
    dsq.append([(b[i]-(b[i-1] if i else 0))**2 for i in range(s//2+1)])
F = [[1]+[0]*M, [1]*(M+1)]
for k in range(1,Kmax):
    a,b = F[-2:]
    c = []
    for s in range(len(b)-1):
        v = sum(w*b[i]*b[s+1-i] for i,w in enumerate(dsq[s]))
        if k>1:
            v -= sum(sq[s][i]*a[i]*c[s-i] for i in range(1,s+1))
        c.append(v)
    F.append(c)
h = [None]+[[a-b for a,b in zip(F[k][:N+1],F[k-1][:N+1])]
            for k in range(1,Kmax+1)]
assert all(F[2][s] == comb(2*s,s)//(s+1) for s in range(N+1))

S = 1
totals = [[0]*5 for _ in range(2)]
local = []
for k in range(2,Kmax+1):
    bad = [i for i in range(k,N-1)
           if h[k][i]*h[k][i+2] < h[k][i+1]**2
           or h[k][i+1]*h[k-1][i] < h[k-1][i+1]*h[k][i]]
    e = 1+max(bad,default=k-1)
    local.append(e)
    if k<len(known):
        assert e==known[k]
    S = max(S,e)
    if k<4:
        continue
    t = k+1
    pos = zero = suffixpos = suffixzero = suffixneg = 0
    worst = None
    for m in range(2,S+1):
        # If all suffix sums of these c_j are nonnegative, so is D(m,n,t)
        # for every n>=S having the certified monotone and ordered ratios.
        c = [h[t-j][m-1]*h[j][S+1] - h[t-j][m]*h[j][S]
             for j in range(1,k+1)]
        acc = 0
        for j in range(k,0,-1):
            acc += c[j-1]
            suffixpos += acc>0
            suffixzero += acc==0
            suffixneg += acc<0
            if worst is None or acc<worst[0]:
                worst = (acc,m,j)
        for n in range(m,S):
            a = sum(h[t-j][m-1]*h[j][n+1] for j in range(1,k+1))
            b = sum(h[t-j][m]*h[j][n] for j in range(1,k+1))
            if a<b:
                print("COUNTEREXAMPLE (m,n,t,A,B,D):",m,n,t,a,b,a-b)
                raise SystemExit
            pos += a>b
            zero += a==b
        if sum(c)<0:
            a = sum(h[t-j][m-1]*h[j][S+1] for j in range(1,k+1))
            print("COUNTEREXAMPLE (m,n,t,A,B,D):",m,S,t,a,a-sum(c),sum(c))
            raise SystemExit
    vals = [pos,zero,suffixpos,suffixzero,suffixneg]
    g = int(k>=len(known))
    totals[g] = [a+b for a,b in zip(totals[g],vals)]
    if k in (4,5,10,15,20,25,30,35,40) or suffixneg:
        print("t,S; finite (+,0); anchored suffixes (+,0,-); least suffix (value,m,j):",
              t,S,vals[:2],vals[2:],worst)
print("Infinite-ratio-certified degrees 5..21 totals:",totals[0])
print("Provisional degrees 22..41 totals:",totals[1])
print("Locally observed starts, widths 21..40 (not infinite certificates):",local[19:])
```
