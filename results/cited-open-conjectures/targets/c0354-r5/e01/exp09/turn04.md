```python
from math import comb
from functools import lru_cache

@lru_cache(maxsize=2048)
def A(t, k):
    row, edge = [1], 1
    for i in range(1, k+1):
        row.append(4*row[-1] + (t-1)*edge//i)
        edge = edge*(t+2*i)*(t+2*i-1)//(i*(t+i))
    return row

def L(n, i):
    return sum(comb(n,j) for j in range(i+1))

# s=1: write A=A(q,k), A'=A(q,k-1), R=A/A', and r=1+q/k.
# The count is exactly 2A+pH-Z, where H counts j>=a, Z counts j<=d-a.
# Opposite-level pairing gives Z>=r^2 H and hence H<=A/(1+r^2).
# The recurrence gives R<=4+(q-1)/k<3+r. Consequently R-3<r^2
# and H<2A' (3+r<=2(1+r^2)). At p=R-3 the baseline 2A and the
# one-shift product 2(p+3)A' agree, and the selector lies strictly below.
# For smaller p compare with the baseline; for larger p compare slopes.
for k in (2, 8, 32, 128, 512):
    # A sequence on which the strict loss is exponentially small in relative terms.
    p,q,s,d,a = 2,3*k,1,k,k
    y,x = A(q,k),A(p,k)
    b = 2*max(x[i]*y[k-i] for i in range(k+1))
    v = 2*y[k] + p - L(4*k,k)
    assert b == 2*y[k] and b-v == L(4*k,k)-2 > 0
    exponent = 0
    while ((b-v) << (exponent+1)) <= b:
        exponent += 1
    print("s=1, p=2, q=3k, d=a=k: k, floor(log2(B/gap)), exact (size,B) if k<=8:",
          k,exponent,(v,b) if k<=8 else "-",flush=True)

# Fill the finite k gaps left by the preceding large-k certificates.
# A cap is decreasing and j>=a is increasing, so by Harris the fraction H/A
# is at most its unconditioned value. The latter is a binomial tail on d.
# In addition, Z/H >= (1+q/k)^(s+1) by the opposite-level comparison.
# Each opposite fiber has size 1 instead of 2^s.
def block(s,K,M):
    f,e = divmod(s,2)
    star = 1<<s
    maxd = 2*M-s-1
    hd = 1<<maxd
    hn = max(A(t,(maxd-t)//2)[i] << (maxd-t-2*i)
             for t in (s+1,s+2) if t<=maxd
             for i in range((maxd-t)//2+1))
    wide = A(2*K+1,K)
    i = min(2*s+1,K+f)
    def tailgap(p):
        return (A(p,i)[i]<<e)*wide[K-i+f] - L(p+s,s)*wide[K]
    T = s
    while True:
        row = [tailgap(T+j) for j in range(i+1)]
        coeff = []
        while row:
            coeff.append(row[0])
            row = [b-a for a,b in zip(row,row[1:])]
        if coeff[0]>0 and min(coeff)>=0:
            break
        T *= 2

    den = K**(s+1)
    count = 0
    for p in range(s,T):
        v = L(p+s,s)
        x = [u<<e for u in A(p,K+f)[f:]]
        assert x[0]>star
        todo = [(0,2*K)]
        while todo:
            lo,hi = todo.pop()
            tn = (K+lo)**(s+1)
            # If H produced a positive gain, bound H/A by the smaller of
            # 1/(1+t) and hn/hd, with t=tn/den.
            gain = (v-star)*den-(star-1)*tn
            if gain<=0:
                count += 1
                continue
            if hn*(den+tn) < hd*den:
                u,vden = star*den*hd+gain*hn,den*hd
            else:
                u,vden = v*den+tn,den+tn
            y = A(hi+1,K)
            if any(xx*y[K-j]*vden > u*y[K] for j,xx in enumerate(x)):
                count += 1
            elif hi-lo>1:
                mid=(lo+hi)//2
                todo.extend([(lo,mid),(mid,hi)])
            elif K==M and lo!=hi:
                # For k exactly K, (q-1)/k is on this grid.
                todo.extend([(lo,lo),(hi,hi)])
            else:
                return False,(p,lo,hi)
    return True,count

for s,stop in ((4,49),(5,99),(6,99),(7,199),(8,199),(9,399),(10,399)):
    intervals = []
    lo = 25
    while lo<=stop:
        intervals.append((lo,min(2*lo-1,stop)))
        lo *= 2
    passed,failed = [],[]
    while intervals:
        k,m = intervals.pop()
        ok,detail = block(s,k,m)
        if ok:
            passed.append((k,m,detail))
        elif k==m:
            failed.append((k,detail))
        else:
            mid=(k+m)//2
            intervals.extend([(k,mid),(mid+1,m)])
    assert sum(m-k+1 for k,m,_ in passed)+len(failed)==stop-24
    print("s, k range, k certified, accepted blocks, exact interval tests, remaining:",
          s,(25,stop),stop-24-len(failed),len(passed),
          sum(v for _,_,v in passed),sorted(failed)[:12],flush=True)
```
