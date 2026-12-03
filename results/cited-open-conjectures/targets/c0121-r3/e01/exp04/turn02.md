```python
from math import comb, gcd
from functools import reduce
from fractions import Fraction
from random import Random
from time import monotonic

rng = Random(81205)
start = monotonic()

def fall(n, k):
    v = 1
    for i in range(k):
        v *= n-i
    return v

def side(m, K, A, H, js):
    # Same positive scale for all j,v; even m=10**6 needs only small factorial ratios.
    J = max(js)
    lo, hi = max(0, H, -A), min(K, m-A)
    S = [[0]*(K+1) for j in js]
    if lo > hi:
        return S
    for idx,j in enumerate(js):
        for v in range(lo,hi+1):
            if v-H > K-j:
                continue
            for u in range(max(0,v-(K-j)), min(j,H,A+v)+1):
                # Before scaling the last three falling factorials equal
                # binom(m-u,A+v-u) times (A+hi)! (m-A-lo)! / (m-J)!.
                S[idx][v] += (comb(j,u)*comb(K-j,v-u)*comb(v-u,H-u)
                              *fall(m-u,J-u)*fall(A+hi,hi-v+u)
                              *fall(m-A-lo,v-lo))
    g = reduce(gcd,(n for row in S for n in row),0)
    return [[v//g for v in row] for row in S] if g>1 else S

def offsets(m,K,js):
    aa = sorted({-K,-K+1,-(K//2),-1,0,1,K//2,K,
                 m//8,m//3,m//2,2*m//3,7*m//8,m-K,m-2,m-1,m,
                 *(rng.randrange(-K,m+1) for _ in range(5))})
    hh = sorted({0,1,2,K//3,K//2,K-1,K})
    table = []
    for A in aa:
        if not -K<=A<=m:
            continue
        for H in hh:
            if 0<=H<=K:
                rows = side(m,K,A,H,js)
                if any(any(row) for row in rows):
                    table.append(((A,H-m),rows))
    return table

def packed(row, bits):
    x = 0
    for y in reversed(row):
        x = (x<<bits)+y
    return x

best = {}
counts = [0]*5
def search(r,s,t,K,budget):
    N=r+s+t
    js = list(range(max(0,K-r-s),min(K,t)+1))
    xs = list(range(max(0,K-s-t),min(K,r)+1))
    W = [[comb(t,j)*comb(r,x)*comb(s,K-j-x) if 0<=K-j-x<=s else 0
          for x in xs] for j in js]
    g=reduce(gcd,(u for row in W for u in row))
    W=[[u//g for u in row] for row in W]
    L=offsets(t,K,js)
    R=offsets(r,K,xs)
    bound=lambda T:max(sum(row) for _,rows in T for row in rows)
    bits=(bound(L)*bound(R)*sum(map(sum,W))).bit_length()
    mask=(1<<bits)-1
    left=[]
    for ab,rows in L:
        p=[packed(row,bits) for row in rows]
        left.append((ab,[sum(v*wj[k] for v,wj in zip(p,W)) for k in range(len(xs))]))
    right=[(de,[packed(row,bits) for row in rows]) for de,rows in R]
    pairs = len(left)*len(right)
    samples = range(pairs) if pairs<=budget else rng.sample(range(pairs),budget)
    for ind in samples:
        il,ir=divmod(ind,len(right))
        (A,B),lv=left[il]
        (D,E),rv=right[ir]
        val=sum(a*b for a,b in zip(lv,rv))
        if not val:
            continue
        i0=0
        while not val&mask:
            val >>= bits
            i0+=1
        seq=[]
        while val:
            seq.append(val&mask)
            val >>= bits
        counts[0]+=1
        d=len(seq)-1
        for k in range(1,d):
            a,b,c=seq[k-1:k+2]
            lhs,rhs=b*b,a*c
            obj=(r,s,t,K,A,B,-K-A-B,D,E,-K-D-E,i0+k-N)
            if lhs<rhs or not b:
                print("FAIL (r,s,t,K,A,B,C,D,E,F,q)",obj,
                      "q_start",i0-N,"slice up to common positive scale",seq,flush=True)
                raise SystemExit
            counts[1]+=1
            if lhs==rhs: counts[2]+=1
            # Also measure curvature relative to a binomial on this slice's support.
            p=lhs*k*(d-k)
            q=rhs*(k+1)*(d-k+1)
            if p<q: counts[3]+=1
            if p==q: counts[4]+=1
            for tag,num,den in [('ordinary',lhs,rhs),('relative to binomial',p,q)]:
                if tag not in best or num*best[tag][1]<den*best[tag][0]:
                    best[tag]=(num,den,obj,(i0-N,d,k))
    return min(pairs,budget)

powers=[(13,0,2),(31,1,7),(100,0,100),(113,9,17),(5,1000,3),
        (1000,0,2),(1000,1,997),(10000,100,10),(10**6,1,11),
        (10**6,10**6,2),(10**6,0,10**6),(10**6,10**6,10**6),
        (17,2,13),(37,31,29),(211,307,47)]
cases=tries=0
for K in (2,3,4,6,8,12,16,24):
    for r,s,t in powers:
        if K<=r+s+t:
            tries+=search(r,s,t,K,850 if K<=12 else 400)
            cases+=1
        if monotonic()-start>242:
            break
    print("through (K,r,s,t)",(K,r,s,t),"cases, pairs",cases,tries,
          "nonempty slices, interior tests, equalities, sub-binomial, binomial:",counts,
          flush=True)
    for tag,(p,q,obj,idx) in best.items():
        print(tag,"minimum approx",float(Fraction(p,q)),"at",obj,"(qstart,d,k)",idx,flush=True)
    if monotonic()-start>242:
        break
```
