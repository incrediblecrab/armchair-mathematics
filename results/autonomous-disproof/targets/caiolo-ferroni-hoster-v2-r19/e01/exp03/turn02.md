```python
from functools import cache
from itertools import combinations_with_replacement
from collections import defaultdict, Counter
from math import prod

# Theorem 4.9: express the three gamma coefficients in the 32 flag counts.
W = [[0, 0, 0] for _ in range(32)]
for S in range(16):
    if S & (S << 1):
        continue
    C = 31 ^ S
    T = C
    while True:
        W[T][S.bit_count()] += (-1)**(C.bit_count()-T.bit_count())
        if T == 0:
            break
        T = (T-1) & C

@cache
def gaussian(p,n,k):
    if k < 0 or k > n:
        return 0
    v = 1
    for i in range(1,min(k,n-k)+1):
        v = v*(p**(n-i+1)-1)//(p**i-1)
    return v

@cache
def rows(p,D):
    R = defaultdict(lambda: [0]*6)
    for T,w in enumerate(W):
        rs = [i+1 for i in range(5) if T & (1<<i)]
        for ds in combinations_with_replacement(range(1,D+1),len(rs)):
            d = k = seen = 0
            ways = 1
            for r,e in zip(rs,ds):
                h = r-e
                if h < k or h > 6-D:
                    break
                ways *= gaussian(p,h,k)*p**(d*(h-k))
                d,k = e,h
                if d < D:
                    seen |= 1<<(d-1)
            else:
                intercept,slope = ([(1,0),(0,1)] if D == 2 else
                                   [(1,0),(p,1),(2,p),(p,2*p+1)])[seen]
                row = R[d,k]
                for i in range(3):
                    row[i] += w[i]*ways*intercept
                    row[i+3] += w[i]*ways*slope
    return R

def affine(p,D,t):
    # t=p^(N-6). Clear the common denominator C=prod_{i=1}^{6-D}(p^i-1).
    # All internal k are <=4 in the pencil; for D=3 only N=6 is used.
    K = 6-D
    v = [0]*6
    for (d,k), row in rows(p,D).items():
        f = (t*p**(K-k))**d * prod(t*p**(K-i)-1 for i in range(k))
        f *= prod(p**i-1 for i in range(k+1,K+1))
        for j in range(6):
            v[j] += f*row[j]
    return v[:3],v[3:]

def at(A,B,m):
    return tuple(a+b*m for a,b in zip(A,B))

def disc(G):
    a,b,c = G
    return b*b-4*a*c

def diffs(xs):
    a = list(xs)
    out = []
    while a:
        out.append(a[0])
        a = [y-x for x,y in zip(a,a[1:])]
    return out

for D in (2,3):
    places = Counter()
    best = None
    covered = 0
    for p in (2,3,5,7,11,13,17,19,23,29,31,37,97,1009,10007,1000003):
        K = 6-D
        C = prod(p**i-1 for i in range(1,K+1))
        for N in (list(range(6,33))+[48,96] if D == 2 else [6]):
            A,B = affine(p,D,p**(N-6))
            assert all(v % C == 0 for v in A+B)
            A,B = [v//C for v in A],[v//C for v in B]
            lo,hi = 2,p+int(D==2)
            covered += hi-lo+1
            a,c = disc(B),disc(A)
            b = disc(at(A,B,1))-a-c
            ms = {lo,hi}
            if a > 0:
                u = (-b)//(2*a)
                ms.update(max(lo,min(hi,m)) for m in (u,u+1))
            delta,m = min((disc(at(A,B,m)),m) for m in ms)
            places["lo" if m==lo else "hi" if m==hi else "interior"] += 1
            if best is None or delta < best[0]:
                best = (delta,p,N,m,at(A,B,m))
            if delta < 0:
                print("COUNTEREXAMPLE D,p,N,m,Gamma,Delta:",D,p,N,m,at(A,B,m),delta)
                raise SystemExit
            if p==2 and N==6:
                print("binary D, intercept, slope:",D,A,B)
    print("grid D, triples, argmin locations, min (Delta,p,N,m,Gamma):",
          D,covered,dict(places),best)

    # Try a certificate for ALL p,N,m. L,H are the scaled endpoint vectors.
    # disc(L+w*H) has three coefficients; w>=0 parametrizes the whole segment.
    # Certify each coefficient via its exact Newton expansion at p=2,t=1.
    # Degree in p <= 2*(10 + 5*4 + 1)=62 for D=2; <=2*(6+5*3+2) for D=3.
    # Degree in t <=10, since each gamma term has t-degree <= d+k <=5.
    nt = 11 if D==2 else 1
    tables = [[],[],[]]
    for p in range(2,65):
        seq = [[],[],[]]
        for t in range(1,nt+1):
            A,B = affine(p,D,t)
            L,H = at(A,B,2),at(A,B,p+int(D==2))
            u,v = disc(L),disc(H)
            cross = disc(tuple(l+h for l,h in zip(L,H)))-u-v
            for s,x in zip(seq,(u,cross,v)):
                s.append(x)
        for tab,s in zip(tables,seq):
            tab.append(diffs(s))
    for label,tab in zip(("lo","mixed","hi"),tables):
        coeff = {(i,j):x for j in range(nt)
                 for i,x in enumerate(diffs([row[j] for row in tab]))}
        neg = [ij for ij,x in coeff.items() if x<0]
        print("Newton D,term,origin,nonzero,negative,first negative:",
              D,label,coeff[0,0],sum(x!=0 for x in coeff.values()),len(neg),neg[:1])
```
