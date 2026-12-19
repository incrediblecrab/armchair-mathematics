```python
from math import gcd, isqrt, prod
from itertools import combinations
from collections import Counter
from hashlib import sha256

S = (2, 3, 5, 7, 11)

# Gyory-Yu, "Bounds for the solutions of S-unit equations and decomposable
# form equations" (2006), Theorem 1. For A+B=C primitive, take x=A/C,
# y=B/C. Both heights are log C. Here d=1, s=6 (including infinity),
# P=11, R_S=prod(log(p))<100, and H=1. The theorem's bound with
# c_1=(16*d*s)**(2*(s+3)) gives every prime exponent < 10**100.
M = 10**100

def det(rows):
    a = [row[:] for row in rows]
    prev = sign = 1
    for j in range(len(a)-1):
        if not a[j][j]:
            t = next((t for t in range(j+1,len(a)) if a[t][j]), None)
            if t is None:
                return 0
            a[j], a[t] = a[t], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j+1,len(a)):
            for h in range(j+1,len(a)):
                a[i][h] = (pivot*a[i][h]-a[i][j]*a[j][h])//prev
        prev = pivot
    return sign*a[-1][-1]

def lattice_certificate(p, k):
    # If p**k divides A, B, or C, the signed ratio of the other two
    # is 1 mod p**k. Kill its sign, then take principal-unit logs.
    b, t = (2, 2) if p == 2 else (1, p-1)
    g, P, m = 1+p**b, p**k, p**(k-b)
    others = [r for r in S if r != p]
    residues = [pow(r,t,P) for r in others]
    logs = [0]*4
    place, digitplace, invstep = p**b, 1, pow(g,-1,P)
    for _ in range(k-b):
        corrections = [1]
        for h in range(1,p):
            corrections.append(corrections[-1]*invstep % P)
        for h in range(4):
            digit = ((residues[h]-1)//place) % p
            logs[h] += digit*digitplace
            residues[h] = residues[h]*corrections[digit] % P
        invstep = pow(invstep,p,P)
        place *= p
        digitplace *= p
    assert residues == [1]*4
    assert all(pow(g,l,P) == pow(r,t,P) for l,r in zip(logs,others))

    common = gcd(m,*logs)
    m //= common
    logs = [l//common for l in logs]
    pivot = next(h for h in range(4) if gcd(logs[h],m)==1)
    logs[0],logs[pivot] = logs[pivot],logs[0]
    inv = pow(logs[0],-1,m)
    R = [[m,0,0,0]] + [
        [(-logs[h]*inv)%m] + [int(j==h) for j in range(1,4)]
        for h in range(1,4)
    ]

    # Fraction-free LLL. D[h] is the leading h-row Gram determinant.
    D = [1]+[m*m]*4
    L = [[0]*4 for _ in range(4)]
    for h in range(1,4):
        L[h][0] = m*R[h][0]
    h = 1
    while h < 4:
        for j in range(h-1,-1,-1):
            v = (2*L[h][j]+D[j+1])//(2*D[j+1])
            if v:
                R[h] = [x-v*y for x,y in zip(R[h],R[j])]
                for l in range(j):
                    L[h][l] -= v*L[j][l]
                L[h][j] -= v*D[j+1]
        v = L[h][h-1]
        num = D[h-1]*D[h+1]+v*v
        if 4*num >= 3*D[h]*D[h]:
            h += 1
            continue
        R[h],R[h-1] = R[h-1],R[h]
        for j in range(h-1):
            L[h][j],L[h-1][j] = L[h-1][j],L[h][j]
        for i in range(h+1,4):
            a,c = L[i][h-1],L[i][h]
            L[i][h-1] = (D[h-1]*c+v*a)//D[h]
            L[i][h] = (D[h+1]*a-v*c)//D[h]
        D[h] = num//D[h]
        h = max(1,h-1)

    # Independently certify the full kernel and the lower bound on
    # every nonzero vector, without trusting the reduction algorithm.
    assert abs(det(R)) == m
    assert all(sum(x*y for x,y in zip(row,logs))%m == 0 for row in R)
    G = [[sum(x*y for x,y in zip(r,s)) for s in R] for r in R]
    assert D == [1]+[det([row[:j] for row in G[:j]]) for j in range(1,5)]
    return min(D[j]//D[j-1] for j in range(1,5))

# A nonzero ratio-exponent vector has squared length <= 4*M**2.
# The zero vector means that the other two terms both equal 1,
# giving only 1+1=2. Three reductions suffice for enumeration.
for stage in range(3):
    cap, margins = {}, []
    for p in S:
        b = 2 if p==2 else 1
        k, modulus = b, 1
        while modulus <= (64*(M+1))**4:
            modulus *= p
            k += 1
        while True:
            lower = lattice_certificate(p,k)
            if lower > 4*M*M:
                break
            k += 8
        cap[p] = k-1
        margins.append(lower//(4*M*M))
    M = max(cap.values())
    print("certified exponent caps in prime order:", list(cap.values()),
          "squared-norm margins:", margins, flush=True)

def smooth(n):
    if n < 1:
        return False
    for p in S:
        while n%p == 0:
            n //= p
    return n == 1

# Supports are pairwise disjoint. The two smallest have sizes r<=s
# with r+2*s<=5, so only products on at most two primes are needed.
values = {}
for size in range(3):
    for support in combinations(S,size):
        vals = [1]
        for p in support:
            vals = [a*p**e for a in vals for e in range(1,cap[p]+1)]
        values[support] = vals

triples = set()
for U,us in values.items():
    for V,vs in values.items():
        if len(U)>len(V) or len(U)+2*len(V)>5 or set(U)&set(V):
            continue
        if len(U)==len(V) and U>V:
            continue
        for a in us:
            for b in vs:
                for c in (a+b,abs(a-b)):
                    if smooth(c):
                        triples.add(tuple(sorted((a,b,c))))
assert all(a+b==c and gcd(a,b)==1 for a,b,c in triples)
units = sorted({(x,c) for a,b,c in triples for x in (a,b)})
data = ''.join(f'{a},{b},{c}\n' for a,b,c in sorted(triples)).encode()
print("primitive unordered triples:",len(triples),"ordered positive units:",len(units),
      "largest by C:",max(triples,key=lambda t:t[2]),"triple-list SHA256:",sha256(data).hexdigest(),
      flush=True)

def square(n):
    return n>=0 and isqrt(n)**2==n

benchmark = [n for n in range(57) if square(1+24*n)]
seeds = {}
positive = square_den = supported = retained = 0
for t,c in units:
    for j in range(2,10):
        for i in range(1,j):
            # z=zn/zd. Since 0<t/c<1, z>0 requires both to be positive.
            zn,zd = i*c*c-j*t*t, 2*c*(j*t-i*c)
            if zn<=0 or zd<=0:
                continue
            positive += 1
            num,den = (2*zn+zd)*zd, j*zn*zn
            d = gcd(num,den)
            q,B = num//d,den//d
            if not square(B):
                continue
            square_den += 1
            if not smooth(q):
                continue
            supported += 1
            if q<=1_000_000:
                continue
            retained += 1
            assert square(B+i*q) and square(B+j*q) and gcd(q,B)==1
            # For a fixed seed the smallest j includes all other shifts.
            seeds[q,B] = min(j,seeds.get((q,B),j))

windows = {}
for (q,B),j in seeds.items():
    s0 = j-56
    prefix = [0]
    for k in range(s0,57):
        prefix.append(prefix[-1]+square(B+k*q))
    for s in range(s0,1):
        count = prefix[s-s0+57]-prefix[s-s0]
        key = q,B+s*q
        assert key not in windows or windows[key]==count
        windows[key] = count
hist = Counter(windows.values())
print("benchmark indices:",benchmark)
print("positive z / square B / smooth q / also q>10^6:",positive,square_den,supported,retained)
print("distinct (q,B):",len(seeds),"distinct moduli:",len({q for q,B in seeds}),
      "distinct windows:",len(windows),"hit histogram:",sorted(hist.items()))
if windows:
    best = max(hist)
    q,a = min(key for key,n in windows.items() if n==best)
    print("max hits:",best,"q,a:",q,a,"(index,root):",
          [(n,isqrt(a+n*q)) for n in range(57) if square(a+n*q)])
print("strict wins over benchmark:",sum(v for k,v in hist.items() if k>len(benchmark)))
```
