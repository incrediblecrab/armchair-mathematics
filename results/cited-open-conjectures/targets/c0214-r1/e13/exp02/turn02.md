```python
from functools import lru_cache
from itertools import combinations, product
from fractions import Fraction
from collections import Counter
from math import comb

@lru_cache(None)
def C(z, k):
    if k < 0:
        return 0
    return comb(z, k) if z >= 0 else (-1)**k * comb(k-1-z, k)

def pf(M):
    n = len(M)
    if not n:
        return 1
    assert n % 2 == 0
    A = [r[:] for r in M]
    sign = prev = 1
    for i in range(0, n-2, 2):
        j = next((h for h in range(i+1, n) if A[i][h]), None)
        if j is None:
            return 0
        if j != i+1:
            A[j], A[i+1] = A[i+1], A[j]
            for row in A:
                row[j], row[i+1] = row[i+1], row[j]
            sign = -sign
        p = A[i][i+1]
        for a in range(i+2, n):
            for b in range(a+1, n):
                v = p*A[a][b]-A[i][a]*A[i+1][b]+A[i][b]*A[i+1][a]
                A[a][b] = v // prev
                A[b][a] = -A[a][b]
        prev = p
    return sign*A[-2][-1]

# A weak row becomes a north/east path with horizontal steps at heights
# entry + row index. Positive inner rows start at (mu_j,j); the other
# paths start at (1,h), with strictly increasing free heights h >= H.
# All end at (lambda_i,f_i). This is LGV with a minor sum over free starts.
@lru_cache(maxsize=300000)
def pair(L, f, R, g, H):
    total = C(R+g-H, R)
    def term(v):
        return C(L-1+f-v, L-1)*(C(R+g-v, R)+C(R+g-v-1, R)-total)
    if f >= H:
        return sum(term(v) for v in range(H, f+1))
    return -sum(term(v) for v in range(f+1, H))

def kernel(la, mu):
    N, s, rows = la[0], len(mu), len(la)
    H = s+1
    odd = (rows-s) % 2
    n = s+rows-1+odd
    M = [[0]*n for _ in range(n)]
    def put(i, j, v):
        M[i][j], M[j][i] = v, -v
    # t=0 by polynomial continuation, so f_i=i-1 except in row 1.
    for i in range(1, rows):
        a = s+i-1
        for j, u in enumerate(mu, 1):
            k = la[i]-u
            put(j-1, a, C(k+i-j, k))
        for j in range(i+1, rows):
            put(a, s+j-1, pair(la[i], i, la[j], j, H))
        if odd:
            put(a, n-1, C(la[i]+i-H, la[i]))
    weights = []
    for a in range(n):
        minor = [row[:a]+row[a+1:] for i,row in enumerate(M) if i != a]
        weights.append((-1)**(a+s*(s+1)//2)*pf(minor))
    def flagged(f):
        v = [-C(N-u+f-j, N-u) for j,u in enumerate(mu, 1)]
        v.extend(pair(N, f, la[i], i, H) for i in range(1, rows))
        if odd:
            v.append(C(N+f-H, N))
        return sum(x*y for x,y in zip(v, weights))
    # Pin e by differencing its top-row flag. For t=i+j+1 this is
    # (A^i X B^j)[mu,lambda]. At (i,j)=(-q-1,q) it is the conjugation
    # sample (A^-q H0 B^q) of the marked deletion equation.
    # A pair entry has flag degree <= N+lambda_2 before differencing.
    bound = min(sum(la)-sum(mu)-1, N+(la[1] if rows>1 else 0)-1)
    vals = [flagged(-q) for q in range(bound+3)]
    f = [a-b for a,b in zip(vals, vals[1:])]
    h = []
    while f:
        h.append(f[0])
        f = [a-b for a,b in zip(f, f[1:])]
    assert h.pop() == 0, (la, mu, h)
    while len(h)>1 and h[-1]==0:
        h.pop()
    d = len(h)-1
    return tuple(sum(h[i]*comb(d-i,j-i) for i in range(j+1)) for j in range(d+1))

def moment(B, p=0, r=0):
    d = len(B)-1
    return sum(Fraction(b,(d+p+r+1)*comb(d+p+r,p+j)) for j,b in enumerate(B) if b)

def dual(N, la, mu):
    def complement(v):
        return tuple(j for j in range(N,0,-1) if j not in v)
    return complement(mu), complement(la)

def sparse(B):
    return [(i,x) for i,x in enumerate(B) if x]

seed = (13,12,11,9,8,7,5,4,3,1), (10,6,2)
B = kernel(*seed)
assert sparse(B)==list(zip(range(9,16),(2,44,590,2824,590,44,2))), B
assert moment(B)==Fraction(69827,1115464350)
assert moment(kernel((16,15,14,8,6,5,3,1),(9,8,7)),2,2)==Fraction(389,637408200)
print("Pinned-flag deletion samples reproduce the seed and the independent width-16 hook.",flush=True)

for N in range(13,25):
    fam = {}
    cuts = {}
    for a,b,c,d in product(range(1,7),repeat=4):
        if a+b+c+d==N:
            la = tuple(range(N,N-a-b,-1))+tuple(range(c,0,-1))
            mu = tuple(range(a+b,b,-1))
            fam[la,mu] = (a,b,c,d)
    if N==13:
        triples = (z[::-1] for z in combinations(range(1,N),3))
    else:
        centers = ((3*N+2)//4,N//2,(N+1)//6)
        triples = product(*(range(v-1,v+2) for v in centers))
    for mu in triples:
        la = dual(N,(),mu)[0]
        if all(a<=b for a,b in zip(mu,la)) and len(mu)<=len(la):
            cuts[la,mu] = mu
    cache = {}
    for name,G in (("cuts",cuts),("dilations",fam)):
        hist = Counter()
        half = Counter()
        zero = 0
        minell = None
        for (la,mu),par in G.items():
            dl,du = dual(N,la,mu)
            if (la,mu) not in cache:
                B = kernel(la,mu)
                cache[la,mu] = B
                cache[dl,du] = B[::-1]
                if (la,mu)==(dl,du):
                    assert B==B[::-1]
            B = cache[la,mu]
            midpoint = Fraction(sum(B),2**(len(B)-1))
            if min(B)<0:
                print("ROOT TEST NEEDED",N,name,par,la,mu,B,midpoint,flush=True)
            hist[len(B)-1] += 1
            half[midpoint] += 1
            zero += not any(B)
            if any(B):
                rec = (moment(B),par)
                if minell is None or rec<minell:
                    minell=rec
        print(N,name,"tested",len(G),"zero",zero,"degrees",sorted(hist.items()),
              "midpoints",sorted(half.items()),"min nonzero linear",minell,flush=True)
```
