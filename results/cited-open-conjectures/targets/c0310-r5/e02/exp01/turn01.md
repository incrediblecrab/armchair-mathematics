```python
from math import comb, factorial, prod
from time import monotonic
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z = int

def partitions(n, slots, cap):
    if n == 0:
        yield (0,) * slots
    elif slots:
        for h in range((n + slots - 1) // slots, min(n, cap) + 1):
            for tail in partitions(n - h, slots - 1, h):
                yield (h,) + tail

def direct(J):
    r = len(J)
    D = r * (r - 1) // 2 + sum(J)
    def value(t):
        m = [prod(h + (n + 1 - h) * t for h in range(1, n + 1))
             for n in range(r + J[-1])]
        A = [[m[i+j] for j in J] for i in range(r)]
        prev, sign = 1, 1
        for i in range(r-1):
            if not A[i][i]:
                p = next((p for p in range(i+1, r) if A[p][i]), None)
                if p is None:
                    return 0
                A[i], A[p] = A[p], A[i]
                sign = -sign
            piv = A[i][i]
            for p in range(i+1, r):
                for q in range(i+1, r):
                    num = piv*A[p][q] - A[p][i]*A[i][q]
                    A[p][q], rem = divmod(num, prev)
                    assert rem == 0
            prev = piv
        return sign*A[-1][-1]
    vals = [value(t) for t in range(D+1)]
    coeff = [0]*(D+1)
    falling = [1]
    for j in range(D+1):
        a, rem = divmod(vals[0], factorial(j))
        assert not rem
        for k, v in enumerate(falling):
            coeff[k] += a*v
        vals = [y-x for x,y in zip(vals, vals[1:])]
        falling = [x-j*y for x,y in zip([0]+falling, falling+[0])]
    return coeff

def unit_inverse(x, bits):
    y, prec = Z(1), 1
    assert x & 1
    while prec < bits:
        prec = min(bits, 2*prec)
        mask = (Z(1)<<prec)-1
        y = (y*(2-((x & mask)*y & mask))) & mask
    return y

def scan(r, Emax=24):
    Dmax = r*(r-1)+Emax
    Amax = factorial(r)*(2*r-1+Emax)**Dmax
    w = (8*Amax).bit_length()
    B = Z(1)<<w
    L = Dmax//2+1
    N = w*L
    mask = (Z(1)<<N)-1
    v = [2*((factorial(i) & -factorial(i)).bit_length()-1) for i in range(r)]
    guard = (Z(1)<<(N+max(v)))-1
    cols = r+Emax
    moments = [prod((h+(n+1-h)*B) for h in range(1,n+1)) & guard
               for n in range(r+cols-1)]
    A = []
    for i in range(r):
        row = [(-1)**(i-k)*comb(i,k)*(factorial(i)//factorial(k)) for k in range(i+1)]
        line = [sum(row[k]*moments[k+j] for k in range(i+1)) for j in range(cols)]
        assert all(not (x & ((1<<v[i])-1)) for x in line)
        A.append([(x>>v[i]) & mask for x in line])

    det = Z(1)<<sum(v)
    for i in range(r):
        piv = A[i][i]
        det = (det*piv) & mask
        inv = unit_inverse(piv, N)
        A[i][i+1:] = [(x*inv)&mask for x in A[i][i+1:]]
        for k in range(r):
            if k != i:
                a = A[k][i]
                for j in range(i+1, cols):
                    A[k][j] = (A[k][j]-a*A[i][j]) & mask
    W = [[x if (r-1-i)%2 == 0 else -x for x in A[i][r:]] for i in range(r)]
    S = {((), ()): det}
    rep = mask//(B-1)
    bias = (B//2-1)*rep
    high = (B//2)*rep
    pn = [1]+[0]*Emax
    for part in range(1,r+1):
        for e in range(part,Emax+1):
            pn[e] += pn[e-part]
    shapes = checks = not_rising = zeros = 0
    smallest = None
    samples = []
    for e in range(Emax+1):
        degree = r*(r-1)+e
        mid = degree//2
        test = high & ((Z(1)<<(w*(mid+1)))-1)
        cnt = 0
        for nu in partitions(e,r,e):
            J = tuple(i+d for i,d in enumerate(reversed(nu)))
            H = tuple(i for i in reversed(range(r)) if i not in J)
            T = tuple(j-r for j in J if j>=r)
            if H:
                acc = 0
                h, hs = H[0], H[1:]
                for q,t in enumerate(T):
                    a = W[h][t]*S[hs, T[:q]+T[q+1:]]
                    acc = acc-a if q%2 else acc+a
                s = S[H,T] = acc & mask
            else:
                s = det
            packed = s+bias
            if (packed & test) != test:
                for k in range(mid+1):
                    ck = int(((s+bias+rep)>>(w*k)) & (B-1)) - int(B//2)
                    if ck < 0:
                        independent = direct(J)
                        assert independent[k] == ck
                        print("NEGATIVE", tuple(range(r)), J, k, ck, "nu", nu, flush=True)
                        raise SystemExit
                    zeros += (ck == 0)
            rise_mask = test ^ (B//2)
            if (((s-(s<<w)+bias) & rise_mask) != rise_mask):
                not_rising += 1
            if mid >= 2:
                c2 = int(((s+bias+rep)>>(2*w)) & (B-1))-int(B//2)
                if smallest is None or c2 < smallest:
                    smallest = c2
            if (r == 3 and nu == (3,2,1)) or (r == 12 and nu[:5] == (7,6,5,4,2)):
                c = direct(J)
                assert c == c[::-1]
                for k in range(mid+1):
                    assert c[k] == int(((s+bias+rep)>>(k*w)) & (B-1))-int(B//2)
                samples.append((J, 2, c[2], mid, c[mid]))
            checks += max(0,mid-1)
            cnt += 1
        assert cnt == pn[e]
        shapes += cnt
    pairs = sum(pn[e]*sum(pn[:Emax+1-e]) for e in range(Emax+1))
    print("r,Emax,shapes,k>=2 checks,ordered pairs,zero half-coeffs,not strictly rising,min c2:",
          r,Emax,shapes,checks,pairs,zeros,not_rising,smallest,flush=True)
    for sample in samples:
        print("independent sample J,k,ck,mid,cmid:",sample,flush=True)

start = monotonic()
print("integer backend",Z.__module__,flush=True)
for rank in range(2,13):
    scan(rank)
    print("elapsed", round(monotonic()-start,1), flush=True)
    if monotonic()-start > 225 and rank < 12:
        print("resume at rank",rank+1,flush=True)
        break
```
