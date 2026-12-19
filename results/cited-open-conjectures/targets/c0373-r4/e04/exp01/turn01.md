```python
from math import comb, factorial, isqrt

def count(n, k):
    assert 1 <= k <= n and 2*k > n
    term = comb(n, k)**2 * factorial(n-k)
    total = term
    for t in range(k, n):
        p = (n-t) * (2*t) * (2*t+1)
        q = (t+1)**2 * (t+1-k) * (t+k)
        term = -(term*p // q)
        total += term
    assert total > 0
    return total

# Extract (t!)^2 [x^(2t)] sum_{j>=k} J_j(2x)^2 directly.
# In the Fredholm determinant for the cutoff k-1, each kernel entry
# starts at degree >=2k, so minors of size >=2 cannot affect 2n<4k.
# Differencing the two linear traces leaves the sum of Bessel squares.
N = 36
coeff = {}
for t in range(1, N+1):
    tail = 0
    for j in range(t, 0, -1):
        conv = sum(comb(t, a)*comb(t, a+j) for a in range(t-j+1))
        assert conv == comb(2*t, t-j)
        tail += (-1)**(t-j) * conv
        assert tail == (-1)**(t-j) * comb(2*t-1, t-j)
        coeff[t, j] = tail

# Independent exact rows: Young-lattice branching gives f^lambda;
# RSK contributes its square to the row indexed by lambda_1.
shapes = {(): 1}
checked = 0
for n in range(1, N+1):
    nxt = {}
    for lam, f in shapes.items():
        for i in range(len(lam)+1):
            if i and i < len(lam) and lam[i] == lam[i-1]:
                continue
            mu = (lam+(1,) if i == len(lam) else
                  lam[:i]+(lam[i]+1,)+lam[i+1:])
            nxt[mu] = nxt.get(mu, 0) + f
    shapes = nxt
    row = [0]*(n+1)
    for lam, f in shapes.items():
        row[lam[0]] += f*f
    assert sum(row) == factorial(n)
    for k in range(n//2+1, n+1):
        # Undo Poissonization by multiplying by exp(x^2).
        extracted = sum(comb(n,t)**2 * factorial(n-t) * coeff[t,k]
                        for t in range(k, n+1))
        assert count(n,k) == extracted == row[k], (n,k)
        checked += 1
    if n == 18:
        assert row[10:] == [16029615164446,1470147102730,93574631242,
                            4166173834,128922442,2708305,36721,289,1]
print("Verified trace coefficients:", len(coeff),
      "independent RSK right-tail counts:", checked, flush=True)

S = 1 << 384
def ceildiv(a, b):
    return -(-a // b)

def search(n):
    R = (n-1).bit_length()+2
    c = 2*n - (isqrt(8*n*n)+1)//2
    w = 12
    while True:
        base = c-w-R-1
        counts = [count(n,k) for k in range(base, c+w+R+2)]
        bounds = []
        for a,b,d in zip(counts, counts[1:], counts[2:]):
            num, den = S*a*d, b*b
            bounds.append((num//den, ceildiv(num,den)))
        history = []
        falling = True
        previous = None
        for r in range(R+1):
            first = base+1+r
            for i,(l,h) in enumerate(bounds):
                if h >= S:
                    k = first+i
                    v = counts[k-r-1-base:k+r+2-base]
                    for _ in range(r):
                        v = [b*b-a*d for a,b,d in zip(v,v[1:],v[2:])]
                    a,b,d = v
                    z = b*b-a*d
                    print("Exact reconstruction (n,k,order):", (n,k,r+1),
                          "predecessor bit lengths:", [x.bit_length() for x in v],
                          "negative:", z < 0, "negative magnitude bits:", abs(z).bit_length(),
                          flush=True)
                    raise ArithmeticError("negative found" if z < 0 else
                                          "zero or inconclusive interval: refine")
            start = c-w-first
            band = bounds[start:start+2*w+1]
            peak = max(range(len(band)), key=lambda i: band[i][0])
            L,H = band[peak]
            if max(band[0][1],band[-1][1]) >= L:
                break
            assert L > max(h for i,(_,h) in enumerate(band) if i != peak)
            if previous is not None:
                falling &= all(h < old_l for (_,h),(old_l,_) in zip(band,previous))
            previous = band
            history.append((r,c-w+peak,L,H))
            if r < R:
                out = []
                for (al,ah),(bl,bh),(dl,dh) in zip(bounds,bounds[1:],bounds[2:]):
                    lo = bl*bl*(S-ah)*(S-dh) // (S*(S-bl)**2)
                    hi = ceildiv(bh*bh*(S-al)*(S-dl), S*(S-bh)**2)
                    out.append((lo,hi))
                bounds = out
        else:
            stop = next((r for r,k,l,h in history if 3*h <= S), None)
            assert stop is None or all(3*l > S for r,k,l,h in history[:stop])
            print("n,band,R:", (n,(c-w,c+w),R), "first local max<=1/3:", stop,
                  "every site strictly decreasing:", falling,
                  "peak positions by order:", [k for r,k,l,h in history], flush=True)
            for r,k,l,h in history:
                if r in {0,R,stop,None if stop is None else stop-1}:
                    p = 30 if r == R else 12
                    print("  r,k,lower,upper,decimal denominator exponent:",
                          r,k,l*10**p//S,ceildiv(h*10**p,S),p, flush=True)
            return
        w *= 2

for m in (11,12,13):
    for delta in (-1,0,1):
        search(2**m+delta)
```
