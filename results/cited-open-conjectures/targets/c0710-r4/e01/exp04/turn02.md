```python
from math import gcd, isqrt
from collections import Counter
from sympy import divisors, factorint, primerange, sqrt_mod

H = 10**16

# Complete height search using a smaller auxiliary rational point.
# r=b/(2c), s=sqrt(r²+30), t=sqrt(r²+90).
# X=(r+s)(r+t), Y=X(s+t) give Y²=X(X+30)(X+90), X²-2700=2rY.
# The denominator of X is a square (compare negative prime valuations).
# Write X=U/V², Y=W/V³ in lowest terms. Then
# b/c=(U²-2700V⁴)/(VW), and the squarefree part d of U divides 30.
#
# The cancellation divides 5400: a common prime cannot divide V, and
# U=0,-30V²,-90V² mod p implies p divides 2700,1800,5400 respectively.
# At 3 the numerator valuation is at most 3 (v3(2700)=3); at 5 it is
# at most 2 (108 is nonsquare mod 5); at 2 it is at most 3 (675=3 mod 4).
# Since X>sqrt(2700)>50, W>350V³. Thus V⁴<=16H and U²<=48600H.
vmax = isqrt(isqrt(16*H))
Umax = isqrt(48600*H)
primes = list(primerange(7, 114))
anchors = set()

for d in divisors(30):
    umax = isqrt(Umax//d)
    # U=d*u². Sieve for d*(U+30V²)*(U+90V²) being a square.
    # Bit u of masks[p][V % p] tests this necessary condition modulo p.
    masks = []
    for p in primes:
        qr = {j*j % p for j in range(p)}
        legal = [j for j in range(p)
                 if d*(d*j*j+30)*(d*j*j+90) % p in qr]
        copies = (umax+p)//p
        repeat = ((1 << (p*copies))-1)//((1 << p)-1)
        rows = [repeat*((1 << p)-2) if d % p in qr else 0]
        rows.extend(repeat*sum(1 << (j*v % p) for j in legal)
                    for v in range(1,p))
        masks.append((p, rows))
    for V in range(1, vmax+1):
        if gcd(V,d) != 1:
            continue
        vv = V*V
        uhi = isqrt(isqrt(5400*H + 2700*vv*vv)//d)
        ulo = isqrt(50*vv//d) + 1
        if ulo > uhi:
            continue
        bits = (1 << (uhi+1)) - (1 << ulo)
        for p, rows in masks:
            bits &= rows[V % p]
            if not bits:
                break
        while bits:
            bit = bits & -bits
            bits ^= bit
            u = bit.bit_length()-1
            if gcd(u,V) != 1:
                continue
            U = d*u*u
            Z = d*(U+30*vv)*(U+90*vv)
            w = isqrt(Z)
            if w*w != Z:
                continue
            B, C = U*U-2700*vv*vv, V*u*w
            if B <= 0:
                continue
            g = gcd(B,C)
            assert 5400 % g == 0
            b,c = B//g,C//g
            if max(b,c) <= H:
                assert all(isqrt(b*b+j*c*c)**2 == b*b+j*c*c for j in (120,360))
                anchors.add((b,c))

ordered = sorted(anchors, key=lambda x:(max(x),x))
old = [(1,1),(13,1),(37,2),(1163,84),(13187,1365),(14639,10166),
       (43199,418),(58561,693),(1182961,337292)]
assert [x for x in ordered if max(x)<=10**7] == old
print("complete height bound:", H, "three-anchor count:", len(ordered))
print("three-anchor pairs:", ordered, flush=True)

def benchmark(N):
    R = isqrt(24*N-23)
    return R-R//2-R//3+R//6

lower, both = [], []
for b,c in ordered:
    if b == c:
        continue
    D = b*b-c*c
    # Factor the two small factors separately; exhaust all k without a cutoff.
    fac = Counter(factorint(abs(b-c)))
    fac.update(factorint(b+c))
    ds = [1]
    for p,e in fac.items():
        ds = [x*p**j for x in ds for j in range(e+1)]
    for v in ds:
        u = D//v
        if v+u <= 0 or (v-u)%2:
            continue
        z = (v-u)//2
        k, rem = divmod(z+c,30*c)
        if rem or k < 3:
            continue
        hm,hp = (15*k*k-k)//2,(15*k*k+k)//2
        a,q = b*b,120*c*c
        L,T = a+q*hm,a+q*hp
        assert isqrt(L)**2 == L
        R = isqrt(T)
        lower.append((b,c,k,isqrt(L),T-R*R,(R+1)**2-T))
        if R*R == T:
            N = hp+1
            count = sum((R-r)//q-(b-1-r)//q
                        for r in sqrt_mod(a,q,all_roots=True))
            both.append((b,c,k,N,count,benchmark(N)))
print("all nonseed lower hits (b,c,k,lower root,upper gaps down/up):", sorted(lower))
print("all nonseed five-anchor hits (b,c,k,N,count,benchmark):", sorted(both))
```
