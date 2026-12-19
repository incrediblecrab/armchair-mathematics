```python
from math import gcd, isqrt
from hashlib import sha256
from collections import defaultdict, Counter

P = (2, 3, 5, 7, 11, 13)
R = 3**6
initial = 2 * (16*7)**20 * 13 * (1+R) * R
assert initial < 10**120
print("Gyory-Yu initial exponent majorant:", initial, flush=True)

# Turn 3 certified this maximum throughout the reduced exponent box.
W = 1771561
group = defaultdict(list)
support = {}
def gen(k, x, mask):
    if k == len(P):
        group[mask].append(x)
        support[x] = mask
        return
    gen(k+1, x, mask)
    while x <= W//P[k]:
        x *= P[k]
        gen(k+1, x, mask | (1 << k))
gen(0, 1, 0)
sol = {(1,1,2)}
order = sorted(group, key=lambda m: (m.bit_count(), m))
for h,m in enumerate(order):
    for n in order[h+1:]:
        if m & n or (63 ^ (m|n)).bit_count() < n.bit_count():
            continue
        for x in group[m]:
            for y in group[n]:
                for z in (x+y,abs(x-y)):
                    k = support.get(z)
                    if k is not None and not (k & (m|n)):
                        sol.add(tuple(sorted((x,y,z))))
digest = sha256("".join(f"{a},{b},{c}\n" for a,b,c in sorted(sol)).encode()).hexdigest()
assert digest == "283f38951f766cc380b042d884fe6eae2eab95b5df314a88d18bedbdac092d06"
print("Recovered", len(sol), "triples; digest verified", flush=True)

def sq(x):
    return x >= 0 and isqrt(x)**2 == x

for N, klim, target in [(57,9,13),(70,11,14)]:
    hist = [Counter(),Counter()]
    best = [None,None]
    for v,t,w in sorted(sol):
        for u in sorted({v,t}):
            for K in range(2,klim+1):
                for i in range(1,K):
                    p,d = i*w*w-K*u*u, 2*(K*u-i*w)
                    if p*d <= 0:
                        continue
                    g = gcd(p,d) * (1 if d > 0 else -1)
                    p,d = p//g,d//g
                    # Clear all denominators by (i*d)^2.
                    A,B = (i*p)**2, i*d*u*(2*p+u*d)
                    assert A+i*B == (i*(p+u*d))**2 and A+K*B == (i*(p+w*d))**2
                    copy = int(sq(24*B) and (24*A-B) % (24*B) == 0)
                    lo = K+1-N
                    prefix = [0]
                    for j in range(lo,N):
                        prefix.append(prefix[-1] + sq(A+j*B))
                    for h in range(1-lo):
                        count = prefix[h+N]-prefix[h]
                        hist[copy][count] += 1
                        if best[copy] is None or count > best[copy][0]:
                            a = A+(lo+h)*B
                            idx = [j for j in range(N) if sq(a+j*B)]
                            assert len(idx) == count
                            best[copy] = (count,a,B,idx)
    assert sum(c.total() for c in hist) == {57:240800,70:452319}[N]
    for copy in (0,1):
        m = max(hist[copy])
        print("N",N,"benchmark-equivalent",bool(copy),"windows",hist[copy].total(),
              "max",m,"at max",hist[copy][m],"(count,a,q,indices)",best[copy],flush=True)
    print("winning windows",sum(v for c in hist for k,v in c.items() if k>=target),
          "upper bound if zero occurs",1+isqrt(N-1),flush=True)
```
