```python
from math import comb, gcd
from time import monotonic

def primitive(p):
    while p and not p[-1]:
        p.pop()
    g = gcd(*p)
    return [a // g for a in p] if g else []

def sturm(g):
    a = primitive(g[:])
    b = primitive([i*a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        divisor = b if b[-1] > 0 else [-v for v in b]
        rem = a[:]
        while len(rem) >= len(divisor):
            shift = len(rem) - len(divisor)
            h = gcd(rem[-1], divisor[-1])
            u, v = divisor[-1] // h, rem[-1] // h
            rem = [u*c for c in rem]
            for i, c in enumerate(divisor):
                rem[shift+i] -= v*c
            rem = primitive(rem)
        a, b = b, [-v for v in rem]
    if len(chain[-1]) > 1:
        import sympy as s
        p = s.Poly.from_list(g[::-1], s.Symbol("z"), domain=s.ZZ).sqf_part()
        return sturm([int(c) for c in p.all_coeffs()[::-1]])
    def variations(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (len(g)-1,
            variations([p[-1]*(-1)**(len(p)-1) for p in chain]),
            variations([p[0] for p in chain]))

def run(q, R, budget):
    start = monotonic()
    H, K, row = [[1]], [None, [1]], [1]
    records = []
    for r in range(1, R+1):
        row = [1] + [row[d-1]+q**d*row[d] for d in range(1,r)] + [1]
        if r > 1:
            a = K[-1]
            t = q**(r-1)
            K.append([-a[0]] + [t*a[j-1]-a[j] for j in range(1,len(a))] + [t*a[-1]])
        h = [0]*r
        for d in range(1,r+1):
            for i, c in enumerate(K[d]):
                c *= row[d]
                for j, v in enumerate(H[r-d]):
                    h[i+j] += c*v
        H.append(h)
        assert h == h[::-1] and h[0] == q**comb(r,2)
        if r < 5:
            continue
        residual, g = h[:], []
        for k in range((r-1)//2+1):
            g.append(residual[k])
            for j in range(r-2*k):
                residual[k+j] -= g[-1]*comb(r-1-2*k,j)
        assert not any(residual) and min(g) > 0
        D, L, U = sturm(g)
        records.append((r, D, L, U))
        if q == 2 and r in (5,6,7):
            print("q,r,gamma ascending,(sf degree,V(-inf),V(0)):", q,r,g,(D,L,U),flush=True)
        if D != L-U:
            print("COUNTEREXAMPLE:",q,r,"H ascending",h,"gamma ascending",g,
                  "Sturm",(D,L,U),flush=True)
            return False
        if monotonic()-start >= budget:
            break
    print("q",q,"ranks 5 through",records[-1][0],
          "max deficit",max(d-l+u for _,d,l,u in records),
          "all simple",all(d==(r-1)//2 for r,d,_,_ in records),
          "last record",records[-1],flush=True)
    return True

for q, R, seconds in [(2,48,65),(3,32,28),(4,30,22),(5,30,22),(8,28,20),(9,28,20)]:
    if not run(q,R,seconds):
        break
```
