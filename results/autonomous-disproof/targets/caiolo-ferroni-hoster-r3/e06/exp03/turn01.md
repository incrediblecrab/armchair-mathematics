```python
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from math import comb, gcd

def exact_div(a, b):
    v, rem = divmod(a, b)
    assert rem == 0, (a, b)
    return v

def primitive(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = gcd(*p)
    return [v // g for v in p]

def sturm_chain(p):
    a = primitive(list(p))
    b = primitive([i*a[i] for i in range(1, len(a))])
    chain = [a]
    while b:
        chain.append(b)
        w = a[:]
        while len(w) >= len(b):
            k = len(w) - len(b)
            g = gcd(w[-1], b[-1])
            s = abs(b[-1]) // g
            t = (w[-1] // g) * (1 if b[-1] > 0 else -1)
            w = [s*v for v in w]
            for i, v in enumerate(b):
                w[k+i] -= t*v
            w = primitive(w)
        a, b = b, [-v for v in w]
    return chain

def certificate(h):
    seq = sturm_chain(h)
    if len(seq[-1]) > 1:
        a, b = seq[0][:], seq[-1]
        quotient = [0]*(len(a)-len(b)+1)
        while len(a) >= len(b):
            k = len(a)-len(b)
            t = quotient[k] = exact_div(a[-1], b[-1])
            for i, v in enumerate(b):
                a[k+i] -= t*v
            while a and not a[-1]:
                a.pop()
        assert not a
        seq = sturm_chain(quotient)
    assert len(seq[-1]) == 1
    def changes(values):
        signs = [v > 0 for v in values if v]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    return (len(seq[0])-1,
            changes([p[-1]*(-1)**(len(p)-1) for p in seq]),
            changes([p[0] for p in seq]),
            changes([p[-1] for p in seq]))

def grid(q, R=16):
    squares = {i*i % q for i in range(1, q)}
    u = min(set(range(1, q)) - squares)
    minus = int(q-1 not in squares)
    bit = lambda v: int(v not in squares)
    qi = [(q**j-1)//(q-1) for j in range(R+1)]
    flags = [1]
    gauss = [[1]]
    for n in range(1, R+1):
        flags.append(flags[-1]*qi[n])
        prev = gauss[-1]
        gauss.append([1]+[prev[j]+q**(n-j)*prev[j-1] for j in range(1,n)]+[1])

    @cache
    def norms(m, e):
        if not m:
            assert e == 0
            return (1,)+(0,)*(q-1)
        prev = norms(m-1, 0)
        c = u if e else 1
        return tuple(sum(prev[(t-c*i*i) % q] for i in range(q)) for t in range(q))

    def spanned(U):
        n, a, e = U
        return n == a or norms(n-a, e)[0] > 1

    @cache
    def hyperplanes(U):
        n, a, e = U
        m = n-a
        row = Counter()
        if a:
            row[n-1, a-1, e] += q**m * qi[a]
        if m:
            N = norms(m,e)
            z = exact_div(N[0]-1, q-1)
            if z:
                row[n-1, a+1, e ^ minus] += z
            for b in (0,1):
                z = exact_div(sum(N[t] for t in range(1,q) if bit(t)==b), q-1)
                if z:
                    row[n-1, a, e ^ b] += z
        assert sum(row.values()) == qi[n]
        return row

    bottom = (0,0,0)
    C, mob, H = {bottom: (1,)}, {bottom: 1}, {}
    checked = 0
    for n in range(1,R+1):
        for a in range(n+1):
            for e in range(1 if a==n else 2):
                U = (n,a,e)
                raw = {U: 1}
                proper = {}
                for j in range(1,n+1):
                    nxt = defaultdict(int)
                    for V, count in raw.items():
                        for W, mult in hyperplanes(V).items():
                            nxt[W] += count*mult
                    raw = nxt
                    row = {W: exact_div(v, flags[j]) for W,v in raw.items()}
                    assert sum(row.values()) == gauss[n][j]
                    checked += 1
                    proper.update(row)
                if not spanned(U):
                    continue
                sub = {V:k for V,k in proper.items() if spanned(V)}
                pts = exact_div(q**a * norms(n-a,e)[0]-1, q-1)
                if n >= 2:
                    assert sub.get((1,1,0),0) == pts
                if n >= 3:
                    assert (comb(pts,2) == sub.get((2,2,0),0)*comb(q+1,2)
                            + sub.get((2,0,minus),0))
                # C_U = (A^{-1})_{0,U}; H_U = (C T)_{0,U}.
                c, tail = [0]*(n+1), [0]*(n+1)
                for V, count in sub.items():
                    j = n-V[0]
                    scale = (-1)**j * count
                    for i, v in enumerate(C[V]):
                        w = scale*v
                        tail[i+j] += w
                        for k in range(i,i+j+1):
                            c[k] -= w
                h = [v+w for v,w in zip(c,tail)]
                assert h.pop() == 0 and h == h[::-1] and min(h) > 0
                C[U] = tuple(c)
                mob[U] = -sum(v*mob[V] for V,v in sub.items())
                assert h[0] == (-1)**n * mob[U]
                if a == 0:
                    H[n,e] = tuple(h)
    v = comb(q,2)
    assert H[3,0] == H[3,1] == (v,2*v+comb(q+1,2)-1,v)
    return u, H, checked

results = {}
for q in (3,5,7,11):
    u, H, checked = grid(q)
    for r in range(7,17):
        for e, coeff in enumerate((1,u)):
            h = H[r,e]
            results[q,r,coeff] = (h, certificate(h))
        if r % 2:
            assert H[r,0] == H[r,1]
    print("q, nonsquare, Gaussian row checks:", q,u,checked, flush=True)

print("Per rank: (sqf degree,V(-inf),V(0),V(+inf)) frequencies")
for r in range(7,17):
    print(r, dict(Counter(c for (q,n,u),(h,c) in results.items() if n==r)))
bad = [(k,h,c) for k,(h,c) in results.items()
       if c[1]-c[3] < c[0] or c[2] != c[3]]
print("Failures:", bad)
print("Distinct H*:", len({h for h,c in results.values()}))
data = "".join(f"{q},{r},{u}:" + ",".join(map(str,h)) + "\n"
               for (q,r,u),(h,c) in sorted(results.items()))
print("SHA256 of full ascending coefficient rows:", sha256(data.encode("ascii")).hexdigest())
print("Exact H*: ascending through center; recover the rest by reflection.")
for (q,r,u),(h,c) in results.items():
    if r % 2 and u != 1:
        continue
    us = (1, min(i for i in range(1,q) if pow(i,(q-1)//2,q)==q-1)) if r%2 else (u,)
    print((q,r,us), h[:(len(h)+1)//2], c)
```
