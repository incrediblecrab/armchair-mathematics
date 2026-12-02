```python
from collections import Counter
from functools import cache
from hashlib import sha256
from math import prod

def div(a, b):
    v, rem = divmod(a, b)
    assert rem == 0
    return v

def independent_grid(q, R=16):
    minus = 1 if q % 4 == 1 else -1
    nonsq = next(i for i in range(2, q) if pow(i, (q-1)//2, q) == q-1)
    qi = [(q**j-1)//(q-1) for j in range(R+1)]

    @cache
    def gaussian(n, k):
        return div(prod(qi[n-k+1:n+1]), prod(qi[1:k+1]))

    @cache
    def orth(d, s):
        if d == 0:
            assert s == 1
            return 1
        t = d//2
        if d % 2:
            return 2*q**(t*t)*prod(q**(2*i)-1 for i in range(1, t+1))
        return 2*q**(t*(t-1))*(q**t-minus**t*s)*prod(q**(2*i)-1 for i in range(1,t))

    def iso_lines(d, s):
        assert d >= 2
        nzero = q**(d-1)
        if d % 2 == 0:
            nzero += (q-1)*minus**(d//2)*s*q**(d//2-1)
        return div(nzero-1, q-1)

    def spanned(U):
        n, a, s = U
        k = n-a
        return k == 0 or k >= 3 or (k == 2 and s == minus)

    def subspaces(n, a, s):
        # Project a subspace to the nondegenerate summand. Choose the radical
        # of its image, then a nondegenerate subspace in the residual quotient.
        row = Counter()
        h, d, p, num_rad = 0, n-a, s, 1
        while True:
            for k in range(d+1):
                for e in ((1,-1) if k else (1,)):
                    if k == d and e != p:
                        continue
                    orbit = div(orth(d,p), orth(k,e)*orth(d-k,p*e))
                    for b in range(a+1):
                        row[b+h+k,b+h,e] += (num_rad*orbit*gaussian(a,b)
                                              * q**((a-b)*(h+k)))
            if d < 2 or not (z := iso_lines(d,p)):
                break
            num_rad = div(num_rad*z, qi[h+1])
            h, d, p = h+1, d-2, p*minus
        dims = Counter()
        for (j,b,e), mult in row.items():
            dims[j] += mult
        assert all(dims[j] == gaussian(n,j) for j in range(n+1))
        return row

    bottom = (0,0,1)
    murows, polys, result = {}, {}, {}
    for n in range(R+1):
        for a in range(n+1):
            for s in ((1,-1) if a<n else (1,)):
                U = n,a,s
                if not spanned(U):
                    continue
                row = subspaces(*U)
                assert row.pop(U) == 1
                # Invert the matrix of subflat counts. mu[V] sums mu(F,U)
                # over all subflats F of type V.
                mu = Counter({U:1})
                for V, mult in row.items():
                    if spanned(V):
                        for W, m in murows[V].items():
                            mu[W] -= mult*m
                murows[U] = mu
                # Theorem 4.1, grouped by the penultimate flat.
                H = [(-1)**n * mu[bottom]] + [0]*max(0,n-1)
                for V, m in mu.items():
                    j = n-V[0]
                    if j >= 2 and m:
                        for i,c in enumerate(polys[V]):
                            w = (-1)**j*m*c
                            for b in range(1,j):
                                H[i+b] += w
                assert H == H[::-1] and min(H) > 0
                polys[U] = tuple(H)
                if n >= 7 and a == 0:
                    result[q,n,1 if s==1 else nonsq] = tuple(H)
    return result

results = {}
for q in (3,5,7,11):
    results.update(independent_grid(q))
text = "".join(f"{q},{r},{u}:"+",".join(map(str,h))+"\n"
               for (q,r,u),h in sorted(results.items()))
digest = sha256(text.encode("ascii")).hexdigest()
print("Independent orbit counts + Theorem 4.1:", len(results), digest, flush=True)
assert digest == "6e581db94efd2dd115b55848e60e1980dbfdecc24494d38eb66973e6c0ef80b1"

def remove_parity_root(h):
    if len(h) % 2:
        return h
    out = [h[0]]
    for c in h[1:-1]:
        out.append(c-out[-1])
    assert out[-1] == h[-1] and out == out[::-1]
    return tuple(out)

reduced = {key: remove_parity_root(h) for key,h in results.items()}

def crossings(h, D):
    # Evaluate D^deg(h) h(-k/D), from k=0 to k=D, using integers only.
    cs = [v*D**i for i,v in enumerate(reversed(h))]
    cells = []
    prev = 1
    for k in range(D+1):
        val = 0
        for c in cs:
            val = -k*val+c
        if val == 0:
            return None
        sign = 1 if val > 0 else -1
        if prev != sign:
            cells.append(k)
        prev = sign
    return tuple(cells)

for D in range(1,513):
    witnesses = {}
    for key,h in reduced.items():
        cells = crossings(h,D)
        if cells is None or 2*len(cells) != len(h)-1:
            break
        witnesses[key] = cells
    else:
        print("Smallest common denominator with all roots separated on [-1,0]:", D)
        print("k denotes (-k/D, -(k-1)/D); other roots by reciprocity and parity.")
        for key in [(3,7,1),(3,8,1),(3,8,2),(11,16,1),(11,16,2)]:
            print(key, witnesses[key])
        break
else:
    print("No common separating denominator <= 512.")
```
