```python
from itertools import product
from math import comb, prod

s = (5, 5, 5, 6)
zero = (0, 0, 0, 0)
corners = list(product((0, 1), (1, 2)))
seed_gamma = {
    (0, 1): [165586, 460803945, 37876807744, 476699720006, 1242683822632, 533721631276],
    (0, 2): [150050, 411339557, 33557904090, 420334368122, 1091891200177, 467635493684],
    (1, 1): [164191, 455777890, 37403407970, 470200946726, 1224624848787, 525560272822],
    (1, 2): [149195, 408260667, 33268504680, 416370555272, 1080899172047, 462676674174],
}
B = [[comb(i, j) for j in range(i+1)] for i in range(13)]
U = [[(-1)**j * comb(d-j, j) for j in range(d//2+1)] for d in range(13)]
all_keys = [sum(t[i] << (4*i) for i in range(4)) for t in product(*(range(v) for v in s))]

def symbolic(delta, b):
    p, outside = [], []
    for J in range(16):
        k = J.bit_count()
        v = (0 if not k else 2 if k == 1 else 4-delta if J == 3 else
             4 if J == 12 or k >= 3 else 3)
        p.append(v + sum(q for i, q in enumerate((3,3,3,4)) if J & (1 << i))
                 - sum(w for e, w in zip((3,6,12,9), (1,b,1,1)) if J & e == e))
        outside.append([i for i in range(4) if not J & (1 << i)])
    assert all(p[i]+p[j] >= p[i|j]+p[i&j] and p[i] <= p[i|j]
               for i in range(16) for j in range(16))
    r = {a: min(12, min(pj + sum(a[i] for i in out) for pj, out in zip(p, outside)))
         for a in product(*(range(q+1) for q in s))}
    flats = sorted((a for a in r if all(r[a[:i]+(a[i]+1,)+a[i+1:]] > r[a]
                    for i in range(4) if a[i] < s[i])), key=r.__getitem__)
    # For n_i >= s_i=p({i}), rank depends only on min(a_i,s_i).
    # In a flat type, coordinate s_i therefore denotes the entire block.
    # A packed key stores the binomial index t_i on each full coordinate
    # (factor binom(n_i,t_i)), and the current count on each nonfull one.
    F = {zero: {0: [1]}}
    for c in flats:
        if c == zero:
            continue
        top = int(c == s)
        h = r[c]
        size = (h-top)//2 + 1
        nonfull = [i for i in range(4) if c[i] < s[i]]
        out = {}
        for z in product(*(range(q+1) for q in c)):
            terms = F.get(z)
            if terms is None:
                continue
            d = h-r[z]
            mult = prod(B[c[i]][z[i]] for i in nonfull) * (-1)**(d+1)
            move = sum((c[i]-z[i]) << (4*i) for i in nonfull)
            kernel = [mult*v for v in U[d-top]]
            # If i becomes full at this step, its existing key digit is
            # z_i, precisely the new binomial index. No scalar is needed.
            for key, poly in terms.items():
                dest = key + move
                if dest not in out:
                    out[dest] = [0]*size
                row = out[dest]
                for j, u in enumerate(kernel):
                    for k, v in enumerate(poly):
                        row[j+k] += u*v
        F[c] = out

    # n_i=s_i+m_i: Vandermonde changes basis to prod binom(m_i,l_i).
    D = F[s]
    for i in range(4):
        out = {}
        for key, poly in D.items():
            t = (key >> (4*i)) & 15
            for j in range(t+1):
                dest = key - (j << (4*i))
                if dest not in out:
                    out[dest] = [0]*6
                row = out[dest]
                for k, v in enumerate(poly):
                    row[k] += B[s[i]][j]*v
        D = out
    assert D[0] == seed_gamma[delta, b]
    return {key: D.get(key, [0]*6) for key in all_keys}

D = {corner: symbolic(*corner) for corner in corners}
mixed = {key: [d-c-b+a for a,b,c,d in zip(*(D[corner][key] for corner in corners))]
         for key in all_keys}
for i, expected in enumerate((42840,42840,2430,1080)):
    assert sum(comb(s[i], j)*mixed[j << (4*i)][0] for j in range(s[i])) == expected
assert mixed[0][0] == 540
print("mixed shifted coefficients by gamma degree: (min,max,nonzero count)",
      [(min(v[k] for v in mixed.values()), max(v[k] for v in mixed.values()),
        sum(v[k] != 0 for v in mixed.values())) for k in range(6)])
print("nonzero shifted coefficient vectors at each corner:",
      [sum(any(v) for v in D[c].values()) for c in corners])

def test(weights, sign):
    minima, num_positive = [], []
    for corner in corners:
        vals = [sign*sum(u*v for u,v in zip(weights, poly)) for poly in D[corner].values()]
        minima.append(min(vals))
        num_positive.append(sum(v > 0 for v in vals))
    strict_seed = all(sign*sum(u*v for u,v in zip(weights,D[c][0])) > 0 for c in corners)
    return min(minima) >= 0 and strict_seed, minima, num_positive

for k in (0, 5):
    print("gamma coefficient", k, test([int(j==k) for j in range(6)], 1))
for e in range(16,-4,-1):
    num, den = -(1 << max(-e,0)), 1 << max(e,0)
    weights = [num**j * den**(5-j) for j in range(6)]
    for sign in (-1,1):
        ok, minima, counts = test(weights, sign)
        if ok:
            print("uniform certificate y =", (num,den), "sign", sign,
                  "corner minima", minima, "positive counts", counts, flush=True)
```
