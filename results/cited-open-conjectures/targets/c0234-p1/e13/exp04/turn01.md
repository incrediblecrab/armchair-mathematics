```python
from sympy.polys.domains import GF
from sympy.polys.rings import ring

R, X = ring("X", GF(7))
I = (R.one, R.zero, R.zero, R.one)

def transfer_trace(weights):
    a, b, c, d = I
    for t in weights:
        a, b, c, d = a*X + b, a*t, c*X + d, c*t
    return a + d

z = (4, 1, 4, 1, 5, 5, 6, 2)
x = 5
orbit = []
for t in z:
    orbit.append(x)
    x = (-1 - t*pow(x, -1, 7)) % 7
Z = tuple(t for xj in orbit for t in ((-1-xj) % 7, xj, 1))
print("orbit, return:", orbit, x)
print("seed and tripled traces:", transfer_trace(z), transfer_trace(Z))

w = [1]
for t in Z[:-1]:
    w.append(pow(t*w[-1], -1, 7))
word = w + [(-u) % 7 for u in w]
print("half, wrap, nonzero:", w, (Z[-1]*w[-1]) % 7, all(word))

def shears(moves):
    a, b, c, d = I
    for i, u in enumerate(moves):
        if i % 2 == 0:
            b, d = b + a*u*X, d + c*u*X
        else:
            a, c = a + b*u*X, c + d*u*X
    return a, b, c, d

A, B, C, D = shears(w)
t = 5*X**24
print("A-D:", A-D)
print("full product equals I + 5X^24 W K:",
      shears(word) == (1+t*A, -t*B, t*C, 1-t*D))

# Coefficients from the paper's definition: the last letter is retained,
# or it is deleted together with its predecessor.
def rhos(letters):
    prev, cur = [0]*13, [1] + [0]*12
    for u in letters:
        prev, cur = cur, [(u*cur[j] + (prev[j-1] if j else 0)) % 7
                          for j in range(13)]
    return cur

print("rho_1,...,rho_11 on half:  ", rhos(w)[1:12])
print("rho_0,...,rho_10 on inner: ", rhos(w[1:-1])[:11])

def rhs(l, r, i):
    return r[0]*l[i-2] if i % 4 in (2, 3) else l[0]*r[i-2]

def replay(k):
    l, r = [0]*(k+1), [0]*(k+1)
    left, right = [], []
    for u, v in zip(word[::2], word[1::2]):
        left.append(tuple(l))
        right.append(tuple(r))
        l[0] = (l[0] + u) % 7
        for i in range(2, k+1):
            l[i] = (rhs(l, r, i) - r[i]) % 7
            if i == 2:
                l[1] = l[2]
        r[0] = (r[0] + v) % 7
        for i in range(2, k+1):
            r[i] = (rhs(l, r, i) - l[i]) % 7

    def adjacent(p, h):
        return (p[1] == p[2] and h[1] == 0 and
                all((p[i]+h[i]-rhs(p, h, i)) % 7 == 0 for i in range(2, k+1)))

    n = len(left)
    valid = sum(adjacent(p, right[j]) for j in range(n)
                for p in (left[j], left[(j+1) % n]))
    print(f"k={k}: final endpoint nonzero counts, valid cyclic edges, distinct L/R:",
          (sum(map(bool, l)), sum(map(bool, r))), valid,
          (len(set(left)), len(set(right))))

replay(44)
replay(43)
```
