```python
from hashlib import sha256

# Byte a+7*b represents a+b*t, with t^2=3 over F_7.
def enc(a, b):
    return a % 7 + 7 * (b % 7)

F = range(49)
add = [[enc(x % 7 + y % 7, x // 7 + y // 7) for y in F] for x in F]
sub = [[enc(x % 7 - y % 7, x // 7 - y // 7) for y in F] for x in F]
mul = [[enc((x % 7)*(y % 7) + 3*(x // 7)*(y // 7),
            (x % 7)*(y // 7) + (x // 7)*(y % 7)) for y in F] for x in F]
inv = [None] + [mul[x].index(1) for x in range(1, 49)]
z = (3,6,2,4,1,4,6,6,2,6,2,6,2,2,6,2,4,5,1)

def mm(m, n):
    a,b,c,d = m
    e,f,g,h = n
    return tuple(v % 7 for v in (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h))

I = (1,0,0,1)
m = I
for u in z:
    m = mm((-1,-2*u,1,0), m)
print("raw one-lap matrix:", m)
m = tuple(v * pow(m[2], -1, 7) % 7 for v in m)
N = tuple((v-3*i) % 7 for v,i in zip(m,I))
p = I
for _ in range(7):
    p = mm(m,p)
print("normalized M, (M-3I)^2, M^7:", m, mm(N,N), p)

x = 7
laps = [x]
orbit, Z = [], []
for j, u in enumerate(z * 7, 1):
    assert x >= 7, (j, x)
    orbit.append(x)
    Z.extend((sub[6][x], x, 1))
    x = sub[6][mul[(2*u) % 7][inv[x]]]
    if j % 19 == 0:
        laps.append(x)
print("lap boundaries (encoded):", laps)
print("orbit steps, distinct x, first returning lap:", len(orbit),
      len(set(orbit)), next((i for i in range(1,8) if laps[i] == 7), None))

def trace_terms(seq):
    # Right-multiply rows by T(u) = ((X,u),(1,0)), keeping all coefficients.
    zero = [0] * (len(seq)+1)
    one = zero.copy()
    one[0] = 1
    a,b,c,d = one,zero,zero,one
    def row(f,g,u):
        return ([add[v][w] for v,w in zip([0]+f[:-1], g)],
                [mul[u][v] for v in f])
    for u in seq:
        a,b = row(a,b,u)
        c,d = row(c,d,u)
    return [(i,add[v][w]) for i,(v,w) in enumerate(zip(a,d)) if add[v][w]]

print("seed and expanded trace (degree, coefficient):", trace_terms(z), trace_terms(Z))
w = [1]
for u in Z[:-1]:
    w.append(inv[mul[u][w[-1]]])
h = mul[Z[-1]][w[-1]]
word = w + [mul[v][inv[h] if j % 2 == 1 else h] for j,v in enumerate(w,1)]
print("half length, h, word length, zero letters, word SHA256:",
      len(w), h, len(word), word.count(0), sha256(bytes(word)).hexdigest())

K = 794
L, R = [0]*(K+1), [0]*(K+1)
left, right = [], []
for u,v in zip(word[::2], word[1::2]):
    left.append(bytes(L))
    right.append(bytes(R))
    L[0] = add[L[0]][u]
    for i in range(2,K+1):
        rhs = mul[R[0]][L[i-2]] if i % 4 >= 2 else mul[L[0]][R[i-2]]
        L[i] = sub[rhs][R[i]]
        if i == 2:
            L[1] = L[2]
    R[0] = add[R[0]][v]
    for i in range(2,K+1):
        rhs = mul[R[0]][L[i-2]] if i % 4 >= 2 else mul[L[0]][R[i-2]]
        R[i] = sub[rhs][L[i]]

for k in (794,793):
    ls = [l[:k+1] for l in left]
    rs = [r[:k+1] for r in right]
    n = len(ls)
    bad_eq = bad_part = bad_inc = 0
    for j in range(n):
        s = (j+1) % n
        r = rs[j]
        bad_part += (ls[j][1] != ls[j][2]) + (r[1] != 0)
        bad_inc += (sub[ls[s][0]][ls[j][0]] != word[2*j])
        bad_inc += (sub[rs[s][0]][r[0]] != word[2*j+1])
        for l in (ls[j], ls[s]):
            for i in range(2,k+1):
                rhs = mul[r[0]][l[i-2]] if i % 4 >= 2 else mul[l[0]][r[i-2]]
                bad_eq += (add[l[i]][r[i]] != rhs)
    print("k:", k, "terminal nonzero coordinates (L,R):",
          (sum(bool(a) for a in L[:k+1]), sum(bool(a) for a in R[:k+1])),
          "distinct (L,R):", (len(set(ls)),len(set(rs))),
          "cyclic equations checked:", 2*n*(k-1),
          "violations (eq.1, part, cyclic increment):", (bad_eq,bad_part,bad_inc))
```
