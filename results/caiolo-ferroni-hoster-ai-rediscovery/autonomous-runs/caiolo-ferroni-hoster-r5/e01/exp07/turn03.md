```python
from math import comb, factorial
from sympy import ZZ
from sympy.polys.rings import ring

R, u, s = ring("u,s", ZZ)
p = 11 + u
m = 7 + (p - 8)*s
zero, one = R.zero, R.one

Q = {(0, 0): one}
for n in range(1, 8):
    for k in range(n + 1):
        Q[n,k] = Q.get((n-1,k), zero) + p**(n-k)*Q.get((n-1,k-1), zero)

fall = [one]
for j in range(6):
    fall.append(fall[-1]*(m-j))
N = [sum(((-1)**j*(720//factorial(j))*fall[j]*Q[7-j,k-j]
          for j in range(k+1)), zero) for k in range(7)]

h = []
for t in range(64):
    rev = [7-r for r in range(6,0,-1) if t & (1 << (r-1))]
    a = N[rev[-1] if rev else 0]
    for lo, hi in zip(rev, rev[1:]):
        a = a * Q[hi,lo]
    h.append(a)
for i in range(6):
    for t in range(64):
        if t & (1 << i):
            h[t] = h[t] - h[t ^ (1 << i)]
g = [zero for _ in range(4)]
for t in range(32):
    if not (t & (t << 1)):
        g[t.bit_count()] += h[63 ^ t]

d,c,b,a = g
D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
def endpoint(F):
    return sum(int(v) for (i,j), v in F.items() if i == 0)
assert [endpoint(f) for f in g] == [
    720*v for v in (2457795781123720910124,1801292719641405553073,
                    308960115735555307644,6866268241442256890)]
assert endpoint(D) == 720**4 * 20622690811481736416754840397401709253002844967070928381822418346535485461614606120

# Entries are coefficients of (1+w)^n F(u,w/(1+w)).
def chart(F):
    du, n = int(F.degree(u)), int(F.degree(s))
    return [[sum(int(F.get((i,j),0))*comb(n-j,k-j) for j in range(k+1))
             for k in range(n+1)] for i in range(du+1)]

# In either compactified coordinate y=z/(1+z), split [0,1] at 1/2.
# For the left half, z^i homogenizes to Z^i(2+Z)^(n-i);
# for the right half it homogenizes to (1+2Z)^i.
def halves(row):
    n = len(row)-1
    return ([2**(n-k)*sum(row[i]*comb(n-i,k-i) for i in range(k+1))
             for k in range(n+1)],
            [2**k*sum(row[i]*comb(i,k) for i in range(k,n+1))
             for k in range(n+1)])

def split(tab, axis):
    rows = tab if axis == "s" else list(zip(*tab))
    pairs = [halves(row) for row in rows]
    sides = [[pair[j] for pair in pairs] for j in range(2)]
    return sides if axis == "s" else [list(zip(*side)) for side in sides]

def certify(F, name):
    A = chart(F)
    entries = [v for row in A for v in row]
    print(name, "bidegree", (len(A)-1,len(A[0])-1),
          "initial chart (-,0,+)", tuple(sum((v>0)-(v<0)==k for v in entries)
                                          for k in (-1,0,1)),
          "min", min(entries), flush=True)
    live = [(A, "")]
    leaves = []
    unresolved = []
    while live:
        T, path = live.pop()
        least = min(map(min,T))
        corners = [T[i][j] for i in (0,-1) for j in (0,-1)]
        if least >= 0 and min(corners) > 0:
            leaves.append((path or "whole", least))
            continue
        if min(corners) <= 0 or len(path) >= 10 or len(leaves)+len(unresolved) > 64:
            unresolved.append((path,min(corners),least))
            continue
        axis = "s" if len(path)%2 == 0 else "u"
        for side, marker in zip(split(T, axis), "lr"):
            live.append((side,path+marker))
    print(" certified leaves:", len(leaves), sorted(leaves)[:12],
          "unresolved:", len(unresolved), unresolved[:4], flush=True)
    return not unresolved

ok = [certify(F, "720*gamma_"+str(i)) for i,F in enumerate(g)]
ok.append(certify(D, "disc(720*G)"))
print("entire region p>=11, 7<=m<=p-1 certified:", all(ok))
```
