```python
from itertools import product
from fractions import Fraction as F

# Direct action: a wrap at the end of the tested block acts by -1 on the tail.
def moments(L, s, a, b):
    D = 3**s
    def tag(a, i):
        return (-1)**sum((i//3**j)%3 == 1 for j in range(s)) if a == "v" else 1
    def step(i, j):
        if j == s:
            return i, -1
        digit = (i // 3**j) % 3
        if digit < 2:
            return i + 3**j, (-1)**digit
        nxt, w = step(i - 2*3**j, j+1)
        return nxt, F(w, 2**(2*3**(L+j)))
    out = {}
    for k in product(range(3), repeat=s):
        total = 0
        for i in range(D):
            u, w = i, tag(b, i)
            for j, p in enumerate(k):
                for _ in range(p):
                    u, dw = step(u, j)
                    w *= dw
            total += tag(a, u)*w
        out[k] = F(total, D)
    return out

# Coefficients of I and X_tail, retaining the incoming carry even for exponent 3.
def transfers(L, k, a, b):
    A = 1 if a == "t" else -1
    B = 1 if b == "t" else -1
    ab = F(2+A*B, 3)
    f = [(ab,0), (F(A-B,3),F(1,3)), (-F(1,3),F(A-B,3)), (0,-ab)]
    c0,c1 = 1,0
    for j,d in enumerate(k):
        eps = F(1,2**(2*3**(L+j)))
        c0,c1 = (c0*f[d][0]+c1*f[d+1][0],
                 eps*(c0*f[d][1]+c1*f[d+1][1]))
    return c0,c1

for s in (1,2,3):
    allm = {(a,b): moments(0,s,a,b) for a,b in product("tv",repeat=2)}
    assert allm["t","t"] == allm["v","v"]
    for (a,b),m in allm.items():
        C = [transfers(0,k,a,b) for k in m]
        assert [x-y for x,y in C] == list(m.values())
        if a != b:
            # Gram norms for each outgoing tail channel (before contracting it).
            print(s,a+b,*(str(sum(v[j]**2 for v in C)) for j in (0,1)))
```
