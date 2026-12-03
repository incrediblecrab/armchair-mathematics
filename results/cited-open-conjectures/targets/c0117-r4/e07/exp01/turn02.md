```python
from math import factorial, comb

N = 44
H = [[0] * (N + 3) for _ in range(N + 2)]
H[0][0] = 1
old, cur = {}, {(): 1}
shape_checks = equalities = 0
equality_exceptions = []
for s in range(N + 1):
    nxt = {}
    for p, f in cur.items():
        for r in range(len(p) + 1):
            if r == len(p):
                q = p + (1,)
            elif r == 0 or p[r-1] > p[r]:
                q = p[:r] + (p[r]+1,) + p[r+1:]
            else:
                continue
            nxt[q] = nxt.get(q, 0) + f
    for p, f in nxt.items():
        H[s+1][p[0]] += f*f
    assert sum(H[s+1]) == factorial(s+1)
    assert sum(H[s+1][:3]) == comb(2*s+2, s+1)//(s+2)

    # Distribute Q_s(j)=h_j(s+1)-h_{j-1}(s) among predecessors p of width j.
    mass = [0] * (N + 3)
    for p, f in cur.items():
        if not p:
            continue
        j = p[0]
        fp = nxt[(j+1,) + p[1:]]
        q, r = divmod(s, j)
        # At fixed size and width the first-row hook product for the
        # first-row extension is maximized by shape (j^q,r).
        num = q * (j+q-r+1)
        den = (j+q+1) * (j+q-r)
        assert fp*den <= (s+1)*f*num
        rem = len(p) == 1 or j > p[1]
        wnum = s*old[(() if j == 1 else (j-1,) + p[1:])] if rem else 0
        # gnum/f is the local shifted growth. For a removable top corner
        # the additional same-width successors' first-removal mass is wnum-f.
        gnum = (s+1)*f - fp + (wnum-f if rem else 0)
        if s < 2*j:
            assert rem
            assert wnum >= (2*j-s)*f
            assert (j+2)*fp <= 3*j*f
        else:
            assert (j+2)*((s+1)*f-fp) >= j*(2*j+1)*f
        slack = (j+2)*gnum - j*(2*j+1)*f
        assert slack >= 0
        if j >= 2:
            shape_checks += 1
            if slack == 0:
                equalities += 1
                if p != (j,j):
                    equality_exceptions.append(p)
        mass[j] += f*gnum
    if s:
        for j in range(1, s+2):
            assert mass[j] == H[s+1][j]-H[s][j-1]
    old, cur = cur, nxt

print("Sharp local lower bound j(2j+1)/(j+2): shape checks at j>=2, "
      "ties, ties other than (j,j):", shape_checks, equalities, equality_exceptions[:8])

def coeff(a, b, t):
    return sum(H[a][i]*H[b][t-i]
               for i in range(max(1, t-b), min(a, t-1)+1))

band = [0, 0, 0]
splits = 0
for m in range(2, N+1):
    for n in range(m, N+1):
        for t in range(2*m-1, min(3*m-5, m+n)+1):
            D = coeff(m-1,n+1,t) - coeff(m,n,t)
            terms = []
            for i in range(max(1,t-n), min(m-1,t-1)+1):
                j = t-i
                E = (H[m-1][i]*(H[n+1][j]-H[n][j-1])
                     - (H[m][i]-H[m-1][i-1])*H[n][j])
                assert j >= m and E > 0
                terms.append(E)
                splits += 1
            assert sum(terms) == D
            band[1 + (D > 0) - (D < 0)] += 1
print("New band 2m-1 <= t < 3m-4: full D (-,0,+), supported exact splits:",
      band, splits)
print("One below 3m-4 for m=3: minimum exact certificate margin "
      "Q_n(2)-3*h_2(n), 3<=n<=44:",
      min(H[n+1][2]-H[n][1]-3*H[n][2] for n in range(3,N+1)))
```
