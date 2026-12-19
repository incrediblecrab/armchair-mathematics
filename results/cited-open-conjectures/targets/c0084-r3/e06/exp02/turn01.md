```python
from itertools import combinations, permutations, product
from collections import Counter

# D_n windows: s_i swaps positions i,i+1 (1-based); s_0 negates and
# swaps the first two. A left label (i,j,e) sends i to e*j and j to e*i.
def right(u, i):
    v = list(u)
    if i == 0:
        v[0], v[1] = -v[1], -v[0]
    else:
        v[i-1], v[i] = v[i], v[i-1]
    return tuple(v)

def length(u):
    return sum(int(p > q) + int(p + q < 0) for p, q in combinations(u, 2))

def desc(u, i):
    return u[0] + u[1] < 0 if i == 0 else u[i-1] > u[i]

def act(t, u):
    i, j, e = t
    def f(v):
        k = abs(v)
        if k == i:
            return e*j if v > 0 else -e*j
        if k == j:
            return e*i if v > 0 else -e*i
        return v
    return tuple(map(f, u))

def subword_ideal(w):
    n = len(w)
    identity = tuple(range(1, n+1))
    u, peel = w, []
    while u != identity:
        i = next(i for i in range(n) if desc(u, i))
        peel.append(i)
        u = right(u, i)
    assert len(peel) == length(w)
    ideal = {identity}
    for i in reversed(peel):
        ideal |= {right(v, i) for v in ideal}
    return ideal

# w0=-Id. By order reversal and the subword property for the two
# commuting generators, u is outside I_w iff -u misses either generator.
# Missing s_m fixes the positive tail set; missing s_(n-1) fixes n.
def excluded(tail, n):
    return int(sum(tail) == -(3*n-3)) | (2 * int(tail[-1] == -n))

print("m n len(x) len(w) d(x) admitted_up positive_up maximal_up positive_maximal detector_jump detector_degree")
for m in range(3, 32, 2):
    a, b, d = m+1, m+2, m+3
    n = d
    T = [(i,j,e) for i,j in combinations(range(1,n+1), 2) for e in (1,-1)]
    J = set(range(n)) - {m, m+2}
    maximal = lambda u: all(desc(u,i) for i in J)
    w0 = tuple(-i for i in range(1,n+1))
    w = right(right(w0,m),m+2)
    x = w0[:m] + (d,b,-a)
    lx, lw = length(x), length(w)
    assert maximal(x) and maximal(w) and not excluded(x[-3:],n)
    assert lw == len(T)-2 and lw-lx == 4*m+1

    if m == 3:
        ideal = subword_ideal(w)
        checked = 0
        for p in permutations(range(1,n+1)):
            for signs in product((1,-1), repeat=n):
                if signs.count(-1) % 2:
                    continue
                u = tuple(v*s for v,s in zip(p,signs))
                assert (u in ideal) == (not excluded(u[-3:],n)), u
                checked += 1
        print("D6 independent subword check: group size, ideal size =", checked, len(ideal))

    def repairs(u):
        out = {}
        for t in T:
            mask = excluded(act(t,u[-3:]),n)
            if mask:
                out[t] = mask
        if m == 3:
            assert set(out) == {t for t in T if act(t,u) not in ideal}
        return out

    rx = repairs(x)
    assert rx == {(b,d,-1):1, (a,d,1):2}, rx
    rows = {}
    for t in T:
        y = act(t,x)
        jump = length(y)-lx
        if jump <= 0 or t in rx:
            continue
        r = repairs(y)
        rows[t] = (len(T)-len(r)-lw, maximal(y), jump, r)
    positive = {t for t,(q,_,_,_) in rows.items() if q > 0}
    maxup = {t for t,(_,mflag,_,_) in rows.items() if mflag}
    expected = {(l,h,e) for l in range(1,m+1) for h in (b,d) for e in (1,-1)}
    ordinary_ab, detector = (a,b,1), (m,b,1)
    assert set(rows) == expected | {ordinary_ab}
    assert positive == expected and maxup == {ordinary_ab,detector}
    assert all(rows[t][3] == {(a,d,1):2} for t in expected)
    assert rows[ordinary_ab][3] == {(a,d,-1):1, (b,d,1):2}
    print(m,n,lx,lw,len(T)-len(rx),len(rows),len(positive),len(maxup),
          len(positive & maxup),rows[detector][2],lw+rows[detector][0])
    if m == 3:
        print("D6 x,w:",x,w,"excluded left labels at x:",rx)
        for t in sorted(maxup):
            print("  maximal left label, image, (defect,maximal,jump,excluded):",
                  t,act(t,x),rows[t])
        print("  all admitted edges by (defect,length jump):",
              sorted(Counter((q,j) for q,_,j,_ in rows.values()).items()))
```
