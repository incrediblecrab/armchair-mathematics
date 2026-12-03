```python
from math import gcd
from time import monotonic
from collections import Counter

n = 8195
h = n // 2
start = monotonic()
B = [1]
for k in range(h):
    B.append(B[-1] * (n - k) // (k + 1))
c = [k * (n - k) for k in range(h + 1)]
v = [(-b if k & 1 else b) for k, b in enumerate(B)]

# L_k = g * span_Z{(1,s),(0,m)}; m=0 denotes the rank-one tail.
L = [None] * (h + 1)
L[h] = (B[h], c[h], 0)
for k in range(h - 1, 4, -1):
    g, s, m = L[k + 1]
    f = gcd(g, B[k])
    A, U = g // f, B[k] // f
    M = A * gcd(m, U * (c[k] - s))
    S = (s + (pow(U, -1, A) if A > 1 else 0) * U * (c[k] - s)) % M
    assert (A * (s - S)) % M == (U * (c[k] - S)) % M == (A * m) % M == 0
    L[k] = (f, S, M)

def index(a, b):
    g, _, m = L[a]
    G, _, M = L[b]
    q, rem = divmod((G // g)**2 * M, m)
    assert rem == 0
    return q

effective = [k for k in range(5, h - 1) if index(k, k + 1) > 1]
print("full-rank strict inclusions:", len(effective),
      "first 20 (k,index):", [(k, index(k,k+1)) for k in effective[:20]])
print("longest gaps (distance, previous k, next k):",
      sorted(((b-a,a,b) for a,b in zip(effective,effective[1:])), reverse=True)[:12],
      flush=True)

def words(cols, D, T):
    def rec(j, x, y, code):
        if j == len(cols):
            yield x, y, code
            return
        u,w = cols[j]
        yield from rec(j+1, x, y, code)
        yield from rec(j+1, (x+u)%D, (y+w)%T, code+3**j)
        yield from rec(j+1, (x-u)%D, (y-w)%T, code+2*3**j)
    return rec(0,0,0,0)

def decode(z, a):
    out = []
    while z:
        z, t = divmod(z, 3)
        if t:
            out.append((a, 1 if t == 1 else -1))
        a += 1
    return tuple(out)

# A state is its exact prefix vector and the signed support producing it.
states = [(0,0,())]
a = 5
blocks = 0
peak = 1
milestones = []
reason = ""
while a < h - 1:
    if monotonic() - start > 240:
        reason = "time budget before next complete block"
        break
    N = len(states)
    options = []
    for b in range(a+1, min(a+30,h-1)+1):
        w = b-a
        q = index(a,b)
        if q == 1 and b != h-1:
            continue
        r = min(range(min(10,w)+1), key=lambda t: 3**t + N*3**(w-t))
        work = 3**r + N*3**(w-r)
        if work > 2500000:
            continue
        # Exact ratio used only for planning; never for discarding words.
        expected = N*3**w
        options.append((b,r,work,expected,q))
        if (N == 1 and w == 1 and q > 1) or q >= 12*expected:
            break
    if not options:
        reason = "no reachable next filter within join budget"
        break
    good = [o for o in options if o[4] >= 12*o[3] or
            (N == 1 and o[0] == a+1 and o[4] > 1)]
    if good:
        b,r,work,expected,q = good[0]
    else:
        from fractions import Fraction
        b,r,work,expected,q = min(options, key=lambda o: Fraction(o[3],o[4]))
        if expected > 10000*q:
            reason = f"join would predict >10000 tuples at b={b} (not executed)"
            break

    g,s,m = L[a]
    G,S,M = L[b]
    D = G//g
    e = gcd(D*M, s-S, m)
    T = D*M//e
    cols = []
    for i in range(a,b):
        u = v[i]//g
        w, rem = divmod(u*(c[i]-S), e)
        assert not rem
        cols.append((u%D, w%T))
    cut = b-a-r
    right = {}
    for u,w,z in words(cols[cut:],D,T):
        right.setdefault((u,w),[]).append(z)
    new = []
    abort = False
    for X,Y,supp in states:
        x,rx = divmod(X,g)
        y,ry = divmod(Y-S*X,g*e)
        assert not rx and not ry
        for u,w,z in words(cols[:cut],D,T):
            hits = right.get(((-x-u)%D,(-y-w)%T), ())
            for zz in hits:
                extra = decode(z + 3**cut*zz, a)
                if not supp and extra and extra[0][1] < 0:
                    continue
                XX = X + sum(d*v[i] for i,d in extra)
                YY = Y + sum(d*v[i]*c[i] for i,d in extra)
                assert XX % G == 0 and (YY-S*XX) % (G*M) == 0
                new.append((XX,YY,supp+extra))
                if len(new) > 10000:
                    abort = True
                    break
            if abort:
                break
        if abort:
            break
    if abort:
        reason = f"actual survivor budget exceeded within [{a},{b}); block not counted"
        break
    states = new
    blocks += 1
    peak = max(peak,len(states))
    if blocks <= 15 or len(states) > 50 or b//250 != a//250:
        milestones.append((a,b,N,len(states)))
    a = b

print("complete blocks:", blocks, "first undecided index:", a,
      "oriented prefixes:", len(states), "peak at completed cuts:", peak)
print("milestones (start,stop,input,output):", milestones[:20], "...", milestones[-10:])
if a == h-1:
    from itertools import product
    ans = []
    for X,Y,supp in states:
        for i,j in product((0,1,-1),repeat=2):
            ss = supp + tuple((k,d) for k,d in ((h-1,i),(h,j)) if d)
            if ss and ss[0][1] < 0:
                continue
            if X+i*v[h-1]+j*v[h] == Y+i*v[h-1]*c[h-1]+j*v[h]*c[h] == 0:
                ans.append(ss)
    print("EXACT full relations up to global sign:", len(ans), "first four:", ans[:4])
else:
    print("stopping reason:", reason)
    print("next 40 strict inclusions:", [(k,index(k,k+1)) for k in effective if k >= a][:40])
    print("smallest support sizes at cut:", sorted(Counter(len(s) for _,_,s in states).items())[:12])
```
