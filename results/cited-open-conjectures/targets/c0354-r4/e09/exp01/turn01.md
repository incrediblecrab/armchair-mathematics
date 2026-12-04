```python
from math import comb
from fractions import Fraction
from hashlib import sha256
import sympy as sp
import numpy as np

def L(d, h):
    return sum(comb(d, i) for i in range(h + 1))

def polyL(d, h):
    return sum(sp.prod(d-i for i in range(k))/sp.factorial(k) for k in range(h+1))

t, x = sp.symbols("t x")
budgets = [(a,b) for a in range(3) for b in range(3-a)]
def positive_on_tail(f):
    c = sp.Poly(f.subs(t, x+6), x).all_coeffs()
    assert c[-1] > 0 and min(c) >= 0, c
    return tuple(map(str, c))

for r in range(3):
    p = 3*t+r
    E, G = polyL(p+6,3), polyL(p+4,2)
    cross = [positive_on_tail(6*f) for f in (E-G*(t+3), G*(t+4)-E)]
    monotone = []
    for q, win in ((1,E), (t,E), (t+1,G*(t+4)), (p,G*(p+3))):
        monotone.append(positive_on_tail(6*(t*sp.diff(win,t)-2*win)))
        for a,b in budgets:
            w = sp.Poly(polyL(p,a)*polyL(q,b), t)
            assert w.degree() <= 2 and min(w.all_coeffs()) >= 0
    print("r, crossing and derivative coefficient certificates (descending in t-6):",
          r, cross, monotone)

pref = [[(u & ((1<<j)-1)).bit_count() for j in range(7)] for u in range(64)]
H = [[max(pref[u][j]+pref[v][j]-j for j in range(7))
      for v in range(64)] for u in range(64)]
rc = [int(f"{63-u:06b}"[::-1], 2) for u in range(64)]
for u in range(64):
    for v in range(64):
        assert H[rc[u]][rc[v]] == 6-u.bit_count()-v.bit_count()+H[u][v]

def ok(z, zz):
    u,a,b = z
    v,c,d = zz
    return a+c <= H[u][v] and b+d <= H[rc[u]][rc[v]]

V = [(u,a,b) for u in range(64) for a,b in budgets if ok((u,a,b),(u,a,b))]
edges = sum(u != v and ok((u,a,b),(v,c,d))
            for i,(u,a,b) in enumerate(V) for v,c,d in V[:i])
print("full distinct-trace clique graph:", len(V), edges, flush=True)

# Factor the exact clique search. Each full clique projects into a clique on
# each one-sided graph, hence into some maximal clique on each. Conversely,
# inside a pair of such containers the best legal row at each trace can be
# chosen independently. The suffix graph is the reverse-complement copy.
U = [(u,a) for a in range(3) for u in range(64) if 2*a <= H[u][u]]
N = [sum(1<<j for j,(v,c) in enumerate(U) if i != j and a+c <= H[u][v])
     for i,(u,a) in enumerate(U)]

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

profiles = []
calls = 0
def bk(R,P,X):
    global calls
    calls += 1
    if not P:
        if not X:
            exact = [0,0,0]
            levels = [0,0,0]
            for i in bits(R):
                u,a = U[i]
                levels[a] |= 1<<u
            assert levels[2] & ~levels[1] == levels[1] & ~levels[0] == 0
            exact[:] = [levels[0]^levels[1], levels[1]^levels[2], levels[2]]
            profiles.append(tuple(exact))
        return
    k = max(bits(P|X), key=lambda i:(P&N[i]).bit_count())
    for i in bits(P & ~N[k]):
        z = 1<<i
        bk(R|z, P&N[i], X&N[i])
        P ^= z
        X |= z

bk(0,(1<<len(U))-1,0)
profiles.sort()
assert len(set(profiles)) == len(profiles)
raw = b''.join(m.to_bytes(8,'little') for row in profiles for m in row)
print("one-sided vertices, edges, BK calls, maximal containers, catalogue SHA256:",
      len(U),sum(m.bit_count() for m in N)//2,calls,len(profiles),sha256(raw).hexdigest(),
      flush=True)

def flip(m):
    return sum(1<<rc[u] for u in bits(m))
right = [tuple(flip(m) for m in row) for row in profiles]

points = []
for p in range(1,21):
    E,G = L(p+6,3), L(p+4,2)
    z = Fraction(E,G)-3
    qs = {1,p,max(1,min(p,z.numerator//z.denominator)),
          max(1,min(p,-((-z.numerator)//z.denominator)))}
    points.extend((p,q) for q in sorted(qs))

caps = [(i,j) for i in range(3) for j in range(3)]
def choice(p,q,i,j):
    return max((L(p,a)*L(q,b),a,b) for a,b in budgets if a<=i and b<=j)

def K(d,s):
    h = (d-s)//2
    return (1<<(d-s-2*h))*L(s+2*h,h)

weights = np.array([[choice(p,q,i,j)[0] for p,q in points] for i,j in caps],
                   dtype=np.int32)
best = np.full(len(points),-1,dtype=np.int32)
witness = [None]*len(points)
for li,left in enumerate(profiles):
    hist = np.array([[(left[i]&rr[j]).bit_count() for i,j in caps] for rr in right],
                    dtype=np.int32)
    scores = hist @ weights
    winners = scores.argmax(axis=0)
    vals = scores[winners,np.arange(len(points))]
    for k in np.flatnonzero(vals>best):
        witness[k] = (li,int(winners[k]))
    best = np.maximum(vals,best)

ties, gains = [], []
for k,(p,q) in enumerate(points):
    li,ri = witness[k]
    table = []
    for i,j in caps:
        w,a,b = choice(p,q,i,j)
        for u in bits(profiles[li][i]&right[ri][j]):
            table.append((u,min(a,p),min(b,q)))
    score = sum(L(p,a)*L(q,b) for u,a,b in table)
    assert score == best[k] and len(set(u for u,a,b in table)) == len(table)
    for z in table:
        for zz in table:
            u,a,b = z
            v,c,d = zz
            assert ok(z,zz)
            assert max(0,p-a-c)+(u&v).bit_count() >= p
            assert max(0,q-b-d)+6-(u|v).bit_count() >= q
    target = max(L(p+6,3), L(p+4,2)*(q+3))
    n = p+q+6
    M = max(K(d,p)*K(n-d,q) for d in range(p,n-q+1))
    assert target <= M
    if score == target:
        ties.append((p,q))
    if score > target:
        gains.append((p,q,score,target,M,sorted(table)))
    if k==0 or points[k-1][0]!=p:
        print("p",p,"(q, exact unsaturated maximum, target minus maximum):",
              [(qq,int(best[h]),max(L(p+6,3),L(p+4,2)*(qq+3))-int(best[h]))
               for h,(pp,qq) in enumerate(points) if pp==p])
print("endpoints, ordered container pairs:",len(points),len(profiles)**2)
print("ties:",ties,"gains (trace bit 0 is first):",gains)
```
