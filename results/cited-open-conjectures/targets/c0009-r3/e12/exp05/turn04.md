```python
from itertools import product, combinations
from functools import cache
from collections import defaultdict, Counter
import numpy as np

# Eliminate the rank bound from the packet transfer: retain the actual blue
# relation at each interface. Arbitrary relations include every ranked rule.
# Other interpacket edges may be blue: a blue b-perimeter uses exactly one
# vertex per packet and hence no edge between nonconsecutive packets.
K = (2, 3, 4)
O = ((0, 4, 1, 3, 2), (4, 0, 3, 1, 2))
univ = np.arange(65536, dtype=np.uint16)

@cache
def patterns(lengths, interface):
    # Low bits refer to the indicated interface; high bits to last -> first
    # in a triple. Cross-edges not on either interface are blue.
    pts = [(h, i) for h,k in enumerate(lengths) for i in range(k)]
    T = set()
    for s in combinations(pts, 5):
        if len({h for h,i in s}) != len(lengths):
            continue
        for o in O:
            m = 0
            for u,v in zip(o, o[1:]):
                (h,i),(g,j) = s[u],s[v]
                if h == g:
                    continue
                pair = (h,g)
                if pair == interface:
                    m |= 1 << (4*i+j)
                elif pair[::-1] == interface:
                    m |= 1 << (4*j+i)
                elif len(lengths) == 3 and pair == (2,0):
                    m |= 1 << (16+4*i+j)
                elif len(lengths) == 3 and pair == (0,2):
                    m |= 1 << (16+4*j+i)
                else:
                    break
            else:
                T.add(m)
    minimal = []
    for m in sorted(T, key=int.bit_count):
        if not any((t&m) == t for t in minimal):
            minimal.append(m)
    return tuple(minimal)

@cache
def normal(k,l):
    full = sum(1 << (4*i+j) for i in range(k) for j in range(l))
    Z = univ[(univ & (65535^full)) == 0]
    for m in patterns((k,l),(0,1)):
        Z = Z[(Z & m) != 0]
    return Z

def antichain(xs):
    xs = set(map(int,xs))
    if len(xs) < 400:
        out = []
        for x in sorted(xs, key=lambda x:(x.bit_count(),x)):
            if not any((x&y) == y for y in out):
                out.append(x)
        return tuple(sorted(out))
    hit = np.zeros(65536,dtype=bool)
    hit[list(xs)] = True
    lower = hit.copy()
    for j in range(16):
        h = hit.reshape(-1,2,1<<j)
        g = lower.reshape(-1,2,1<<j)
        h[:,1] &= ~g[:,0]
        g[:,1] |= g[:,0]
    return tuple(map(int,np.flatnonzero(hit)))

@cache
def matrices(k,l,extra=()):
    Z = normal(k,l)
    for m in extra:
        Z = Z[(Z&m) != 0]
    return antichain(Z)

@cache
def lut(y):
    u = [0]*16
    for i in range(4):
        row = (y>>(4*i)) & 15
        for s in range(1<<i):
            u[s+(1<<i)] = u[s] | row
    return tuple(u)

def mul(x,y):
    u = lut(y)
    return u[x&15] | u[(x>>4)&15]<<4 | u[(x>>8)&15]<<8 | u[x>>12]<<12

@cache
def tr(x):
    return sum(((x>>(4*i+j))&1) << (4*j+i) for i,j in product(range(4),repeat=2))

for k,l in product(K,repeat=2):
    if 8-k-l <= 2:
        print("interface lengths, total safe, minimal blue:",
              k,l,len(normal(k,l)),len(matrices(k,l)),flush=True)

# H_m[k,l,d] is the inclusion-minimal set of reachable blue path relations
# from first to last through m packets, with total deficit d <= 2.
def step(H):
    T = defaultdict(set)
    for (k,i,d), Ps in H.items():
        for l in K:
            e = d+4-l
            if e <= 2:
                target = T[k,l,e]
                for Q in matrices(i,l):
                    target.update(mul(P,Q) for P in Ps)
    return {key:antichain(val) for key,val in T.items() if val}

history = [None, {(k,k,4-k):(sum(1<<(5*i) for i in range(k)),) for k in K}]
stable = None
for m in range(2,17):
    nxt = step(history[-1])
    history.append(nxt)
    print("inner length, total minimal relations:",m,sum(map(len,nxt.values())),flush=True)
    if nxt == history[-2]:
        stable = m-1
        print("All endpoint-size/deficit antichains fixed from length",stable,flush=True)
        break

def H(m):
    return history[min(m,stable) if stable is not None else m]

@cache
def endopts(side,f,k,t,C):
    pair = (side,side+1)
    extra = tuple(sorted({m & 65535 for m in patterns((f,k,t),pair)
                          if not ((m>>16)&C)}))
    return matrices(f,k,extra) if side == 0 else matrices(k,t,extra)

def restore(m,k,l,d,B):
    if m == 1:
        assert k == l and d == 4-k and B == sum(1<<(5*i) for i in range(k))
        return [k],[]
    prev = d-(4-l)
    for i in K:
        for P in H(m-1).get((k,i,prev),()):
            for Q in matrices(i,l):
                if mul(P,Q) == B:
                    lens, edges = restore(m-1,k,i,prev,P)
                    return lens+[l], edges+[Q]
    raise AssertionError("missing predecessor")

def test(b):
    m = b-2
    stats = Counter()
    for f,s,u,t in product(K,repeat=4):
        d = 2-(4-f)-(4-t)
        Ps = H(m).get((s,u,d),())
        if not Ps:
            continue
        for raw in normal(f,t):
            C = tr(int(raw))
            As,Ds = endopts(0,f,s,t,C),endopts(1,f,u,t,C)
            stats["closing_cases"] += 1
            if not As or not Ds:
                continue
            for A in As:
                CA = mul(C,A)
                for D in Ds:
                    # trace(A P D C) > 0 exactly when these masks intersect.
                    needed = tr(mul(D,CA))
                    stats["endpoint_tests"] += 1
                    for P in Ps:
                        if not (P & needed):
                            lens, masks = restore(m,s,u,d,P)
                            return stats,([f,*lens,t],[A,*masks,D,C])
    return stats,None

def audit(lens, masks):
    b = len(lens)
    V = [(h,i) for h,k in enumerate(lens) for i in range(k)]
    def blue(a,c):
        h,i = a
        g,j = c
        if h == g:
            return False
        if (g+1)%b == h:
            h,i,g,j = g,j,h,i
        return (h+1)%b != g or bool(masks[h] & (1<<(4*i+j)))
    E = [[blue(v,w) for w in V] for v in V]
    n = len(V)
    r = [0,0]
    for s in combinations(range(n),5):
        for j,o in enumerate(O):
            r[j] += not any(E[s[x]][s[y]] for x,y in zip(o,o[1:]))
    cycles = 0
    for i in range(n):
        p = [int(i==j) for j in range(n)]
        for _ in range(b-1):
            p = [sum(p[h] for h in range(i,j) if E[h][j]) for j in range(n)]
        cycles += sum(p[j] for j in range(i+1,n) if E[i][j])
    return n,*r,cycles

last = max(7,stable+2) if stable is not None else len(history)+1
for b in range(7,last+1):
    stats,found = test(b)
    print("b, target, statistics, survivor:",b,4*b-2,dict(stats),found,flush=True)
    if found:
        cert = audit(*found)
        print("full graph order, red F, red R, blue perimeters:",cert,flush=True)
        assert cert == (4*b-2,0,0,0)
        break
else:
    if stable is not None:
        print("All b>=7 excluded even with arbitrary boundary relations, not just ranked ones.")
```
