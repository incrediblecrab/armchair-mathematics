```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial, lcm, prod

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def extend(piv, vectors):
    p = list(piv)
    for x in vectors:
        while x and p[x.bit_length()]:
            x ^= p[x.bit_length()]
        if not x:
            return None
        p[x.bit_length()] = x
    return tuple(p)

def rank(vectors):
    p = {}
    for x in vectors:
        while x and x.bit_length() in p:
            x ^= p[x.bit_length()]
        if x:
            p[x.bit_length()] = x
    return len(p)

class Space:
    def __init__(self, d, Q):
        self.d, self.N, self.Q = d, 1 << d, Q
        self.B = [sum(1 << y for y in range(self.N)
                      if Q[x ^ y] ^ Q[x] ^ Q[y]) for x in range(self.N)]
        self.zero = (0,) * (d + 1)

class Element:
    def __init__(self, V, T):
        self.V = V
        d, N = V.d, V.N
        assert sorted(T) == list(range(N)) and all(V.Q[T[x]] == V.Q[x] for x in range(N))
        inv = [0] * N
        for x, y in enumerate(T):
            inv[y] = x
        P = {0: list(range(N))}
        for j in range(1, d + 1):
            P[j] = [T[y] for y in P[j-1]]
            P[-j] = [inv[y] for y in P[1-j]]
        self.P = P
        deg, raw = [], []
        for v in range(N):
            p = {}
            for k in range(d + 1):
                z, c = P[k][v], 1 << k
                while z and z.bit_length() in p:
                    a, b = p[z.bit_length()]
                    z, c = z ^ a, c ^ b
                if not z:
                    break
                p[z.bit_length()] = z, c
            else:
                raise ArithmeticError("missing Krylov relation")
            deg.append(k)
            gram = sum(((V.B[v] >> P[j][v]) & 1) << j for j in range(1, k))
            raw.append((c, V.Q[v], gram))
        self.deg = deg

        # Refine vector colors by counting polar neighbors of each original color.
        labels = sorted(set(raw))
        ix = {k:i for i,k in enumerate(labels)}
        colors = [ix[k] for k in raw]
        masks = [0] * len(labels)
        for v, c in enumerate(colors):
            masks[c] |= 1 << v
        raw2 = [(c, tuple((V.B[v] & m).bit_count() for m in masks))
                for v,c in enumerate(colors)]
        labels2 = sorted(set(raw2))
        ix2 = {k:i for i,k in enumerate(labels2)}
        self.colors = [ix2[k] for k in raw2]
        self.masks = [0] * len(labels2)
        for v,c in enumerate(self.colors):
            self.masks[c] |= 1 << v
        self.key = (tuple(labels), tuple(labels2), tuple(m.bit_count() for m in self.masks))

        # Build a direct sum of cyclic submodules, longest available first.
        piv = V.zero
        seeds = []
        for v in sorted(range(1, N), key=lambda x:
                        (-deg[x], self.masks[self.colors[x]].bit_count(), x)):
            q = extend(piv, (P[j][v] for j in range(deg[v])))
            if q is not None:
                piv = q
                seeds.append(v)
                if sum(bool(a) for a in piv) == d:
                    break
        assert sum(deg[v] for v in seeds) == d
        self.seeds = sorted(seeds, key=lambda x: (self.masks[self.colors[x]].bit_count(), -deg[x]))

class Transport:
    """Isometries h such that h A = B h, on one shared quadratic space."""
    def __init__(self, A, B):
        assert A.V is B.V and A.key == B.key
        self.A, self.B, self.V = A, B, A.V
        self.u = A.seeds
        self.s = len(self.u)
        self.deg = [A.deg[x] for x in self.u]
        self.initial = tuple(B.masks[A.colors[x]] for x in self.u)
        self.cross = {}
        self.cache = {}
        for i,x in enumerate(self.u):
            for j,z in enumerate(self.u):
                if i != j:
                    self.cross[i,j] = [(k, (self.V.B[A.P[k][x]] >> z) & 1)
                                       for k in range(1-self.deg[j], self.deg[i])]

    def allowed(self, i, j, y):
        key = i,j,y
        if key not in self.cache:
            m = self.initial[j]
            for k, wanted in self.cross[i,j]:
                b = self.V.B[self.B.P[k][y]]
                m &= b if wanted else ~b
            self.cache[key] = m
        return self.cache[key]

    def step(self, state, i, y):
        D, Y, piv = state
        p = extend(piv, (self.B.P[j][y] for j in range(self.deg[i])))
        if p is None:
            return None
        E = list(D)
        E[i] = 0
        for j,m in enumerate(E):
            if m:
                E[j] = m & self.allowed(i,j,y)
                if not E[j]:
                    return None
        Z = list(Y)
        Z[i] = y
        return tuple(E),tuple(Z),p

    def start(self):
        return self.initial, (-1,) * self.s, self.V.zero

    def find(self, state):
        if state is None:
            return None
        D, Y, _ = state
        if not any(D):
            return Y
        i = min((j for j,m in enumerate(D) if m), key=lambda j:D[j].bit_count())
        for y in bits(D[i]):
            z = self.find(self.step(state,i,y))
            if z is not None:
                return z
        return None

    def dickson(self, Y):
        return rank(self.A.P[j][x] ^ self.B.P[j][y]
                    for i,(x,y) in enumerate(zip(self.u,Y))
                    for j in range(self.deg[i])) % 2

    def centralizer(self):
        assert self.A is self.B
        state = self.start()
        order, odd = 1, False
        for i,x in enumerate(self.u):
            length = 1
            for y in bits(state[0][i] ^ (1 << x)):
                z = self.find(self.step(state,i,y))
                if z is not None:
                    length += 1
                    odd = odd or bool(self.dickson(z))
            order *= length
            state = self.step(state,i,x)
            assert state is not None
        return order, odd

def partitions(n, top=None):
    if n == 0:
        yield ()
    else:
        for x in range(min(n, top or n), 0, -1):
            for tail in partitions(n-x, x):
                yield (x,) + tail

def run(n):
    d = n - (1 if n % 2 else 2)
    N, m = 1 << d, d//2
    lift = [v | ((v.bit_count() % 2) << (n-1)) for v in range(N)]
    V = Space(d, [(w.bit_count()//2) % 2 for w in lift])
    sign = 1 if n == 9 else -1
    assert V.Q.count(0) == (N + sign * (1 << m))//2
    G = (1 << (m*(m-1))) * ((1 << m)-sign) * prod((1 << (2*i))-1 for i in range(1,m))
    H = factorial(n)//2

    def induced(p):
        T = []
        for w in lift:
            z = sum(1 << p[i] for i in bits(w))
            if n % 2 == 0 and z & (1 << d):
                z ^= (1 << n)-1
            T.append(z & (N-1))
        return T

    tau = [1,0] + list(range(2,n))
    oddmap = induced(tau)
    assert rank([oddmap[1<<i] ^ (1<<i) for i in range(d)]) % 2 == 1
    buckets = defaultdict(list)
    for part in partitions(n):
        if (n-len(part)) % 2:
            continue
        p, a = [], 0
        for k in part:
            p.extend(a+(i+1)%k for i in range(k))
            a += k
        split = len(set(part)) == len(part) and all(k%2 for k in part)
        zS = prod(k**b * factorial(b) for k,b in Counter(part).items())
        zH = zS if split else zS//2
        for half in range(1 + int(split)):
            perm = p if not half else [tau[p[tau[i]]] for i in range(n)]
            A = Element(V, induced(perm))
            label = ".".join(map(str,part)) + (("b" if half else "a") if split else "")
            assert rank(A.P[1][1<<i] ^ (1<<i) for i in range(d)) % 2 == 0
            for rec in buckets[A.key]:
                tr = Transport(A,rec["rep"])
                y = tr.find(tr.start())
                if y is not None:
                    parity = 0 if rec["odd"] else tr.dickson(y)
                    break
            else:
                c, odd = ((2*G, True) if part[0] == 1 else Transport(A,A).centralizer())
                assert (2*G) % c == 0 and (odd or split)
                rec = dict(rep=A, odd=odd, c=c//(1+int(odd)), hits=defaultdict(list),
                           order=lcm(*part))
                buckets[A.key].append(rec)
                parity = 0
            rec["hits"][parity].append((label,zH))
    rows = []
    for group in buckets.values():
        for r in group:
            assert r["odd"] or len(r["hits"]) == 2
            for hit in r["hits"].values():
                c = r["c"]
                F = c * sum(Fraction(1,z) for _,z in hit)
                assert F.denominator == 1 and 1 <= F <= G//H
                rows.append((r["order"],c,int(F),[name for name,_ in hit]))
    delta = 1 - sum(Fraction(1,c) for _,c,_,_ in rows)
    assert sum(Fraction(f,c) for _,c,f,_ in rows) == 1
    print("n, |G|, degree, hit classes, derangements, delta, gap:",
          n,G,G//H,len(rows),delta*G,delta,delta-Fraction(89,325),flush=True)
    print("order : Omega centralizers of hit classes")
    for order in sorted({r[0] for r in rows}):
        print(order, sorted(c for o,c,_,_ in rows if o==order))
    print("nontrivial source fusions:", [h for _,_,_,h in rows if len(h)>1],flush=True)

# The mandatory missed type, independently on F_2^4 plus its dual.
def primitive15():
    def mulx(a):
        return ((a<<1) ^ (0b10011 if a&8 else 0)) & 15
    invtranspose = []
    for b in range(16):
        invtranspose.append(next(c for c in range(16) if all(
            ((mulx(1<<j)&c).bit_count()-(b>>j))%2 == 0 for j in range(4))))
    W = Space(8,[((x&15) & (x>>4)).bit_count()%2 for x in range(256)])
    T = [mulx(x&15) | (invtranspose[x>>4]<<4) for x in range(256)]
    v, orbit = 1, []
    while v not in orbit:
        orbit.append(v)
        v = T[v]
    assert len(orbit) == 15
    A = Element(W,T)
    c,odd = Transport(A,A).centralizer()
    assert (c,odd) == (15,False)
    print("primitive-15 dual pair: full centralizer, odd centralizer exists, missed mass:",
          c,odd,Fraction(2,c),flush=True)

primitive15()
run(9)
run(12)
```
