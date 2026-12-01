```python
from math import comb, prod, gcd
from functools import reduce
from time import monotonic

start = monotonic()

def clique_rows(s, u):
    # R[a,k]: partition selected vertices into k free blocks;
    # every unselected vertex has u assignment choices.
    R = [[1]]
    for a in range(1, s + 1):
        v = R[-1] + [0]
        R.append([(k + u)*v[k] + (v[k-1] if k else 0)
                  for k in range(a + 1)])
    rows = {}
    for a in range(s + 1):
        rows[a, 0] = [(k, 0, R[a][k]) for k in range(a) if R[a][k]]
        if a >= 2:
            row = []
            for k in range(a):
                # An exact block {1,2} is disconnected. If both endpoints
                # survive as singleton blocks, the quotient still lacks 12.
                bad = R[a-2][k-1] if 1 <= k <= a-1 else 0
                miss = R[a-2][k-2] if k >= 2 else 0
                full = R[a][k] - bad - miss
                if full:
                    row.append((k, 0, full))
                if miss:
                    row.append((k, 1, miss))
            rows[a, 1] = row
    return rows

class Star:
    def __init__(self, s, b, maxgain):
        self.s, self.b = s, b
        n = s + b
        atoms = 1 + n*(1 + maxgain) + comb(s, 2)
        self.bytes = ((n+1)*(atoms.bit_length()+2) + 32 + 7)//8
        self.W = 8*self.bytes
        self.half = 1 << (self.W-1)
        self.offset = []
        z = 0
        for r in range(n+2):
            z = (z << self.W) + self.half
            self.offset.append(z)
        self.keys = list(clique_rows(s, 0))
        Z, self.LZ = self.solve(1, 1, 0, None, True)
        J = clique_rows(s, 0)
        negJZ = {}
        for key in self.keys:
            negJZ[key] = [-Z[key][l] - sum(c*Z[k,m][l] for k,m,c in J[key])
                          for l in range(b+1)]
        self.diff, _ = self.solve(0, 0, 1, negJZ, False)

    def digits(self, v, r):
        h, size = self.half, self.bytes
        raw = (v + self.offset[r]).to_bytes((r+1)*size, 'little')
        return [int.from_bytes(raw[i:i+size], 'little')-h
                for i in range(0, len(raw), size)]

    def reflect(self, A, r):
        # P=(-1)^r H*. Prop. 4.6-4.7 give
        # (1-x)P = x^r A(1/x)-A(x), A=sum_{F>0} P_{M/F}.
        v = self.digits(A, r)
        first = []
        c = 0
        for i in range((r+1)//2):
            c += v[r-i] - v[i]
            first.append(c)
        coeff = first + (first[-2::-1] if r % 2 else first[::-1])
        out = 0
        for c in reversed(coeff):
            out = (out << self.W) + c
        return out

    def solve(self, u, w, extra, force, keep_zeta):
        C = clique_rows(self.s, u)
        D = [[(l, comb(b,l)*w**(b-l)) for l in range(b)] if w else []
             for b in range(self.b+1)]
        vals, wide, zeta = {}, {}, {}
        for key in self.keys:
            a, missing = key
            sources = [(wide[k,m], c) for k,m,c in C[key]]
            row, dw, zw = [], [], []
            for b in range(self.b+1):
                r = a+b+extra
                within = sum(c*row[l] for l,c in D[b])
                off = within + sum(c*v[b] for v,c in sources)
                A = off + (force[key][b] if force is not None else 0)
                val = self.reflect(A, r) if r else 1
                row.append(val)
                dw.append(within + val)
                if keep_zeta:
                    zw.append(off + val)
            vals[key], wide[key] = row, dw
            if keep_zeta:
                zeta[key] = zw
        return vals, zeta

    def polynomial(self, p, q):
        # T: v=0 is an available hyperplane. N: it is not.
        # T -> T via K, T -> Z via L. N -> N via J,
        # N -> T via K-J, N -> Z via L-J. Hence N-T is gain-independent.
        T, _ = self.solve(p+1, q+1, 1, self.LZ, False)
        key = (self.s, 1)
        n = self.s+self.b
        P = T[key][self.b] + self.diff[key][self.b]
        h = self.digits((-1)**(n+1)*P, n)
        assert h == h[::-1] and min(h) > 0
        def mucl(u):
            return prod(range(u,u+self.s))-prod(range(u,u+self.s-1))
        assert h[0] == mucl(p+1)*(q+1)**self.b - mucl(1)
        return h

def gamma(h):
    d = len(h)-1
    g = []
    for k in range(d//2+1):
        g.append(h[k]-sum(c*comb(d-2*i,k-i) for i,c in enumerate(g)))
    return g

def primitive(f):
    while f and not f[-1]:
        f.pop()
    if not f:
        return []
    d = reduce(gcd, f, 0)
    return [v//d for v in f]

def sturm(f):
    f = primitive(f[:])
    seq = [f, primitive([i*f[i] for i in range(1,len(f))])]
    while seq[-1]:
        a, b = seq[-2][:]
        if b[-1] < 0:
            b = [-x for x in b]
        a = a[:]
        while len(a) >= len(b):
            shift = len(a)-len(b)
            lead = a[-1]
            a = [b[-1]*x for x in a]
            for i, x in enumerate(b):
                a[shift+i] -= lead*x
            a = primitive(a)
        seq.append([-x for x in a])
    seq.pop()
    def variations(vals):
        s = [x>0 for x in vals if x]
        return sum(x!=y for x,y in zip(s,s[1:]))
    vminus = variations([p[-1]*(-1)**(len(p)-1) for p in seq])
    vzero = variations([p[0] for p in seq])
    return len(f)-len(seq[-1]), vminus, vzero

def bracket(h):
    # All evaluations use integer arithmetic. Palindromicity doubles
    # every certified root in (-1,0); odd degree supplies -1.
    d = len(h)-1
    want = d//2
    for bits in (4, 7):
        den0 = 1 << bits
        prev, count, first, last = None, 0, None, None
        for j in range(160):
            sh = j+bits+1
            for m in range(2*den0,den0,-1):
                if j == 0 and m == 2*den0 and d%2:
                    continue
                v, shift = h[-1], 0
                for c in reversed(h[:-1]):
                    shift += sh
                    v = -m*v + (c << shift)
                pt = (m,sh)
                if v == 0:
                    count += 1
                    first = first or (pt,pt)
                    last = (pt,pt)
                    prev = None
                else:
                    if prev and (v>0) != prev[0]:
                        count += 1
                        first = first or (prev[1],pt)
                        last = (prev[1],pt)
                    prev = (v>0,pt)
                if count == want:
                    return count, first, last
            if h[0] << j > sum(h[1:]):
                break
    return count, first, last

def test(E, p, q, small=False):
    h = E.polynomial(p,q)
    c, near1, near0 = bracket(h)
    d = len(h)-1
    print("s,b,p,q", (E.s,E.b,p,q), "degree", d, "pairs", c,
          "near-1,near-0 dyadic brackets (m,k means -m/2^k)", near1,near0,
          "seconds", round(monotonic()-start,1), flush=True)
    if small:
        print("small H ascending", h, "gamma", gamma(h), flush=True)
    if c < d//2:
        g = gamma(h)
        sqdeg, vm, vz = sturm(g)
        print("gamma squarefree degree,V(-inf),V(0)", sqdeg, vm, vz, flush=True)
        if vm-vz != sqdeg:
            print("CANDIDATE H ascending",h,"gamma",g,flush=True)
            return True
    return False

def run():
    test(Star(3,2,6),2,6,True)
    engines = {}
    seen = set()
    for t in (2,4,16,64,1,8,3,32):
        for s in (3,36,72):
            if s not in engines:
                engines[s] = Star(s,73-s,4096)
            for pq in ((t,2),(2,t),(t,t*t)):
                if (s,pq) in seen:
                    continue
                if monotonic()-start > 255:
                    print("time budget reached after",len(seen),"rank-74 cases",flush=True)
                    return
                seen.add((s,pq))
                if test(engines[s],*pq):
                    return
run()
```
