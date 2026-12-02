```python
from math import comb, prod
from random import Random
from time import monotonic
from collections import Counter
import sympy as sp

t = sp.Symbol("t")
start = monotonic()

def graph(n, kind):
    if kind == "prism":
        a = n // 2
        E = [(s+i, s+(i+1)%a) for s in (0,a) for i in range(a)]
        E += [(i,a+i) for i in range(a)]
    else:
        E = [(i,(i+1)%n) for i in range(n)]
        E += [(0,2),(1,n//2),(2,n-2),(0,n//2+1)]
    return sorted({tuple(sorted(e)) for e in E})

class Engine:
    def __init__(self, n, E):
        self.n, self.E = n, E
        N = 1 << n
        adj = [0]*n
        edge_id = {}
        for i,(a,b) in enumerate(E):
            adj[a] |= 1 << b
            adj[b] |= 1 << a
            edge_id[a,b] = edge_id[b,a] = i
        size = self.size = [u.bit_count() for u in range(N)]
        cc = [0]*N
        rules = self.rules = [None]*N
        for u in range(1,N):
            root = u & -u
            v = root.bit_length()-1
            if u == root:
                cc[u] = 1
                rules[u] = (0,)
                continue
            c, frontier = root, root
            while frontier:
                z = frontier & -frontier
                new = adj[z.bit_length()-1] & u & ~c
                c |= new
                frontier = (frontier^z) | new
            if c != u:
                cc[u] = 1+cc[u^c]
                rules[u] = (1,c,u^c)
                continue
            cc[u] = 1
            q = u
            while q:
                z = q & -q
                w = z.bit_length()-1
                nb = adj[w] & u
                if nb.bit_count() == 1:
                    rules[u] = (2,u^z,edge_id[w,nb.bit_length()-1])
                    break
                q ^= z
            if rules[u] is not None:
                continue
            # A tree splits uniquely at the first edge from root towards pivot.
            rest = u^root
            pivot = rest & -rest
            tree_splits, forest_splits = [], []
            b = rest
            while b:
                a = u^b
                if cc[a] == 1:
                    forest_splits.append((a,b))
                    if b & pivot and cc[b] == 1 and adj[v] & b:
                        ns = adj[v] & b
                        ids = []
                        while ns:
                            z = ns & -ns
                            ids.append(edge_id[v,z.bit_length()-1])
                            ns ^= z
                        tree_splits.append((a,b,tuple(ids)))
                b = (b-1) & rest
            rules[u] = (3,tree_splits,forest_splits)
        self.maxforest = [size[u]-cc[u] for u in range(N)]
        self.choose = [[comb(k,j) for j in range(k+1)] for k in range(n+1)]

    def data(self, m):
        N, size, mf = 1 << self.n, self.size, self.maxforest
        # Exact Kronecker encoding of the forest polynomial in y.
        b = prod(1+x for x in m).bit_length()
        mask = (1 << b)-1
        trees, forests = [0]*N, [1]*N
        valid = [True]*N
        for u in range(1,N):
            rule = self.rules[u]
            if rule[0] == 0:
                trees[u], valid[u] = 1, False
            elif rule[0] == 1:
                _,a,c = rule
                forests[u] = forests[a]*forests[c]
                valid[u] = valid[a] and valid[c]
            elif rule[0] == 2:
                _,a,i = rule
                trees[u] = m[i]*trees[a]
                forests[u] = (1+(m[i] << b))*forests[a]
                valid[u] = valid[a] or m[i] >= 2
            else:
                _,ts,fs = rule
                trees[u] = sum(trees[a]*trees[c]*sum(m[i] for i in ids)
                               for a,c,ids in ts)
                forests[u] = (trees[u] << (b*(size[u]-1))) + sum(
                    (trees[a]*forests[c]) << (b*(size[a]-1)) for a,c in fs)
        f = [tuple((val >> (b*i)) & mask for i in range(mf[u]+1))
             for u,val in enumerate(forests)]
        return valid,f

    def gamma(self, m, data=None, flags=False):
        n, size = self.n, self.size
        top = (1 << n)-1
        valid, f = self.data(m) if data is None else data
        assert valid[top]
        # At most (#edges)^n maximal flags, by their ordered cover labels.
        # Every flag of prescribed ranks extends to a maximal flag.
        bits = (sum(m)**n).bit_length()+1
        T = 1 << bits
        p = [1,1]
        for i in range(2,n+1):
            p.append(p[-1]-T*p[-2])
        aug = [0]+[(-1)**(i+1)*p[i] for i in range(1,n+1)]
        dual = [0]+[(-1)**(i+1)*p[i-1] for i in range(1,n+1)]
        A = [None]*(top+1)
        for u in range(top+1):
            if not valid[u]:
                continue
            a = size[u]
            K = self.maxforest[top^u]
            hist = [[0]*(a+1) for _ in range(K+1)]
            if u:
                w = (u-1)&u
                while True:
                    if valid[w]:
                        D = u^w
                        d = size[D]
                        aw = A[w]
                        for j,row in enumerate(hist):
                            for e,c in enumerate(f[D]):
                                row[d-e] += c*aw[e+j]
                    if not w:
                        break
                    w = (w-1)&u
            out = []
            gap = dual if u == top else aug
            for k in range(K+1):
                r = a+k
                if r == 0:
                    out.append(1)
                    continue
                val = 0
                for j,weight in enumerate(self.choose[k]):
                    delta = k-j
                    row = hist[j]
                    if flags:
                        subtotal = sum(row) + (out[j] if delta else 0)
                    else:
                        subtotal = sum(row[s]*gap[s+delta] for s in range(1,a+1))
                        if delta:
                            subtotal += out[j]*gap[delta]
                    val += weight*subtotal
                if flags and u != top:
                    val <<= bits*(1 << (r-1))
                out.append(val)
            A[u] = out
        packed = A[top][0]
        if not flags:
            d = (n-1)//2
            g = tuple((packed >> (bits*i)) & (T-1) for i in range(d+1))
            assert packed == sum(c << (bits*i) for i,c in enumerate(g))
            return g
        # Digits are the flag f-vector. Boolean inversion gives the flag h-vector.
        allr = (1 << (n-1))-1
        beta = [(packed >> (bits*i)) & (T-1) for i in range(allr+1)]
        assert beta[0] == 1
        maxflags = beta[-1]
        for j in range(n-1):
            bit = 1 << j
            for s in range(allr+1):
                if s & bit:
                    beta[s] -= beta[s^bit]
        assert min(beta) >= 0 and sum(beta) == maxflags
        g = [0]*((n-1)//2+1)
        for s in range(1 << (n-2)):
            if not (s & (s << 1)):
                g[s.bit_count()] += beta[allr^s]
        return tuple(g), maxflags

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    Q = P.sqf_part()
    assert Q.eval(0) != 0
    seq = Q.sturm()
    def variations(xs):
        signs = [1 if x > 0 else -1 for x in xs if x]
        return sum(a != b for a,b in zip(signs,signs[1:]))
    vminus = variations([(-1)**s.degree()*s.LC() for s in seq])
    vzero = variations([s.eval(0) for s in seq])
    return int(Q.degree()),vminus,vzero

jobs = [(9,"chord"),(10,"prism"),(11,"chord"),(12,"prism"),
        (13,"chord"),(14,"prism"),(10,"chord"),(12,"chord"),(14,"chord")]
engines, counts, seen = {}, Counter(), set()
rng = Random(73031)
bad = None
for mode in range(15):
    for n,kind in jobs:
        if monotonic()-start > 235:
            break
        E = graph(n,kind)
        if (n,kind) not in engines:
            engines[n,kind] = Engine(n,E)
        eng = engines[n,kind]
        if mode == 0:
            m = [rng.choice((1,2)) for _ in E]
        elif mode == 1:
            m = [rng.choice((1,1,2,3,11,101)) for _ in E]
        elif mode == 2:
            m = [1]*len(E)
        elif mode == 3:
            m = [2]*len(E)
        elif mode % 3 == 1:
            m = [rng.choice((1,2)) for _ in E]
            v = rng.randrange(n)
            for i,e in enumerate(E):
                if v in e:
                    m[i] = rng.choice((3,19,257,65537))
        elif mode % 3 == 2:
            m = [rng.choice((1,1,1,2,2,7,103,10**6+3)) for _ in E]
        else:
            m = [rng.choice((1,2,2,3)) for _ in E]
            for i in rng.sample(range(len(E)),3):
                m[i] = rng.choice((10**2,10**4,10**8))
        data = eng.data(m)
        g = eng.gamma(m,data)
        d,vm,vz = sturm(g)
        counts[n,kind,d,vm,vz] += 1
        seen.add((n,g))
        if mode == 0:
            print("sample",n,kind,"m",m,"G",g,"sqf,V-,V0",(d,vm,vz),
                  "seconds",round(monotonic()-start,2),flush=True)
            if n <= 10:
                g2,fmax = eng.gamma(m,data,flags=True)
                assert g == g2
                print("flag check",n,kind,"maximal flags",fmax,flush=True)
        if d != vm-vz:
            bad = (n,E,m,g,d,vm,vz)
            break
    if bad or monotonic()-start > 235:
        break
print("counts (n,graph,sqf degree,V(-inf),V(0))",sorted(counts.items()))
print("distinct (rank,G)",len(seen),"deficit",bad,"seconds",round(monotonic()-start,2))
```
