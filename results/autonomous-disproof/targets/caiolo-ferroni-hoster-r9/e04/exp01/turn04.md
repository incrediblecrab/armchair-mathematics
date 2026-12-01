```python
from itertools import combinations
from math import lcm, comb
from fractions import Fraction
from random import Random
from collections import Counter
import networkx as nx
import numpy as np
from scipy.sparse import csr_matrix

# For a rank-j flat G let b_i(G) = sum_{rk F=i} m(0,F)m(F,G).
# Fix an atom order. Let d(G) count falling upper chains whose first
# label is less than min(G). Every falling lower chain ends in min(G);
# every lower chain falling except possibly at i ends in a label >= min(G).
# Thus N=sum_G m(0,G)d(G), and A_i >= sum_G b_i(G)d(G).
# This gives an order-dependent, constructive sufficient test for the slack.
#
# For the prefix T preceding min(G), d(G) is the absolute top Mobius
# number of (M/G)|T if T spans M/G, zero otherwise. Subset expansion
# followed by inversion at the top gives
# d(G)=(-1)^(r-j) sum_{J>=G} mu(J,1) [min(J) in G].
# Average over uniform orders: replace the indicator by |G|/|J|.
# No maximal chains or permutations are needed for this exact average.

def spaces(r,k):
    for piv in combinations(range(r),k):
        free = [(i,b) for i,p in enumerate(piv) for b in range(p+1,r) if b not in piv]
        for x in range(1 << len(free)):
            rows = [1 << p for p in piv]
            for t,(i,b) in enumerate(free):
                if x >> t & 1:
                    rows[i] |= 1 << b
            a = [0]
            for v in rows:
                a += [w ^ v for w in a]
            yield sum(1 << (w-1) for w in a if w)

def mask(v):
    return sum(1 << (w-1) for w in set(v))

class Engine:
    def __init__(self,r):
        self.r = r
        self.S = [list(spaces(r,k)) for k in range(r+1)]
        self.L,self.U,self.sup = {},{},{}
        for j in range(1,r+1):
            for i in range(j):
                ind,ptr = [],[0]
                for g in self.S[j]:
                    ind.extend(a for a,f in enumerate(self.S[i]) if f & g == f)
                    ptr.append(len(ind))
                z = csr_matrix((np.ones(len(ind),dtype=np.int64),ind,ptr),
                               shape=(len(self.S[j]),len(self.S[i])))
                u = z.T.tocsr()
                self.L[i,j],self.U[i,j] = z,u
                if i in (3,4) and i <= r-2:
                    self.sup[i,j] = [u.indices[a:b].tolist() for a,b in zip(u.indptr,u.indptr[1:])]

    def run(self,E):
        r,S = self.r,self.S
        V = [np.ones(1,dtype=bool),np.array([bool(f & E) for f in S[1]])]
        for j in range(2,r+1):
            V.append((self.L[j-1,j] @ V[-1]) >= 2)
        assert V[-1][0]
        lo = [np.ones(1,dtype=np.int64)]
        hi = [None]*r + [np.ones(1,dtype=np.int64)]
        for j in range(1,r+1):
            lo.append(-V[j].astype(np.int64)*sum(self.L[i,j] @ lo[i] for i in range(j)))
        for i in reversed(range(r)):
            hi[i] = -V[i].astype(np.int64)*sum(self.U[i,j] @ hi[j] for j in range(i+1,r+1))
        N = abs(int(lo[-1][0]))
        A = {i:abs(int(lo[i] @ hi[i])) for i in range(1,r-1)}
        sizes = {k:[(f & E).bit_count() if v else 0 for f,v in zip(S[k],V[k])]
                 for k in range(3,r+1)}
        den = lcm(*(s for row in sizes.values() for s in set(row) if s))
        h = {k:[int(y)*(den//s) if s else 0 for y,s in zip(hi[k],sizes[k])]
             for k in sizes}
        ds = {}
        for j in range(3,r-1):
            d = []
            upper = [(self.sup[j,k],h[k]) for k in range(j+1,r+1)]
            for a,s in enumerate(sizes[j]):
                v = h[j][a]
                if s:
                    for idx,hh in upper:
                        v += sum(hh[t] for t in idx[a])
                d.append((-1)**(r-j)*s*v)
            assert all(0 <= z <= den*abs(int(y)) for z,y in zip(d,hi[j]))
            assert sum(abs(int(y))*z for y,z in zip(lo[j],d)) == N*den
            ds[j] = d
        out = {}
        for i in range(1,r-3):
            b = {i:abs(lo[i])}
            for j in range(i+1,r-1):
                b[j] = -V[j].astype(np.int64)*sum(self.L[k,j] @ b[k] for k in range(i,j))
                if j < i+2:
                    continue
                bj = abs(b[j]).tolist()
                B = abs(int(b[j] @ hi[j]))
                actual = A[i]*A[j]-N*B
                bound = Fraction(A[j]*sum(x*z for x,z in zip(bj,ds[j])),den)-N*B
                assert bound <= actual
                homog = all(x*A[j] == abs(int(y))*B for x,y in zip(bj,lo[j]))
                if homog:
                    assert bound == 0
                out[i,j] = (actual,bound,homog,B)
        g1 = sum(A.values())-(r-2)*N
        g2 = sum(v[3]-A[i]-A[j]+N for (i,j),v in out.items())
        D = g1**2-4*N*g2
        if D < 0:
            H = {}
            for i in reversed(range(r+1)):
                h = np.zeros((len(V[i]),r+1),dtype=np.int64)
                h[:,r-i] = (-1)**(r-i)
                for j in range(i+1,r+1):
                    d = j-i
                    c = self.U[i,j] @ H[j]
                    for s in range(d+1):
                        h[:,s:] -= (-1)**d*c[:,:r+1-s]
                H[i] = V[i][:,None]*h
            expected = [sum(a*comb(r-1-2*k,s-k) for k,a in enumerate((N,g1,g2))
                            if 0 <= s-k <= r-1-2*k) for s in range(r+1)]
            assert H[0][0].tolist() == expected
            print("CONJECTURE COUNTEREXAMPLE binary columns",[p for p in range(1,1<<r) if E>>(p-1)&1],
                  "N,A,(actual,order bound,homogeneous,B),gamma,D,H",N,A,out,(N,g1,g2),D,expected[:-1])
            raise SystemExit
        return N,A,out,(N,g1,g2),D

rng = Random(1342406)
atlas = nx.graph_atlas_g()
for r in (5,6):
    eng = Engine(r)
    pts = set(range(1,1 << r))
    basis = {1 << a for a in range(r)}
    fam = {"graphic":set(),"asymmetric":set(),"random":set()}
    for G in atlas:
        if len(G) == r+1 and nx.is_connected(G):
            fam["graphic"].add(mask([((1<<a)^(1<<b)) & ((1<<r)-1) for a,b in G.edges()]))
    for k in range(2,r):
        core = set(range(1,1<<k))
        for _ in range(80):
            x = rng.choice([0,1,2,len(core)//2,len(core)])
            inside = set(rng.sample(sorted(core),min(x,len(core))))
            rest = sorted(pts-core-basis)
            y = rng.choice([0,1,2,3,len(rest)//2,len(rest)-2,len(rest)])
            outside = set(rng.sample(rest,max(0,y)))
            fam["asymmetric"].add(mask(basis | inside | outside))
    pool = sorted(pts-basis)
    for _ in range(150):
        fam["random"].add(mask(basis | set(rng.sample(pool,rng.randrange(len(pool)+1)))))
    for name,examples in fam.items():
        stats,worst,best,negative = Counter(),{},{},[]
        for E in sorted(examples):
            N,A,out,g,D = eng.run(E)
            for p,(s,b,h,B) in out.items():
                key = "homogeneous" if h else ("average certifies" if b >= 0 else "average insufficient")
                stats[p,key] += 1
                if s < 0:
                    negative.append((E,p,s,g,D))
                if not h and s > 0:
                    entry = (b/s,E,s,b,N,A,B,g,D)
                    if p not in worst or entry[:2] < worst[p][:2]:
                        worst[p] = entry
                    if p not in best or entry[:2] > best[p][:2]:
                        best[p] = entry
        print("rank/family/count",r,name,len(examples),"order certificate categories",sorted(stats.items()),
              "negative actual slacks",len(negative),negative[:1],flush=True)
        for p in sorted(worst):
            w = worst[p]
            print("pair",p,"heterogeneous range of order bound / actual slack",w[0],best[p][0],
                  "worst columns",[v for v in sorted(pts) if w[1]>>(v-1)&1],
                  "actual,bound,N,A,B,gamma,D",w[2:],flush=True)
```
