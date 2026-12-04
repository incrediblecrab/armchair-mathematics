```python
from pathlib import Path
import pickle, time
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

directory = Path("/tmp/cutlift6-9mdewuol")
with (directory/"data.pkl").open("rb") as f:
    data = pickle.load(f)
globals().update(data)

# An odd component of a spanning 2-factor forces a second odd component.
# On 22 faces, at least one of them is a simple odd cycle of length <= 11.
D = nx.Graph()
D.add_edges_from(dual)
pairs = sorted(set(dual))
y = {e:2*len(P)+1+h for h,e in enumerate(pairs)}
extra = []
for e in pairs:
    v = [bits[i][0] for i,d in enumerate(dual) if d==e]
    extra.append([-y[e],*v])
    extra.extend([y[e],-a] for a in v)
def short_odd_cycles():
    def walk(s,p):
        u = p[-1]
        if len(p)>=3 and len(p)%2 and p[1]<u and D.has_edge(u,s):
            yield p
        if len(p)<11:
            for v in D[u]:
                if v>s and v not in p:
                    yield from walk(s,p+(v,))
    for s in sorted(D):
        yield from walk(s,(s,))
cycles = sorted(short_odd_cycles(),key=lambda c:(len(c),c))
counts = Counter()
odd_cases = {}
with Solver(name="g4",bootstrap_with=face_cnf+extra) as sf, \
     Solver(name="g4",bootstrap_with=cnf+extra) as st:
    for c in cycles:
        ass = [y[tuple(sorted((a,b)))] for a,b in zip(c,c[1:]+c[:1])]
        facial = sf.solve(assumptions=ass)
        legal = facial and st.solve(assumptions=ass)
        counts[len(c),facial,legal] += 1
        if legal:
            M = set(st.get_model())
            x = tuple(sum(b in M for b in z) for z in bits)
            odd_cases[x] = c
print("short odd dual cycles (length, extends to facial 2-factor, extends hitting all 96):",
      sorted(counts.items()), "distinct legal witnesses:",len(odd_cases),flush=True)

source = r'''
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csr_matrix
from scipy.sparse.csgraph import shortest_path

def ek(u,v):
    return min(u,v),max(u,v)

class LiftLP:
    def __init__(self,P):
        self.P = P
        self.G = G = nx.Graph()
        for p in P:
            nx.add_path(G,p)
        self.n = len(G)
        assert sorted(G)==list(range(self.n))
        width,TD = nx.approximation.treewidth_min_fill_in(G)
        root = min(TD,key=lambda b:(-len(b),sorted(b)))
        tree = nx.bfs_tree(TD,root)
        self.bags = list(tree)
        idx = {b:i for i,b in enumerate(self.bags)}
        self.pa = [-1 if b==root else idx[next(tree.predecessors(b))] for b in self.bags]
        self.sep = [0 if i==0 else sum(1<<v for v in b & self.bags[self.pa[i]])
                    for i,b in enumerate(self.bags)]
        self.own = [next(i for i,b in enumerate(self.bags) if v in b) for v in range(self.n)]
        self.edgeowner = {ek(u,v):next(i for i,b in enumerate(self.bags) if u in b and v in b)
                          for u,v in G.edges}
        self.base_masks = []
        self.edges = []
        for b in self.bags:
            masks = [0]
            for v in sorted(b):
                masks += [m|(1<<v) for m in masks]
            self.base_masks.append(masks)
            self.edges.append([(e,(1<<e[0])|(1<<e[1])) for e in self.edgeowner
                               if e[0] in b and e[1] in b])
        self.width = width

    def graph(self,x):
        cut = sorted(ek(p[h],p[h+1]) for p,r in zip(self.P,x) for h in range(r))
        B = self.G.copy()
        B.remove_edges_from(cut)
        for v,(i,j) in enumerate(cut,self.n):
            nx.add_path(B,[i,v,j])
        return cut,B

    def check(self,x):
        cut,B = self.graph(x)
        cutset = set(cut)
        lab = {0:0}
        for u,v in nx.bfs_edges(self.G,0):
            lab[v] = lab[u]^int(ek(u,v) in cutset)
        assert all((lab[u]^lab[v])==int(e in cutset) for e in self.edgeowner for u,v in [e])
        n = len(B)
        r,c = [],[]
        for u,v in B.edges:
            r.extend([u,v,u+n,v+n]); c.extend([v+n,u+n,v,u])
        A = csr_matrix((np.ones(len(r)),(r,c)),shape=(2*n,2*n))
        dist = shortest_path(A,unweighted=True,indices=np.arange(n))
        g = int(min(dist[np.arange(n),np.arange(n)+n]))
        assert g>=15 and nx.check_planarity(B)[0] and not nx.number_of_selfloops(B)
        N = nx.DiGraph()
        N.add_nodes_from(("s","t"))
        for p in self.P:
            for v in (p[0],p[-1]):
                N.add_edge(v,"t",capacity=15)
        total = 0
        for i,(p,r) in enumerate(zip(self.P,x)):
            a = 15-2*(len(p)-1+r)
            if a>0:
                N.add_edge("s",("e",i),capacity=a)
                for v in (p[0],p[-1]):
                    N.add_edge(("e",i),v,capacity=100000)
                total += a
        return g,total-nx.minimum_cut_value(N,"s","t")

    def solve(self,x):
        cut,_ = self.graph(x)
        ci = {e:i for i,e in enumerate(cut,self.n)}
        nv = self.n+len(cut)
        masks,cover,offset = [],[],[0]
        for j,b in enumerate(self.bags):
            dis = [a for e,a in self.edges[j] if e not in ci]
            masks.append([m for m in self.base_masks[j] if all(m&a!=a for a in dis)])
            ov = [(v,1<<v) for v in b if self.own[v]==j]
            oe = [(ci[e],a) for e,a in self.edges[j] if e in ci and self.edgeowner[e]==j]
            cover.append([[v for v,a in ov if m&a]+[v for v,a in oe if not m&a]
                          for m in masks[-1]])
            offset.append(offset[-1]+len(masks[-1]))
        nc = offset[-1]
        er,ec,ev,ur,uc = [],[],[],[],[]
        nr = 0
        for j,mm in enumerate(masks):
            for h,vs in enumerate(cover[j]):
                ur.extend(vs); uc.extend([offset[j]+h]*len(vs))
            if j:
                i,s = self.pa[j],self.sep[j]
                keys = sorted({m&s for m in mm}|{m&s for m in masks[i]})
                rr = {v:nr+h for h,v in enumerate(keys)}
                nr += len(keys)
                for z,sgn in ((j,1),(i,-1)):
                    for h,m in enumerate(masks[z]):
                        er.append(rr[m&s]); ec.append(offset[z]+h); ev.append(sgn)
        E = coo_matrix((ev,(er,ec)),shape=(nr,nc)).tocsr()
        U = coo_matrix(([-1]*len(ur),(ur,uc)),shape=(nv,nc)).tocsr()
        obj = np.zeros(nc); obj[:offset[1]] = 1
        # These local-mass constraints are the exact primal of conditional
        # independent-set pricing: consistent bag masses glue along the tree.
        res = linprog(obj,A_ub=U,b_ub=-np.ones(nv),A_eq=E,b_eq=np.zeros(nr),
                      bounds=(0,None),method="highs-ds")
        if not res.success:
            raise RuntimeError(res.message)
        def integers(v):
            f = [Fraction(float(t)).limit_denominator(100000) for t in v]
            den = lcm(*(q.denominator for q in f))
            return [q.numerator*(den//q.denominator) for q in f]
        def price(w):
            dp = [[sum(w[v] for v in vs) for vs in row] for row in cover]
            for j in range(len(masks)-1,0,-1):
                d = {}
                s = self.sep[j]; i = self.pa[j]
                for m,val in zip(masks[j],dp[j]):
                    k = m&s
                    if k not in d or val>d[k]:
                        d[k] = val
                for h,m in enumerate(masks[i]):
                    dp[i][h] += d[m&s]
            return max(dp[0])
        unit = price([1]*nv)
        w = integers(-res.ineqlin.marginals)
        assert min(w)>=0
        W,A = sum(w),price(w)
        lower = Fraction(W,A)
        mu = integers(res.x)
        upper = None
        if min(mu)>=0:
            bal = [0]*nr
            for r,c,v in zip(er,ec,ev):
                bal[r] += v*mu[c]
            if not any(bal):
                cov = [0]*nv
                for r,c in zip(ur,uc):
                    cov[r] += mu[c]
                if min(cov)>0:
                    upper = Fraction(sum(mu[:offset[1]]),min(cov))
        assert upper is None or lower<=upper
        return unit,lower,upper,((cut,w,W,A) if 6*W>13*A else None)
'''
helper = directory/"lift_lp_v2.py"
with helper.open("w") as f:
    f.write(source)
exec(source)
engine = LiftLP(P)
todo = list(dict.fromkeys([*odd_cases,*[q[0] for q in sorted(sample,key=lambda q:(q[3],-q[2]))]]))
print("treewidth upper bound:",engine.width,"cuts queued:",len(todo),flush=True)
results = {}
start = time.monotonic()
for x in todo:
    if time.monotonic()-start>175:
        break
    g,ex = engine.check(x)
    if ex<=0:
        results[x]=(g,ex,None,None,None)
        continue
    unit,lo,hi,win = engine.solve(x)
    results[x]=(g,ex,unit,lo,hi)
    if win:
        print("STRICT CERTIFICATE: glue, chains, chain counts, cut/weights/W/A:",
              glue,P,x,win,flush=True)
        break
hist = Counter((x in odd_cases,r[2],str(r[3]),str(r[4])) for x,r in results.items())
print("exact LP results (odd witness, unit A, rational lower, rational upper):",
      sorted(hist.items()),flush=True)
with (directory/"stage2.pkl").open("wb") as f:
    pickle.dump((odd_cases,results),f)
```
