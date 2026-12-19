```python
from collections import Counter
from itertools import combinations
from math import gcd
import networkx as nx
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow, breadth_first_order

# Exclude both trivial zero-score solutions: I empty (odd principal family)
# and C empty (no second rule). Compute the exact best genuinely mixed lift.
# Nonempty I with nonempty C extends strictly to a maximal template: take
# one member of C, then extend. Conversely, every nonempty proper subset
# of a maximal template has C nonempty.
def rot(x,t,m):
    return ((x<<t)|(x>>(m-t))) & ((1<<m)-1)

def mask(xs):
    return sum(1<<int(x) for x in xs)

class Base:
    def __init__(self,m,B):
        self.m,self.B = m,B
        self.r = (1<<B.bit_count())-1
        self.top = U = (1<<m)-1
        self.profile = p = [0]*(U+1)
        for t in range(m):
            A = rot(B,t,m)
            free = U^A
            v = free
            while True:
                p[A|v] |= 1<<t
                if not v:
                    break
                v = (v-1)&free
        self.w = Counter(p)
        assert self.w[U]==1

    def templates(self):
        G = nx.Graph()
        P = sorted(self.w.keys()-{0})
        G.add_nodes_from(P)
        G.add_edges_from((a,b) for a,b in combinations(P,2) if a&b)
        return nx.find_cliques(G)

    def mixed(self,L,floor=None):
        w,r,U = self.w,self.r,self.top
        L = sorted(set(L))
        assert U in L and all(a&b for i,a in enumerate(L) for b in L[i:])
        R = sorted(q for q in w if q and any(not (p&q) for p in L))
        weight = sum(w[p] for p in L)
        if weight<2 or (floor is not None and r*(weight-1)-w[0]<=floor):
            return None
        # If the only omitted word is the top, that's one explicit option.
        # Otherwise include the top: it contributes profit r and forces only
        # zero-profile neighbors, already forced by ANY nonempty I.
        fullN = w[0]+sum(w[q] for q in R)
        best = r*(weight-1)-fullN
        witness = {p:w[p] for p in L if p!=U}
        nr = 1+len(L)
        sink = nr+len(R)
        rows,cols,caps = [],[],[]
        def edge(i,j,v):
            rows.append(i); cols.append(j); caps.append(v)
        for i,p in enumerate(L,1):
            edge(0,i,r*w[p])
            for j,q in enumerate(R,nr):
                if not (p&q):
                    edge(i,j,r*weight+1)
        for j,q in enumerate(R,nr):
            edge(j,sink,w[q])
        G = coo_matrix((np.array(caps,dtype=np.int64),(rows,cols)),
                       shape=(sink+1,sink+1)).tocsr()
        for i,p in enumerate(L,1):
            if p==U:
                continue
            # Hold out ONE word, not the whole profile class. For each
            # selected profile the optimum takes every available copy.
            G[0,i] -= r
            flow = maximum_flow(G,0,sink)
            score = r*(weight-1)-int(flow.flow_value)-w[0]
            if score>best:
                residual = G-flow.flow
                residual.eliminate_zeros()
                reach = set(breadth_first_order(residual,0,return_predecessors=False))
                witness = {v:w[v]-int(v==p) for j,v in enumerate(L,1)
                           if j in reach and w[v]>int(v==p)}
                best = score
            G[0,i] += r
        ni = sum(witness.values())
        nn = sum(v for q,v in w.items() if any(not (q&p) for p in witness))
        nc = U+1-ni-nn
        assert ni>0 and nc>0 and best==r*ni-nn
        return best,(ni,nn,nc),witness

    def literal(self,result):
        score,(ni,nn,nc),counts = result
        m,B,U = self.m,self.B,self.top
        states = np.arange(U+1,dtype=np.int64)
        hit = np.zeros(U+1,dtype=bool)
        profile = np.zeros(U+1,dtype=np.int64)
        for t in range(m):
            A = mask((x+t)%m for x in range(m) if B>>x&1)
            contains = (states&A)==A
            hit |= contains
            profile += contains.astype(np.int64)<<t
        inside = np.zeros(U+1,dtype=bool)
        for p,k in counts.items():
            inside[np.flatnonzero(profile==p)[:k]] = True
        good = np.ones(U+1,dtype=bool)
        # One word per selected profile has exactly the same incompatibilities
        # as every other word with that profile; use literal intersections.
        for p in counts:
            x = int(np.flatnonzero((profile==p)&inside)[0])
            good &= hit[states&x]
        assert good[inside].all()
        C = good & ~inside
        assert (ni,nn,nc)==(int(inside.sum()),int((~good).sum()),int(C.sum()))
        pats = Counter(map(int,states[C]&B))
        assert sum(pats.values())==nc
        # Slice the doubled family at odd = even XOR z. Within each slice
        # agreement on a B-translate in either part implies base agreement.
        slice_hist = Counter(ni+pats[B^(int(z)&B)] for z in states)
        doubled = sum(k*v for k,v in slice_hist.items())
        principal = 1 << (2*m-B.bit_count())
        assert doubled == principal + (1 << (m-B.bit_count()))*score
        print("literal mixed witness: m,B,score,(I,N,C),doubled,principal,"
              "slice-size histogram",m,B,score,(ni,nn,nc),doubled,principal,
              dict(sorted(slice_hist.items())),flush=True)
        if score>0:
            print("WIN: take the first k words in numeric mask order of each "
                  "profile p, (p,k) =",sorted(counts.items()),flush=True)
            raise SystemExit

for m,B,pred in [
    (7,116,lambda s:s.bit_count()>=6),
    (14,277,lambda s:(s&mask(range(0,14,2))).bit_count()>=6),
    (18,37451,lambda s:(s&mask(range(0,18,3)))==mask(range(0,18,3))
                       and (s&mask([1,4,7,10,13])).bit_count()>=3)
]:
    obj = Base(m,B)
    for name,predicate in [("principal",lambda x:(x&B)==B),("nonprincipal",pred)]:
        L = {obj.profile[s] for s in range(1<<m) if predicate(s)}
        result = obj.mixed(L)
        print("specified template",name,flush=True)
        obj.literal(result)

for m in range(6,11):
    full = (1<<m)-1
    units = [a for a in range(1,m) if gcd(a,m)==1]
    seen, hist = set(),Counter()
    nearest = None
    for d in range(2,min(4,m-4)+1):
        for pts in combinations(range(m),d):
            D = mask(pts)
            if D in seen:
                continue
            orbit = {rot(mask(a*x%m for x in pts),t,m) for a in units for t in range(m)}
            seen.update(orbit)
            obj = Base(m,full^D)
            best = None
            for L in obj.templates():
                res = obj.mixed(L,best[0] if best else None)
                if res is not None and (best is None or res[0]>best[0]):
                    best = res
            assert best is not None
            hist[d,best[0]] += len(orbit)
            if nearest is None or best[0]>nearest[0][0]:
                nearest = best,obj
            if best[0]>0:
                obj.literal(best)
    print("exhaustive m, labelled counts by (d,best genuinely mixed score)",
          m,dict(sorted(hist.items())),flush=True)
    nearest[1].literal(nearest[0])
```
