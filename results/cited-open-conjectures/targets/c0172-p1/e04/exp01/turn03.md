```python
from itertools import combinations, product
from collections import Counter, defaultdict
from random import Random
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

F0 = [(2,3,4),(1,4,7),(7,10,0),(0,1,7),(9,11,8),(11,9,10),
      (2,4,12),(4,1,12),(11,13,8),(13,11,10),(1,2,14),(12,1,14),
      (2,12,15),(12,14,15),(14,2,15),(16,7,8),(7,16,10),(7,17,6),
      (17,7,4),(17,18,6),(18,5,6),(5,18,4),(18,17,4),(13,19,8),
      (19,16,8),(16,19,10),(19,13,10)]
B = tuple(range(11))
n = 20

def edge(u,v):
    return (u,v) if u<v else (v,u)

def mask(xs):
    return sum(1<<x for x in set(xs))

def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

def incidence(F):
    d = defaultdict(list)
    for i,t in enumerate(F):
        for a,b in combinations(t,2):
            d[edge(a,b)].append(i)
    return d

def quads(F):
    H = []
    for (a,b),ids in sorted(incidence(F).items()):
        if len(ids)!=2:
            continue
        i,j = ids
        if F[i][(F[i].index(a)+1)%3]!=b:
            i,j = j,i
        x, = set(F[j])-{a,b}
        y, = set(F[i])-{a,b}
        H.append(((a,x,b,y),mask(ids)))
    return H

def variants():
    yield None,F0
    d = incidence(F0)
    for (a,x,b,y),ff in quads(F0):
        if edge(x,y) in d:
            continue
        F = [t for i,t in enumerate(F0) if not ff>>i&1]+[(a,x,y),(x,b,y)]
        G = nx.Graph()
        G.add_edges_from(incidence(F))
        if nx.is_chordal(G):
            continue
        it = nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter()
        next(it)
        if next(it,None) is None:
            yield (a,b),F

class SAT:
    def __init__(self):
        self.s = Minisat22()
        self.n = 0
    def var(self):
        self.n += 1
        return self.n
    def add(self,*lits):
        self.s.add_clause(list(lits))
    def solve(self,lits):
        return self.s.solve(assumptions=lits)

class FlipCertificate(SAT):
    # The quadrilaterals stay empty. A certificate works for BOTH pole
    # orientations and BOTH parities independently in each quadrilateral.
    def __init__(self,F,L,R,N):
        super().__init__()
        inc = incidence(F)
        removed = {edge(r[0],r[2]) for r,_ in (L,R)}
        absent = L[1]|R[1]
        self.flips = {}
        self.chords = {}
        inside = [[] for _ in F]
        made = defaultdict(list)
        for (a,b),ii in inc.items():
            if len(ii)!=2 or any(absent>>i&1 for i in ii):
                continue
            x,y = [next(iter(set(F[i])-{a,b})) for i in ii]
            z = self.var()
            self.flips[a,b] = z
            made[edge(x,y)].append(z)
            for i in ii:
                inside[i].append(z)
        self.guard = [self.var() for t in F]
        for i,row in enumerate(inside):
            for a,b in combinations(row,2):
                self.add(-a,-b)
            for a in row:
                self.add(-self.guard[i],-a)
        self.nooutside = self.var()
        for i,j in combinations(range(len(B)),2):
            if j-i in (1,len(B)-1):
                continue
            e = edge(B[i],B[j])
            z = self.var()
            self.chords[e] = z
            made[e].append(z)
            self.add(-self.nooutside,-z)
        for a,b,c,d in combinations(B,4):
            self.add(-self.chords[a,c],-self.chords[b,d])
        # Each witness edge must actually remain or be created. The negative
        # flip literal also handles a removed edge reintroduced elsewhere.
        self.U = [self.var() for v in N]
        for v,ns in enumerate(N):
            choices = []
            for W in combinations(sorted(ns),min(3,len(ns))):
                req = []
                for e in combinations(W,2):
                    if e in inc and e not in removed and e not in self.flips:
                        continue
                    providers = list(made[e])
                    if e in self.flips:
                        providers.append(-self.flips[e])
                    if not providers:
                        break
                    req.append(providers)
                else:
                    z = self.var()
                    choices.append(z)
                    for row in req:
                        self.add(-z,*row)
            self.add(-self.U[v],*choices)
    def assumptions(self,g,u):
        return [self.guard[i] for i in bits(g)]+[self.U[v] for v in bits(u)]
    def verify(self,F,L,R,N,G,U):
        model = set(self.s.get_model())
        flips = [e for e,z in self.flips.items() if z in model]
        chords = [e for e,z in self.chords.items() if z in model]
        inc = incidence(F)
        used = set()
        E = set(inc)-{edge(r[0],r[2]) for r,_ in (L,R)}-set(flips)
        for e in flips:
            ids = inc[e]
            assert len(ids)==2 and not used.intersection(ids)
            assert all(not ((L[1]|R[1]|G)>>i&1) for i in ids)
            used.update(ids)
            E.add(edge(*(next(iter(set(F[i])-set(e))) for i in ids)))
        assert all(not (a<c<b<d or c<a<d<b) for (a,b),(c,d) in combinations(chords,2))
        E.update(chords)
        for v in bits(U):
            assert any(all(edge(a,b) in E for a,b in combinations(W,2))
                       for W in combinations(N[v],min(3,len(N[v]))))
        for r,_ in (L,R):
            assert all(edge(a,b) in E for a,b in zip(r,r[1:]+r[:1]))
        assert all(all(edge(a,b) in E for a,b in combinations(F[i],2)) for i in bits(G))
        return flips,chords

words = ((0,1,0,1),(0,1,0,2),(0,1,2,1),(0,1,2,3))
par = ((0,1,2),(0,1,3),(0,2,3))
rect = [(i,j,mask(4*a+b for a in X for b in Y))
        for i,X in enumerate(par) for j,Y in enumerate(par)]
def names(s):
    return ['ABCD'[p//4]+'ABCD'[p%4] for p in bits(s)]

class Colors(SAT):
    def __init__(self,F,L,R,N):
        super().__init__()
        X = [[self.var() for _ in range(4)] for v in N]
        for row in X:
            self.add(*row)
            for a,b in combinations(row,2):
                self.add(-a,-b)
        self.g = [self.var() for t in F]
        self.u = [self.var() for v in N]
        for g,t in zip(self.g,F):
            for a,b in combinations(t,2):
                for i in range(4):
                    self.add(-g,-X[a][i],-X[b][i])
        for z,ns in zip(self.u,N):
            for bad in combinations(range(4),min(3,len(ns))-1):
                self.add(-z,*(X[v][i] for v in ns for i in range(4) if i not in bad))
        a,x,b,y = R[0]
        for v in (a,b):
            for w in (x,y):
                for i in range(4):
                    self.add(-X[v][i],-X[w][i])
        def eq(v,w):
            z = self.var()
            for a,b in zip(X[v],X[w]):
                self.add(-a,-b,z)
                self.add(-z,-a,b)
            return z
        p,q = eq(a,b),eq(x,y)
        self.T = [[X[v][c] for v,c in zip(L[0],words[i])]+
                  [p if j<2 else -p, q if j%2==0 else -q]
                  for i,j in product(range(4),repeat=2)]
        self.X = X
    def assumptions(self,G,U):
        return [self.g[i] for i in bits(G)]+[self.u[i] for i in bits(U)]
    def support(self,G,U,limit=65535):
        ass = self.assumptions(G,U)
        return mask(i for i in bits(limit) if self.solve(ass+self.T[i]))
    def witness(self,G,U,t,N):
        assert self.solve(self.assumptions(G,U)+self.T[t])
        m = set(self.s.get_model())
        c = [next(i for i,z in enumerate(row) if z in m) for row in self.X]
        stars = [mask(c[a] for a in N[v]) for v in bits(U)]
        assert all(z.bit_count()>=min(3,len(N[v])) for v,z in zip(bits(U),stars))
        return ''.join(map(str,c)),stars

def connected(U,nm):
    frontier = U & -U
    seen = frontier
    while frontier:
        adj = 0
        for v in bits(frontier):
            adj |= nm[v]
        frontier = adj & U & ~seen
        seen |= frontier
    return seen==U

def profiles(F,L,R,N):
    fm,nm = list(map(mask,F)),list(map(mask,N))
    avail = [i for i in range(len(F)) if not (L[1]|R[1])>>i&1]
    dp = {mask(L[0]+R[0]):1}
    for i in avail:
        ds = dp.copy()
        for m,w in dp.items():
            z = m|fm[i]
            if z.bit_count()<=n-8:
                ds[z] = ds.get(z,0)+w
        dp = ds
    for m,w in dp.items():
        U = (1<<n)-1-m
        if not connected(U,nm):
            continue
        if min(sum(bool(nm[v]&U) for v in r) for r in (L[0],R[0]))<2:
            continue
        yield U,mask(i for i in avail if not fm[i]&U),w

start = monotonic()
tot,stages,counts,byshare = Counter(),Counter(),Counter(),defaultdict(Counter)
best = example = None
finished = []
for k,(mutation,F) in enumerate(variants()):
    N = [set() for _ in range(n)]
    for a,b in incidence(F):
        N[a].add(b); N[b].add(a)
    h = quads(F)
    groups = defaultdict(list)
    for L,R in combinations(h,2):
        if not L[1]&R[1]:
            groups[len(set(L[0])&set(R[0]))].append((L,R))
    rng = Random(270319+k)
    picks = []
    for num in sorted(groups):
        rng.shuffle(groups[num])
        picks.extend((num,L,R) for L,R in groups[num][:12])
    # Include the original near-miss whenever its rims still exist.
    special = [next((t for t in h if set(t[0])==set(r)),None)
               for r in ((13,10,19,8),(8,19,10,16))]
    if all(special) and special[0][1]&special[1][1]==0:
        item = (len(set(special[0][0])&set(special[1][0])),*special)
        if item not in picks and (item[0],item[2],item[1]) not in picks:
            picks.insert(0,item)
    for share,L,R in picks:
        if monotonic()>start+210:
            break
        ps = list(profiles(F,L,R,N))
        tot['geometry_pairs'] += 1
        if not ps:
            continue
        tot['nonempty_pairs'] += 1
        cert = FlipCertificate(F,L,R,N)
        colors = None
        for U,G,w in ps:
            args = cert.assumptions(G,U)
            if cert.solve(args+[cert.nooutside]):
                stage = 'interior'
            elif cert.solve(args):
                stage = 'with_exterior'
            else:
                stage = 'exact_colors'
            stages[stage] += 1
            byshare[share][stage] += 1
            counts[stage] += 16*w
            if stage != 'exact_colors':
                fi,ch = cert.verify(F,L,R,N,G,U)
                if stage=='with_exterior' and example is None:
                    example = (mutation,L[0],R[0],list(bits(G)),list(bits(U)),fi,ch)
                continue
            if colors is None:
                colors = Colors(F,L,R,N)
            rel = colors.support(G,0)
            s = colors.support(G,U,rel)
            rows,cols = ({p//4 for p in bits(s)},{p%4 for p in bits(s)})
            proj = mask(4*a+b for a in rows for b in cols)
            loss = rel&proj&~s
            sizes = [((s&r).bit_count(),-(loss&r).bit_count(),i,j,r) for i,j,r in rect]
            width,neg,i,j,r = min(sizes)
            if not width:
                print("FRAME MISS. boundary",B,"faces",F,"rims",L,R,
                      "specs (0 even,1 odd,2 rotated odd)",i,j,
                      "guards",list(bits(G)),"U",list(bits(U)),
                      "relaxed/actual",names(rel),names(s),flush=True)
                raise SystemExit
            tot['fallback_singletons'] += int(width==1)
            tot['fallback_star_joint_loss'] += int(bool(loss))
            tot['fallback_correlated'] += int(s!=proj)
            score = (width,neg,-loss.bit_count(),len(rows)+len(cols),-U.bit_count())
            if best is None or score<best[0]:
                best = (score,mutation,F,L,R,G,U,rel,s,i,j,
                        colors.witness(G,U,next(bits(s&r)),N))
        cert.s.delete()
        if colors is not None:
            colors.s.delete()
    else:
        finished.append(mutation)
        continue
    break
print("completed mutation parameters",finished,"pairs",dict(tot))
print("profile counts",dict(stages),"oriented/parity/guard placement counts",dict(counts))
print("profiles by number of shared rim vertices",{k:dict(v) for k,v in sorted(byshare.items())})
print("exterior certificate example: mutation, rims, guards, U, flips, outside chords",example)
if best:
    score,mu,F,L,R,G,U,rel,s,i,j,w = best
    print("tightest unscreened: score",score,"mutation",mu,"rims",L[0],R[0],
          "guard indices",list(bits(G)),"U",list(bits(U)),
          "relaxed",names(rel),"actual",names(s),"rectangle",i,j,
          "surviving frame word and U neighbor-color masks",w)
```
