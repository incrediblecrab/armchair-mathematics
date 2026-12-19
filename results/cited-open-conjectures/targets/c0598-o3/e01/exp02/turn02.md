```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from functools import lru_cache

E = list(combinations(range(4), 2))
orders = [tuple(E.index(tuple(sorted((p[i],p[j])))) for i,j in E)
          for p in permutations(range(4))]
def canon(g):
    return min(tuple(g[i] for i in o) for o in orders)

def templates(s):
    # At a star, if a mask is covered by the other two, invade the
    # robber's clique along that edge and copy the robber label with
    # BOTH remaining cops. If the union is full, three equal labels
    # in the other cliques dominate the entire graph initially.
    F = (1 << (s+1))-1
    stars = [t for t in combinations(range(1,F),3)
             if (t[0]|t[1]|t[2]) != F and
             all(a & ~(b|c) for a,b,c in permutations(t))]
    partners = defaultdict(list)
    last = defaultdict(set)
    for t in stars:
        for a,b,c in permutations(t):
            partners[a].append((b,c))
            last[a,b].add(c)
    gs = set()
    for a,b,c in stars:
        for d,e in partners[a]:
            for f in last[b,d] & last[c,e]:
                gs.add(canon((a,b,c,d,e,f)))
    return len(stars),gs

def bits(m):
    while m:
        lo = m & -m
        yield lo.bit_length()-1
        m ^= lo

class Test:
    def __init__(self,s,n):
        self.s = s
        self.n = n
        self.L = L = [sum(1<<j for j in z) for z in combinations(range(n),s)]
        self.F = (1<<len(L))-1
        self.reps = [next(i for i,y in enumerate(L) if (L[0]&y).bit_count()==h)
                     for h in range(s+1)]
        self.eq = [[0]*len(L) for _ in range(s+1)]
        for i,x in enumerate(L):
            for j,y in enumerate(L):
                self.eq[(x&y).bit_count()][i] |= 1<<j
        self.row = lru_cache(None)(self._row)
        self.triangle = lru_cache(None)(self._triangle)
        self.guard = lru_cache(None)(self._guard)

    def _row(self,m):
        l = m & -m
        if l == m:
            return self.eq[l.bit_length()-1]
        return [a|b for a,b in zip(self.row(l),self.row(m-l))]

    def _triangle(self,abc):
        for a,b,c in permutations(abc):
            X,Y,Z = map(self.row,(a,b,c))
            for y in self.reps[:-1]:
                e = X[y] & ~X[0]
                f = self.F & ~(X[y] | X[0])
                g = self.F & ~(Y[y] | Y[0])
                if not (e and f and g):
                    continue
                for z in bits(e):
                    h = g & ~Z[z]
                    if h.bit_count()<2:
                        continue
                    for t in bits(f):
                        u,v = h & Z[t], h & ~Z[t]
                        if u and v:
                            labs = [0,y,z,t,next(bits(u)),next(bits(v))]
                            cols = [0,0,1,1,2,2]
                            lab = [self.L[i] for i in labs]
                            assert all((cols[i]==cols[j] or bool(
                                {(0,1):a,(0,2):b,(1,2):c}[cols[i],cols[j]]
                                & (1<<(lab[i]&lab[j]).bit_count()))) == (j==i+1)
                                for i,j in combinations(range(6),2))
                            return True
        return False

    def path(self,g):
        D = dict(zip(E,g))
        for i,j,k in combinations(range(4),3):
            if self.triangle(tuple(sorted((D[i,j],D[i,k],D[j,k])))):
                return "triangle"
        q,F = len(self.L),self.F
        N = []
        for i in range(4):
            rows = [self.row(D[tuple(sorted((i,j)))]) if i!=j else None
                    for j in range(4)]
            for x in range(q):
                N.append(sum(((F ^ (1<<x)) if r is None else r[x]) << (j*q)
                             for j,r in enumerate(rows)))
        U = (1<<(4*q))-1
        def dfs(p,A):
            if len(p)==6:
                assert len(set(p))==6 and all(bool(N[p[i]] & (1<<p[j]))==(j==i+1)
                    for i,j in combinations(range(6),2))
                return True
            x = p[-1]
            B = A & ~N[x] & ~(1<<x)
            return any(dfs(p+[y],B) for y in bits(A & N[x]))
        for i in range(4):
            x = i*q
            for j in range(4):
                for h,y in enumerate(self.reps):
                    z = j*q+y
                    if N[x] & (1<<z) and dfs([x,z],U & ~(N[x]|(1<<x))):
                        return "full"
        return None

    def _guard(self,t):
        # Four-set test: fix R, orbit-reduce Y, enumerate Z; X ranges
        # over every escape label (or every vertex of a missing clique).
        for a,b,c in permutations(t):
            A,B,C = map(self.row,(a,b,c))
            for y in self.reps:
                for kind,target in [('trap',A[0]),('dom',self.F ^ A[0])]:
                    need = target & ~B[y]
                    for z,v in enumerate(C):
                        if not need & ~v:
                            support = (self.L[0]|self.L[y]|self.L[z]).bit_count()
                            return kind,support
        return None

    def cops(self,g):
        for i in range(4):
            t = tuple(sorted(v for e,v in zip(E,g) if i in e))
            v = self.guard(t)
            if v: return v
        return None

for s in (2,3,4):
    st,gs = templates(s)
    print("s",s,"surviving unordered stars",st,"K4 templates modulo S4",len(gs),flush=True)
    for n in range(2*s,2*s+3):
        if not gs: break
        T = Test(s,n)
        count = Counter()
        nxt = set()
        unknown = []
        for g in sorted(gs):
            p = T.path(g)
            if p is not None:
                count[p+" P6, persists"] += 1
            else:
                guard = T.cops(g)
                if guard:
                    kind,u = guard
                    persistent = n-u >= s
                    count[kind + (" persists" if persistent else " at n")] += 1
                    if not persistent: nxt.add(g)
                else:
                    unknown.append(g)
                    nxt.add(g)
                    count["P6-free unresolved game"] += 1
        print(" n",n,dict(count),"unresolved",unknown[:25],"carry",len(nxt),flush=True)
        gs = nxt
    if gs:
        print("remaining future n",sorted(gs)[:45],flush=True)

for m in [(1,2,4),(6,5,3)]:
    T = Test(2,4)
    assert (m[0]|m[1]|m[2])==7
    assert all(any(T.row(k)[0] & (1<<j) for k in m) for j in range(len(T.L)))
    print("s=2 equal-label dominating triple verified, all n by mask union",m)
```
