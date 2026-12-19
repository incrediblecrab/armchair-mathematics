```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

V = range(20)
pairs = list(combinations(V, 2))
FULL = (1 << 20) - 1
start = time.monotonic()

# Precompute the indices, not the values, of the matching-count recurrence.
levels = []
for k in range(2, 11, 2):
    vs = np.array(list(combinations(V, k)), dtype=np.int32)
    bits = 1 << vs
    s = bits.sum(axis=1, dtype=np.int32)
    child = s[:, None] ^ bits[:, :1] ^ bits[:, 1:]
    edge = (20 * vs[:, :1] + vs[:, 1:]).astype(np.int16)
    levels.append((s, child, edge))
halves = levels[-1][0]
incident = {(u,v): halves[(halves & ((1<<u)|(1<<v))) == ((1<<u)|(1<<v))]
            for u,v in pairs}

def dp(g):
    adj = np.array([(g[u] >> v) & 1 for u in V for v in V], dtype=np.int16)
    p = np.zeros(1 << 20, dtype=np.int16)
    p[0] = 1
    for s, child, edge in levels:
        p[s] = (p[child] * adj[edge]).sum(axis=1, dtype=np.int16)
    return p  # At most 9!! = 945.

def vertices(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def matching(m, g, p):
    ans = []
    while m:
        u = (m & -m).bit_length()-1
        m ^= 1 << u
        v = next(v for v in vertices(m & g[u]) if p[m ^ (1<<v)])
        ans.append((u,v))
        m ^= 1 << v
    return ans

def tutte(s, g):
    vs = list(vertices(s))
    for t in range(5):
        for T in combinations(vs, t):
            rem = s ^ sum(1<<i for i in T)
            parts = []
            while rem:
                comp = front = rem & -rem
                rem ^= front
                while front:
                    hood = 0
                    for i in vertices(front):
                        hood |= g[i]
                    front = hood & rem
                    comp |= front
                    rem ^= front
                parts.append(comp)
            if sum(q.bit_count() % 2 for q in parts) >= t+2:
                return parts
    raise AssertionError("unmatchable half without a barrier")

def independent_certificate(g):
    @lru_cache(None)
    def f(s):
        if not s:
            return 1
        u = s.bit_length()-1  # Opposite pivot from the vectorized recurrence.
        r = s ^ (1<<u)
        return sum(f(r ^ (1<<v)) for v in vertices(r & g[u]))
    hs = list(map(int, halves))
    assert len(hs) == 184756 and all(bool(f(s)) == bool(f(FULL^s)) for s in hs)
    assert f(FULL) and min(a.bit_count() for a in g) >= 12
    cert = {}
    for u,v in pairs:
        if g[u] & (1<<v):
            b = (1<<u)|(1<<v)
            s = next(int(s) for s in incident[u,v]
                     if f(FULL^int(s)) and f(int(s)) == f(int(s)^b) > 0)
            cert[u,v] = (hex(s), f(FULL^s), f(s), f(s^b))
    print("CANDIDATE G adjacency masks", list(map(hex,g)), flush=True)
    print("half-count histogram", sorted(Counter(map(f,hs)).items()), flush=True)
    print("deletion witnesses: edge -> (S, p(exterior), p(S), p(S-ends))",
          cert, flush=True)

class Search:
    def __init__(self, a, c):
        self.a, self.c = a, c
        for name in ('cadical195','cadical153','glucose4'):
            try:
                self.slv = Solver(name=name)
                break
            except Exception as exc:
                if type(exc).__name__ != 'NoSuchSolverError':
                    raise
        self.top = 1
        self.slv.add_clause([1])
        self.var = {e:self.new() for e in pairs}
        fixed = {(i,j): (i,j)!=(0,a) for i in range(a) for j in range(a,10)}
        deg = [0]*20
        for (u,v),b in fixed.items():
            if b:
                deg[u] += 1
                deg[v] += 1
        for u,v in pairs:
            if deg[u]==7 or deg[v]==7:
                fixed.setdefault((u,v),False)
        self.h = {}
        for u,v in pairs:
            d = self.var[u,v]
            if (u,v) in fixed:
                sign = 1 if fixed[u,v] else -1
                self.slv.add_clause([sign*d])
                d = sign
            self.h[u,v] = self.h[v,u] = d
        self.learned = set()
        self.stats = Counter()
        for u in V:
            self.atmost([self.h[u,v] for v in V if u!=v],7)
        # Lex leaders for transpositions preserving the marked cut and gap.
        for group in (range(1,a),range(a+1,10),range(10,20)):
            for u,v in combinations(group,2):
                prefix = 1
                for w in V:
                    if w==u or w==v:
                        continue
                    x,y = self.h[u,w], self.h[v,w]
                    if x==y:
                        continue
                    self.cl(-prefix,-x,y)
                    q = self.new()
                    self.cl(-prefix,-x,-y,q)
                    self.cl(-prefix,x,y,q)
                    prefix = q
        # The marked pair attains the minimum H-nonedge codegree.
        for u,v in pairs:
            root = (u,v)==(0,a)
            if self.h[u,v]==1 or (not root and c==0):
                continue
            common = [self.both(self.h[u,w], self.h[v,w])
                      for w in V if w!=u and w!=v]
            counts = self.total(common,c+1)
            self.cl(self.h[u,v], self.ge(counts,c))
            if root:
                self.cl(-self.ge(counts,c+1))
        # The marked cut itself witnesses deletion: its exterior and
        # its two sides minus their endpoints must admit matchings in G.
        for group in (range(1,a),range(a+1,10),range(10,20)):
            self.perfect(list(group))

    def new(self):
        self.top += 1
        return self.top

    def cl(self,*ls):
        if 1 not in ls:
            self.slv.add_clause([x for x in ls if x != -1])

    def both(self,x,y):
        if -1 in (x,y) or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        z=self.new()
        self.cl(-z,x); self.cl(-z,y); self.cl(-x,-y,z)
        return z

    def atmost(self,ls,k):
        k -= ls.count(1)
        ls = [x for x in ls if abs(x)!=1]
        if k<0:
            self.cl()
        elif k==0:
            for x in ls: self.cl(-x)
        elif len(ls)>k:
            enc=CardEnc.atmost(ls,bound=k,top_id=self.top,encoding=EncType.seqcounter)
            self.top=enc.nv
            self.slv.append_formula(enc.clauses)

    @staticmethod
    def ge(q,k):
        return 1 if k==0 else q[k-1] if k<=len(q) else -1

    def total(self,ls,cap):
        fixed = ls.count(1)
        if fixed:
            return ([1]*min(cap,fixed) +
                    (self.total([x for x in ls if abs(x)!=1],cap-fixed)
                     if fixed<cap else []))
        ls = [x for x in ls if x!=-1]
        if len(ls)<=1: return ls[:cap]
        k=len(ls)//2
        a=self.total(ls[:k],cap); b=self.total(ls[k:],cap)
        q=[self.new() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(min(len(b),cap-i)+1):
                if i+j:
                    self.cl(-self.ge(a,i),-self.ge(b,j),self.ge(q,i+j))
                if i+j<len(q):
                    self.cl(self.ge(a,i+1),self.ge(b,j+1),-self.ge(q,i+j+1))
        return q

    def perfect(self,group):
        links={i:[] for i in group}
        for i,j in combinations(group,2):
            if self.h[i,j]==1: continue
            m=self.new()
            self.cl(-m,-self.h[i,j])
            links[i].append(m); links[j].append(m)
        for ls in links.values():
            self.cl(*ls); self.atmost(ls,1)

    def witness(self,u,v):
        # Existential Tutte partition after deleting uv. Merge every even
        # component into an odd part. The endpoints occupy distinct odd
        # parts, and restoration of uv implies exactly t+2 odd parts.
        shapes=set()
        for t in range(5):
            def gen(pre,left):
                if len(pre)==t+2:
                    if left: return
                    if tuple(sorted(pre[2:]))!=pre[2:]: return
                    # A vertex in a part of size b needs 10-t-b cross
                    # neighbors except that u,v can omit one another.
                    if any(10-t-b-(i<2 and b==1)>7 for i,b in enumerate(pre)):
                        return
                    shapes.add((pre[0]-1,pre[1]-1)+pre[2:]+(0,)*(4-t))
                    return
                for b in range(1,left+1,2):
                    gen(pre+(b,),left-b)
            gen((),10-t)
        W=[w for w in V if w not in (u,v)]
        h=self.h
        roles={}
        for w in W:
            row=[]
            for j in range(6):
                must=([h[v,w]] if j==0 else [h[u,w]] if j==1 else [h[u,w],h[v,w]])
                d=-1
                if -1 not in must:
                    d=self.new()
                    for z in must: self.cl(-d,z)
                row.append(d)
            roles[w]=row
        exterior={w:self.new() for w in W}
        match={w:[] for w in W}
        for i,j in combinations(W,2):
            if h[i,j]!=1:
                d=self.new()
                self.cl(-d,-h[i,j]); self.cl(-d,exterior[i]); self.cl(-d,exterior[j])
                match[i].append(d); match[j].append(d)
            # If in distinct retained parts then ij must be an H edge.
            if h[i,j]!=1:
                for r,x in enumerate(roles[i]):
                    if x==-1: continue
                    for s,y in enumerate(roles[j]):
                        if s!=r and y!=-1: self.cl(-x,-y,h[i,j])
        for w in W:
            self.atmost(roles[w]+[exterior[w]],1)
            self.cl(-exterior[w],*match[w])
            self.atmost(match[w],1)
        q=self.total(list(exterior.values()),11)
        self.cl(h[u,v],self.ge(q,10)); self.cl(h[u,v],-self.ge(q,11))
        counts=[self.total([roles[w][j] for w in W],1+max(s[j] for s in shapes))
                for j in range(6)]
        choices=[]
        for shape in sorted(shapes):
            if any(shape[j]>len(counts[j]) for j in range(6)): continue
            d=self.new(); choices.append(d)
            for j,b in enumerate(shape):
                self.cl(-d,self.ge(counts[j],b))
                self.cl(-d,-self.ge(counts[j],b+1))
        self.cl(h[u,v],*choices)
        self.learned.add((u,v))

    def step(self):
        self.slv.conf_budget(1800)
        sat=self.slv.solve_limited()
        if sat is None:
            self.stats["budget slices"]+=1
            return
        if not sat: return 'UNSAT'
        self.stats["models"]+=1
        model=set(x for x in self.slv.get_model() if x>0)
        g=[0]*20
        for (u,v),d in self.var.items():
            if d not in model:
                g[u]|=1<<v; g[v]|=1<<u
        p=dp(g)
        failures=halves[(p[halves]==0)&(p[FULL^halves]>0)]
        if len(failures):
            self.stats["failed closure"]+=1
            for ss in failures[np.linspace(0,len(failures)-1,min(12,len(failures)),dtype=int)]:
                s=int(ss)
                parts=tutte(s,g)
                repair=[self.h[i,j] for i,j in matching(FULL^s,g,p)]
                for A,B in combinations(parts,2):
                    repair.extend(-self.h[i,j] for i in vertices(A) for j in vertices(B))
                self.cl(*repair)
                self.stats["closure clauses"]+=1
            return
        self.stats["closed"]+=1
        H=[FULL ^ (1<<u) ^ g[u] for u in V]
        def priority(e):
            u,v=e
            # Start with root-to-exterior edges that cannot simply disappear.
            return (self.h[e]!=-1, not (u<10<=v),
                    (H[u]&H[v]).bit_count(), u, v)
        for u,v in sorted(pairs,key=priority):
            if not (g[u] & (1<<v)) or (u,v) in self.learned: continue
            ss=incident[u,v]
            rem=ss ^ ((1<<u)|(1<<v))
            if not np.any((p[FULL^ss]>0)&(p[ss]>0)&(p[ss]==p[rem])):
                self.witness(u,v)
                self.stats["deletion constraints"]+=1
                return
        independent_certificate(g)
        return 'CERTIFIED'

results={}
for a,c in product((3,5),(2,1,0)):
    search=Search(a,c)
    deadline=time.monotonic()+min(40,(start+275-time.monotonic())/
                                   (6-len(results)))
    result=None
    while result is None and time.monotonic()<deadline:
        result=search.step()
    key=(a,10-a,c)
    results[key]=result or 'OPEN'
    print("cut, minimum codegree",key,results[key],dict(search.stats),
          "SAT conflicts",search.slv.accum_stats().get('conflicts'),flush=True)
    search.slv.delete()
    if result=='CERTIFIED': break
print("rooted search statuses",results,flush=True)
```
