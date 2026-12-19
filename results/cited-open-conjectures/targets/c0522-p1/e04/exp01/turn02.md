```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

start = time.monotonic()
V = tuple(range(20))
B = tuple(range(3, 10))
O = tuple(range(10, 20))
E = list(combinations(V, 2))
F = (1 << 20) - 1

# In the 3+7 root, vertices 1,2 have exactly the neighborhood B in H.
# B has only 29 remaining slots, so some outsider, labeled 10, sees <=2
# vertices of B. For a deletion witness for 1z (z outside), let U=S-T.
# Merge even components into odd ones. Vertex 2 cannot be in U: in H it
# misses both 1 and z, which occupy distinct parts. If 0z is missing in H,
# the same is true of 0. Every nonendpoint part lies in B intersect N(z).
# At t=1 a singleton needs 8 cross-neighbors; a triple, when 0z is
# missing, contains a regular B vertex needing 6 cross-neighbors plus 0,2.
# At t=2 a singleton needs 7 plus 2 (the vertex); at t=3 with <=3 common
# neighbors all three other parts are singletons and a regular one needs
# 6 plus 0,2. At t=4 at least four common neighbors are needed.
# Thus w(z)<=2, or w(z)<=3 with 0z missing, forces an empty-barrier cut.
# 1 cannot be on the seven-side: each nonendpoint on the three-side is
# in B, is saturated, and sees 2, forcing 2 opposite z despite 2z missing.

levels = []
for k in range(2, 11, 2):
    vs = np.array(list(combinations(V, k)), dtype=np.int32)
    b = 1 << vs
    s = b.sum(axis=1, dtype=np.int32)
    levels.append((s, s[:, None] ^ b[:, :1] ^ b[:, 1:],
                   (20*vs[:, :1]+vs[:, 1:]).astype(np.int16)))
halves = levels[-1][0]
inc = {(i,j): halves[(halves & ((1<<i)|(1<<j))) == ((1<<i)|(1<<j))]
       for i,j in E}

def dp(g):
    adj = np.array([g[i]>>j & 1 for i in V for j in V], dtype=np.int16)
    p = np.zeros(1<<20, dtype=np.int16)
    p[0] = 1
    for s,ch,e in levels:
        p[s] = (p[ch]*adj[e]).sum(axis=1, dtype=np.int16)
    return p

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def match(s,g,p):
    while s:
        i = next(bits(s))
        s ^= 1<<i
        j = next(j for j in bits(s & g[i]) if p[s^(1<<j)])
        yield i,j
        s ^= 1<<j

def barrier(s,g):
    v = list(bits(s))
    for t in range(5):
        for T in combinations(v,t):
            left = s ^ sum(1<<i for i in T)
            parts = []
            while left:
                fr = left & -left
                comp = fr
                left ^= fr
                while fr:
                    nb = 0
                    for i in bits(fr): nb |= g[i]
                    fr = left & nb
                    comp |= fr
                    left ^= fr
                parts.append(comp)
            if sum(q.bit_count()%2 for q in parts) >= t+2:
                return parts
    raise AssertionError("no Tutte barrier")

def certify(g):
    @lru_cache(None)
    def p(s):
        if not s: return 1
        i = s.bit_length()-1
        r = s^(1<<i)
        return sum(p(r^(1<<j)) for j in bits(r & g[i]))
    hs = list(map(int,halves))
    assert len(hs)==184756 and p(F) and min(a.bit_count() for a in g)>=12
    assert all(bool(p(s))==bool(p(F^s)) for s in hs)
    cert = {}
    for i,j in E:
        if g[i]>>j & 1:
            b = (1<<i)|(1<<j)
            s = next(s for s in map(int,inc[i,j])
                     if p(F^s) and p(s)==p(s^b)>0)
            cert[i,j] = (hex(s),p(F^s),p(s),p(s^b))
    print("CERTIFIED G masks",list(map(hex,g)),"witnesses",cert,flush=True)

# Exact sizes of the two endpoint parts (minus their endpoints) and the
# other t odd parts, padded to six coordinates.
shapes = set()
for t in range(5):
    for parts in product(range(1,10,2),repeat=t+2):
        if sum(parts)!=10-t or tuple(sorted(parts[2:]))!=parts[2:]:
            continue
        if any(10-t-b-int(j<2 and b==1)>7 for j,b in enumerate(parts)):
            continue
        shapes.add((parts[0]-1,parts[1]-1)+parts[2:]+(0,)*(4-t))
shapes = sorted(shapes)

class Model:
    def __init__(self,W,L):
        self.s = Solver(name='cadical195')
        self.top = 1
        self.s.add_clause([1])
        self.var = {e:self.new() for e in E}
        self.stat = Counter()
        self.learn = set()
        fixed = {}
        def fix(i,j,val):
            e = tuple(sorted((i,j)))
            assert i!=j and fixed.get(e,val)==val
            fixed[e] = val
        for i in range(3):
            for j in B: fix(i,j,(i,j)!=(0,3))
        for i in (1,)+L:
            for j in (10,)+W: fix(i,j,(i,j)!=(1,10))
        deg = [0]*20
        for (i,j),val in fixed.items():
            deg[i] += val
            deg[j] += val
        self.h = {}
        if max(deg)>7: self.cl()
        for i,j in E:
            e = (i,j)
            if deg[i]>=7 or deg[j]>=7: fixed.setdefault(e,False)
            x = self.var[e]
            if e in fixed:
                sign = 1 if fixed[e] else -1
                self.s.add_clause([sign*x])
                x = sign
            self.h[i,j] = self.h[j,i] = x
        h = self.h
        for v in V: self.am([h[v,i] for i in V if i!=v],7)
        self.am([self.AND([h[0,i],h[3,i]]) for i in V if i not in (0,3)],1)
        self.am([h[10,i] for i in B],2)
        for group in ((1,2),B[1:],O,L,W,
                      tuple(i for i in V if i not in (1,10)+L+W)):
            self.pm(group)
        for group in (tuple(i for i in B[1:] if i in W),
                      tuple(i for i in B[1:] if i not in W),
                      tuple(i for i in O[1:] if i in L),
                      tuple(i for i in O[1:] if i not in L)):
            for u,v in combinations(group,2):
                prefix = 1
                for w in V:
                    if w in (u,v): continue
                    a,b = h[u,w],h[v,w]
                    if a==b: continue
                    self.cl(-prefix,-a,b)
                    q = self.new()
                    self.cl(-prefix,-a,-b,q)
                    self.cl(-prefix,a,b,q)
                    prefix = q
        # For a light outsider z the opposite side minus z consists of
        # 4 or 6 vertices D of B. Every companion of 1 sees D and z.
        # A regular B vertex already sees 0,1,2, so cannot be a companion.
        pre = {}
        for d in (4,6):
            for D in combinations(B,d):
                for y in (0,3)+O:
                    if y not in D:
                        pre[D,y] = self.AND([h[y,b] for b in D])
        for z in O[1:]:
            w = self.total([h[z,b] for b in B],4)
            alts = [self.ge(w,4),self.AND([h[0,z],self.ge(w,3)])]
            for d in (4,6):
                for D in combinations(B,d):
                    pool = [self.AND([pre[D,y],h[y,z]]) for y in (0,3)+O
                            if y!=z and (D,y) in pre]
                    alts.append(self.ge(self.total(pool,8-d),8-d))
            self.cl(*alts)

    def new(self):
        self.top += 1
        return self.top

    def cl(self,*ls):
        if 1 not in ls: self.s.add_clause([x for x in ls if x!=-1])

    def AND(self,ls):
        if -1 in ls: return -1
        xs = set(ls)-{1}
        if not xs: return 1
        if len(xs)==1: return next(iter(xs))
        q = self.new()
        for x in xs: self.cl(-q,x)
        self.cl(q,*(-x for x in xs))
        return q

    def am(self,ls,k):
        k -= ls.count(1)
        ls = [x for x in ls if abs(x)!=1]
        if k<0: self.cl()
        elif k==0:
            for x in ls: self.cl(-x)
        elif len(ls)>k:
            f = CardEnc.atmost(ls,bound=k,top_id=self.top,encoding=EncType.seqcounter)
            self.top = f.nv
            self.s.append_formula(f.clauses)

    @staticmethod
    def ge(q,k):
        return 1 if k==0 else q[k-1] if k<=len(q) else -1

    def total(self,ls,k):
        n = ls.count(1)
        if n>=k: return [1]*k
        ls = [x for x in ls if abs(x)!=1]
        if n: return [1]*n+self.total(ls,k-n)
        if len(ls)<=1: return ls
        m = len(ls)//2
        a,b = self.total(ls[:m],k),self.total(ls[m:],k)
        q = [self.new() for _ in range(min(k,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(min(len(b),k-i)+1):
                if i+j: self.cl(-self.ge(a,i),-self.ge(b,j),self.ge(q,i+j))
                if i+j<len(q):
                    self.cl(self.ge(a,i+1),self.ge(b,j+1),-self.ge(q,i+j+1))
        return q

    def pm(self,vs):
        links = {i:[] for i in vs}
        for i,j in combinations(vs,2):
            h = self.h[i,j]
            if h!=1:
                x = self.new()
                self.cl(-x,-h)
                links[i].append(x); links[j].append(x)
        for ls in links.values():
            self.cl(*ls); self.am(ls,1)

    def deletion(self,u,v):
        h = self.h
        guard = h[u,v]
        vs = [i for i in V if i not in (u,v)]
        role = {}
        out = {i:self.new() for i in vs}
        for i in vs:
            r = []
            for j in range(6):
                must = [h[v,i]] if j==0 else [h[u,i]] if j==1 else [h[u,i],h[v,i]]
                x = -1
                if -1 not in must:
                    x = self.new()
                    for a in must: self.cl(-x,a)
                r.append(x)
            role[i] = r
            self.am(r+[out[i]],1)
        links = {i:[] for i in vs}
        for i,j in combinations(vs,2):
            if h[i,j]==1: continue
            x = self.new()
            self.cl(-x,-h[i,j])
            self.cl(-x,-out[i],out[j]); self.cl(-x,out[i],-out[j])
            links[i].append(x); links[j].append(x)
            for a,x1 in enumerate(role[i]):
                if x1==-1: continue
                for b,x2 in enumerate(role[j]):
                    if a!=b and x2!=-1: self.cl(-x1,-x2,h[i,j])
        for ls in links.values():
            self.cl(guard,*ls); self.am(ls,1)
        q = self.total(list(out.values()),11)
        self.cl(guard,self.ge(q,10)); self.cl(guard,-self.ge(q,11))
        counts = [self.total([role[i][j] for i in vs],1+max(s[j] for s in shapes))
                  for j in range(6)]
        alts = []
        for shape in shapes:
            if any(n>len(q) for n,q in zip(shape,counts)): continue
            x = self.new()
            alts.append(x)
            for n,q in zip(shape,counts):
                self.cl(-x,self.ge(q,n)); self.cl(-x,-self.ge(q,n+1))
        self.cl(guard,*alts)
        self.learn.add((u,v))

    def step(self):
        self.s.conf_budget(1200)
        ok = self.s.solve_limited()
        if ok is None: return
        if not ok: return "UNSAT"
        self.stat['models'] += 1
        model = set(self.s.get_model())
        g = [0]*20
        for (i,j),x in self.var.items():
            if x not in model: g[i]|=1<<j; g[j]|=1<<i
        p = dp(g)
        failures = halves[(p[halves]==0)&(p[F^halves]>0)]
        if len(failures):
            self.stat['failed closure'] += 1
            for ss in failures[np.linspace(0,len(failures)-1,min(6,len(failures)),dtype=int)]:
                s = int(ss)
                clause = [self.h[e] for e in match(F^s,g,p)]
                for A,B1 in combinations(barrier(s,g),2):
                    clause.extend(-self.h[i,j] for i in bits(A) for j in bits(B1))
                self.cl(*clause)
        else:
            self.stat['closed'] += 1
        H = [F^(1<<i)^g[i] for i in V]
        for i,j in sorted(E,key=lambda e:(self.h[e]!=-1,
                          (H[e[0]]&H[e[1]]).bit_count(),e)):
            if (i,j) in self.learn or not (g[i]>>j & 1): continue
            s = inc[i,j]
            b = (1<<i)|(1<<j)
            if not np.any((p[F^s]>0)&(p[s]>0)&(p[s]==p[s^b])):
                self.deletion(i,j)
                self.stat['deletion constraints'] += 1
                return
        if not len(failures):
            certify(g)
            return "CERTIFIED"

# Up to permutations of regular B vertices and the other outsiders,
# choose the second root explicitly. 0 cannot accompany 1 if 3 is in W;
# 3 can accompany 1 only for |W|=4 and 3 outside W.
cases = []
for d in (6,4):
    for gap_in_W in (False,True):
        W = ((3,) if gap_in_W else ())+tuple(range(4,4+d-int(gap_in_W)))
        for take0 in range(1+int(not gap_in_W)):
            for take3 in range(1+int(d==4 and not gap_in_W)):
                L = ((0,) if take0 else ())+((3,) if take3 else ())
                L += tuple(range(11,11+8-d-len(L)))
                cases.append((W,L))
print("canonical secondary-root cases",len(cases),flush=True)
results = {}
for k,(W,L) in enumerate(cases):
    m = Model(W,L)
    now = time.monotonic()
    stop = now+max(0,(start+275-now)/(len(cases)-k))
    result = None
    while result is None and time.monotonic()<stop:
        result = m.step()
    results[W,L] = result or "OPEN"
    print("opposite 1 minus 10",W,"companions of 1",L,results[W,L],
          dict(m.stat),"conflicts",m.s.accum_stats()["conflicts"],flush=True)
    m.s.delete()
    if result=="CERTIFIED": break
print("3+7, root codegree <=1:",dict(Counter(results.values())),flush=True)
```
