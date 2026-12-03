```python
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, deque
from multiprocessing import get_context
from time import monotonic
from pysat.solvers import Solver

bits = "000000000000011001111000000000101001111110000000100011001011000111100011001001000000111001101111000011100110110101100011001001000111001101100011100110110011100110110111001101000010000000001001000110000000110000110000000000000000000"
M = range(1,21)
old = {p for p,b in zip(combinations(range(22),2), bits, strict=True)
       if b == "1" and 0 < p[0] and p[1] < 21}

def starts(k):
    result = [{}, {}]
    order = [t//2 if t%2 == 0 else k-1-t//2 for t in range(k)]
    for S in combinations(M,k):
        for r,seq in enumerate((S, S[::-1])):
            start = seq[0]
            if start in result[r]:
                continue
            path = tuple(seq[i] for i in order)
            if all(tuple(sorted(p)) not in old for p in zip(path,path[1:])):
                result[r][start] = path
    return result

def inspect():
    d8,f8 = starts(8)
    d9,f9 = starts(9)
    assert starts(10) == [{},{}]
    assert set(d9).isdisjoint(f9)
    assert all(p not in old for s in (d9,f9) for p in combinations(sorted(s),2))
    assert not any((i,j) in old and (i,k) in old and (j,k) in old for i,j,k in combinations(M,3))
    print("verified middle; D9,F9,D8,F8", *[sorted(s) for s in (d9,f9,d8,f8)], flush=True)
    clauses = {}
    for i,p in f9.items():
        clauses[i,i] = ("red path", (0,)+p)
    for i,p in d9.items():
        clauses[20+i,20+i] = ("red path", (21,)+p)
    for i,j in combinations(M,2):
        if i in f8:
            clauses[i,j] = ("red path", (j,0)+f8[i])
        if j in d8:
            clauses[20+i,20+j] = ("red path", (i,21)+d8[j])
        if (i,j) in old:
            clauses[-i,-j] = ("triangle", (0,i,j))
            clauses[-20-i,-20-j] = ("triangle", (i,j,21))
    for i in M:
        clauses[-i,-20-i] = ("triangle", (0,i,21))
    adj = defaultdict(list)
    for c in clauses:
        a,b = c
        adj[-a].append((b,c))
        adj[-b].append((a,c))
    def route(s,t):
        pred = {s:None}
        q = deque([s])
        while q and t not in pred:
            x = q.popleft()
            for y,c in adj[x]:
                if y not in pred:
                    pred[y] = (x,c)
                    q.append(y)
        if t in pred:
            cs = []
            while t != s:
                t,c = pred[t]
                cs.append(c)
            return cs[::-1]
    certs = []
    for x in range(1,41):
        a,b = route(x,-x),route(-x,x)
        if a is not None and b is not None:
            certs.append((len(set(a+b)),x,a,b))
    if certs:
        _,x,a,b = min(certs)
        print("blue extension impossible; contradictory literal", x,
              "implication paths", a,b, flush=True)
        for c in dict.fromkeys(a+b):
            print(c, clauses[c], flush=True)
    else:
        print("fixed middle has a different blue extension", flush=True)

class CNF:
    def __init__(self,V):
        self.E = {p:t for t,p in enumerate(combinations(V,2),1)}
        self.n = len(self.E)
        self.C = [[-self.E[i,j],-self.E[j,k],-self.E[i,k]] for i,j,k in combinations(V,3)]
    def var(self):
        self.n += 1
        return self.n
    def inside(self,V,K,both):
        D,F = {},{}
        lo,hi = V[0],V[-1]
        for k in range(2,K):
            for span in range(k-1, hi-lo+1):
                for i in range(lo,hi-span+1):
                    j = i+span
                    d,f = self.var(),self.var()
                    D[k,i,j], F[k,i,j] = d,f
                    e = self.E[i,j]
                    if span >= k:
                        self.C.extend(([-D[k,i,j-1],d],[-F[k,i+1,j],f]))
                    if k == 2:
                        self.C.extend(([e,d],[e,f]))
                    else:
                        self.C.extend(([e,-F[k-1,i+1,j],d],[e,-D[k-1,i,j-1],f],
                                       [-d,D[k-1,i,j]],[-f,F[k-1,i,j]]))
        for i,j in combinations(V,2):
            if j-i < K-1:
                continue
            e = self.E[i,j]
            if K == 2:
                self.C.append([e])
            else:
                self.C.append([e,-F[K-1,i+1,j]])
                if both:
                    self.C.append([e,-D[K-1,i,j-1]])
        return D,F

def small_bounds():
    out = {}
    for k,m in [(2,3),(3,5),(4,8),(5,10),(6,13),(7,15),(8,18)]:
        V = range(m)
        f = CNF(V)
        f.inside(V,k,False)
        with Solver(name="g4", bootstrap_with=f.C) as s:
            s.conf_budget(180000)
            ans = s.solve_limited()
            print("auxiliary prescribed orientation", (k,m), ans,
                  "conflicts", s.accum_stats()["conflicts"], flush=True)
            if ans is False:
                out[k] = m
    out[9] = 20  # Previously checked prescribed-orientation bound in the research log.
    return out

def add_frames(f,bounds):
    # A(h,i,j) ends a length-h outside-in prefix at low i; its highs are >=j.
    # B(h,i,j) ends it at high j; its lows are <=i.
    @lru_cache(None)
    def flag(h,i,j,side):
        if side == 0 and i < 0 or side == 1 and j > 21:
            return False
        if h == 1:
            return True
        if i < 0 or j > 21:
            return False
        if side == 0:
            skip = flag(h,i,j+1,0)
            tail = flag(h-1,i-1,j,1)
        else:
            skip = flag(h,i-1,j,1)
            tail = flag(h-1,i,j+1,0)
        if tail is False:
            return skip
        z = f.var()
        if skip is not False:
            assert skip is not True
            f.C.append([-skip,z])
        f.C.append([f.E[i,j],z] + ([] if tail is True else [-tail]))
        return z

    for k,m in sorted(bounds.items()):
        h = 10-k
        for l in range(23-m):
            r = l+m-1
            L = [(i,flag(h,i,r+1,0)) for i in range(l)]
            R = [(j,flag(h,l-1,j,1)) for j in range(r+1,22)]
            # Every possible last low must be blue to the same reflected tail's
            # start in [l,r]; every last high to a direct tail's start.
            for X in (L,R):
                for (i,u),(j,v) in combinations(X,2):
                    if u is not False and v is not False:
                        f.C.append([-f.E[i,j]] + [-z for z in (u,v) if z is not True])

def run(case,bounds):
    f = CNF(range(22))
    D,F = f.inside(M,10,True)
    e = f.E
    f.C.append([e[0,21] if case=="blue" else -e[0,21]])
    k = 9 if case=="blue" else 8
    for i in M:
        for edge,z in ((e[0,i],F.get((k,1,i))), (e[i,21],D.get((k,i,20)))):
            if z is not None:
                f.C.append([-z,edge])
            if case=="red":  # Select the canonical minimal blue neighborhoods.
                f.C.append([-edge] + ([z] if z is not None else []))
    if case=="blue":
        for i,j in combinations(M,2):
            if i>=8:
                f.C.append([-F[8,1,i],e[0,i],e[0,j]])
            if j<=13:
                f.C.append([-D[8,j,20],e[i,21],e[j,21]])
    add_frames(f,bounds)
    print(case,"strengthened CNF",f.n,len(f.C),flush=True)
    t = monotonic()
    with Solver(name="cadical195", bootstrap_with=f.C) as s:
        s.conf_budget(4500000)
        ans = s.solve_limited()
        print(case,{None:"UNKNOWN",False:"UNSAT (unchecked)",True:"SAT"}[ans],
              s.accum_stats(),"s",round(monotonic()-t,2),flush=True)
        if ans is True:
            m = set(s.get_model())
            blue = {p for p,z in e.items() if z in m}
            order = (0,9,1,8,2,7,3,6,4,5)
            counts = [0,0,0]
            for S in combinations(range(22),10):
                for a,seq in enumerate((S,S[::-1])):
                    if all(tuple(sorted((seq[i],seq[j]))) not in blue for i,j in zip(order,order[1:])):
                        counts[a] += 1
            counts[2] = sum((i,j) in blue and (i,k) in blue and (j,k) in blue
                            for i,j,k in combinations(range(22),3))
            print(case,"counts",counts,"lex blue bits",
                  ''.join('1' if p in blue else '0' for p in e),flush=True)
            assert counts == [0,0,0]

inspect()
bounds = small_bounds()
ctx = get_context("fork")
jobs = [ctx.Process(target=run,args=(case,bounds)) for case in ("red","blue")]
deadline = monotonic()+247
for p in jobs:
    p.start()
for p in jobs:
    p.join(max(0,deadline-monotonic()))
for case,p in zip(("red","blue"),jobs):
    if p.is_alive():
        p.terminate()
        p.join()
        print(case,"wall limit; UNKNOWN",flush=True)
    elif p.exitcode:
        print(case,"worker exit",p.exitcode,flush=True)
```
