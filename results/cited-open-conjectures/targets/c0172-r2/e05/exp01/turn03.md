```python
import itertools as it
import time
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver

K = [k for k in it.product(range(5), repeat=5) if sum(k) == 5]
K0 = [k for k in K if k == min(k[i:]+k[:i] for i in range(5))]
assert (len(K), len(K0)) == (121, 25)
P = range(4)
CP = list(it.combinations(P, 2))

def v(r,i): return 1+5*r+i%5

@lru_cache(None)
def layer(r,k):
    s = 0
    out, inn = [], []
    for i,h in enumerate(k):
        out.extend((v(r,i), v(r+1,j), v(r+1,j+1)) for j in range(s,s+h))
        s += h
        inn.append((v(r,i), v(r,i+1), v(r+1,s)))
    assert s == 5
    return tuple(out+inn)

def graph(ks):
    F = tuple((0,v(0,i),v(0,i+1)) for i in range(5))
    for r,k in enumerate(ks): F += layer(r,k)
    N = [set() for _ in range(6+5*len(ks))]
    I = [0]*len(N)
    for j,(a,b,c) in enumerate(F):
        N[a].update((b,c)); N[b].update((a,c)); N[c].update((a,b))
        I[a] |= 1<<j; I[b] |= 1<<j; I[c] |= 1<<j
    assert min(map(len,N)) >= 3 and sum(map(len,N)) == 6*len(N)-16
    return tuple(tuple(sorted(t)) for t in F),tuple(tuple(sorted(z)) for z in N),I

class Bank:
    def __init__(self,n):
        self.rows = []
        self.keys = set()
        self.cols = [[0]*4 for _ in range(n)]
        self.cache = {}
        self.snap = 0
    def add(self,c):
        d = {}
        c = bytes(d.setdefault(x,len(d)) for x in c)
        if c not in self.keys:
            self.keys.add(c)
            bit = 1<<len(self.rows)
            for i,x in enumerate(c): self.cols[i][x] |= bit
            self.rows.append(c)
        return c
    def refresh(self):
        if len(self.rows)-self.snap >= min(64,max(1,self.snap//12)):
            self.snap = len(self.rows)
            self.cache.clear()
    def good(self,z):
        ans = self.cache.get(z)
        if ans is None:
            a=b=c=d=0
            for i in z:
                w,x,y,t = self.cols[i]
                a |= w; b |= x; c |= y; d |= t
            ans = ((a&b&(c|d)) | (c&d&(a|b))) & ((1<<self.snap)-1)
            self.cache[z] = ans
        return ans

def expanded(F,N,M):
    A = [list(z) for z in N]
    for j,t in enumerate(F):
        if M>>j&1:
            g = len(A); A.append(list(t))
            for i in t: A[i].append(g)
    return A

def check(c,F,N,M):
    A = expanded(F,N,M)
    ext = list(c)
    for j,t in enumerate(F):
        if M>>j&1:
            miss = set(P)-{c[i] for i in t}
            assert len(miss) == 1
            ext.append(miss.pop())
    assert all(len({ext[i] for i in z}) >= min(3,len(z)) for z in A)

def thresh(z):
    return [[4*w+c+1 for w in z for c in P if c not in p]
            for p in it.combinations(P,min(3,len(z))-1)]

def exact(A):
    cl = []
    for i,z in enumerate(A):
        xs = [4*i+c+1 for c in P]
        cl.append(xs)
        cl.extend([-a,-b] for a,b in it.combinations(xs,2))
        cl.extend(thresh(z))
    return cl

def independent(ks,M):
    F,N,_ = graph(ks)
    A = expanded(F,N,M)
    # Construct clauses again, using the complementary allowed pair directly.
    cl = []
    for i,z in enumerate(A):
        assert len(z) >= 3
        cl.append([4*i+j for j in (1,2,3,4)])
        for p,q in CP: cl.append([-(4*i+p+1),-(4*i+q+1)])
        for pair in CP: cl.append([4*w+c+1 for c in pair for w in z])
    with Solver(name='g3', bootstrap_with=cl, with_proof=True) as s:
        if s.solve(): raise AssertionError('independent solver found a coloring')
        proof = s.get_proof()
    db = set(map(frozenset,cl))
    for line in proof:
        w = line.split()
        if w[0] == 'd': continue
        assert w[-1] == '0'
        q = frozenset(map(int,w[:-1]))
        T = {-x for x in q}
        while not any(-x in T for x in T):
            old = len(T)
            for d in db:
                if d & T: continue
                rem = [x for x in d if -x not in T]
                if not rem: break
                if len(rem) == 1: T.add(rem[0])
            else:
                assert len(T)>old, ('unverified proof step',line)
                continue
            break
        db.add(q)
    assert frozenset() in db
    print('INDEPENDENTLY VERIFIED UNSAT',len(A),'vertices',len(cl),'clauses',
          len(proof),'proof lines',flush=True)

def one(ks,B):
    F,N,I = graph(ks)
    n,f = len(N),len(F)
    B.refresh()
    avail = (1<<B.snap)-1
    masks = tuple(B.good(z) for z in F+N)
    def score(c):
        def deficient(groups):
            return sum(1<<j for j,z in enumerate(groups) if len({c[i] for i in z})<3)
        return deficient(F),deficient(N)
    h = avail
    for g in masks:
        h &= g
        if not h: break
    if h:
        c = B.rows[(h&-h).bit_length()-1]
        assert score(c) == (0,0)
        check(c,F,N,(1<<f)-1)
        return 0,1,1,1

    solved = reused = 0
    seen = set()
    with Solver(name='m22') as cover:
        for i,x in enumerate(I):
            js = [j+1 for j in range(f) if x>>j&1]
            u = f+i+1
            for j in js: cover.add_clause([-u,-j])
            cover.add_clause([u]+js)
        def record(c,M,U):
            nr,bad = q = score(c)
            assert not(nr&M or bad&U)
            check(c,F,N,M)
            if q not in seen:
                seen.add(q)
                cover.add_clause([j+1 for j in range(f) if nr>>j&1]+
                                 [f+i+1 for i in range(n) if bad>>i&1])
            return q
        while cover.solve():
            m = set(cover.get_model())
            M = sum(1<<j for j in range(f) if j+1 in m)
            U = sum(1<<i for i,x in enumerate(I) if not x&M)
            need = M|(U<<f)
            h = avail
            b = need
            while b and h:
                x = b&-b
                h &= masks[x.bit_length()-1]
                b ^= x
            if h:
                for g in masks:
                    if h & g: h &= g
                c = B.rows[(h&-h).bit_length()-1]
                assert score(c) not in seen
                record(c,M,U)
                reused += 1
                continue
            A = expanded(F,N,M)
            with Solver(name='g4', bootstrap_with=exact(A)) as s:
                solved += 1
                if not s.solve():
                    print('APPARENT FAILURE',ks,'bounded faces',F,'marked indices',
                          [j for j in range(f) if M>>j&1],flush=True)
                    independent(ks,M)
                    raise SystemExit
                def take():
                    m = set(s.get_model())
                    c = B.add(next(x for x in P if 4*i+x+1 in m) for i in range(n))
                    return record(c,M,U)
                q = take()
                if q == (0,0): continue
                off = 4*len(A)+1
                flags = list(range(off,off+f+n))
                for flag,z in zip(flags,F+N):
                    for clause in thresh(z): s.add_clause([-flag]+clause)
                if s.solve(assumptions=flags):
                    assert take() == (0,0)
                    continue
                keep = []
                for j,flag in enumerate(flags):
                    missing = ((q[0]|(q[1]<<f))>>j)&1
                    if not missing: keep.append(flag)
                    elif s.solve(assumptions=keep+[flag]):
                        q = take()
                        keep.append(flag)
    return solved,reused,len(seen),int((0,0) in seen)

def ordered(depth):
    for strength in range(depth,-1,-1):
        for pat in it.product((True,False),repeat=depth):
            if sum(pat) != strength: continue
            pools = [[k for k in (K0 if i==0 else K) if (4 in k)==b]
                     for i,b in enumerate(pat)]
            yield strength,pat,it.product(*pools)

def run(depth,deadline):
    B = Bank(6+5*depth)
    start = time.monotonic()
    totals = Counter()
    count = 0
    for strength,pat,seq in ordered(depth):
        st = [0]*4
        largest = (0,None)
        size = 0
        for ks in seq:
            if time.monotonic() >= deadline:
                print('PARTIAL',depth,pat,'completed prefix of pattern',size,
                      'stats',st,'peak',largest,flush=True)
                print('TOTAL',depth,count,'cores',count*(1<<(5+10*depth)),
                      'marking choices','by number of 4-entries',dict(totals),
                      'bank',len(B.rows),'seconds',round(time.monotonic()-start,2),flush=True)
                return
            t = one(ks,B)
            size += 1; count += 1; totals[strength] += 1
            st = [a+b for a,b in zip(st,t)]
            if t[2]>largest[0]: largest = t[2],ks
        print('DONE',depth,pat,'cores',size,
              'unrestricted solves/transfers/local blockers/cores using universal witness',
              st,'peak',largest,'bank',len(B.rows),'seconds',round(time.monotonic()-start,2),
              flush=True)
    assert count == len(K0)*len(K)**(depth-1)
    print('EXHAUSTED',depth,count,'normalized cores',count*(1<<(5+10*depth)),
          'marking choices','by number of sleeves containing 4',dict(totals),flush=True)

deadline = time.monotonic()+253
run(2,deadline)
if time.monotonic()<deadline: run(3,deadline)
```
