```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from hashlib import sha256
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22
import pysat

# Self-contained: no files or modules from previous runs.
V = range(15)
def partitions(n, top):
    if n == 0:
        yield ()
    for k in range(min(n, top), 2, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest

@lru_cache(None)
def necklaces(k):
    words = []
    for t in range(3):
        for T in combinations(range(k), t):
            avail = [i for i in range(k) if i not in T]
            for a in range(min(5, len(avail))+1):
                for A in combinations(avail, a):
                    s = ''.join('T' if i in T else 'A' if i in A else 'B' for i in range(k))
                    if 'AB' not in s+s[:1] and all(s <= s[i:]+s[:i] for i in range(1,k)):
                        words.append((s,a,t))
    return sorted(words)

def rolewords(shape, h):
    def rec(i, a, t, prev):
        if i == len(shape):
            if a == t == 0:
                yield ''
            return
        k = shape[i]
        for s,b,u in necklaces(k):
            if b>a or u>t or a-b+t-u>sum(shape[i+1:]):
                continue
            if i and shape[i-1]==k and prev>s:
                continue
            for suffix in rec(i+1,a-b,t-u,s):
                yield s+suffix
    yield from rec(0,h,2,'')

@lru_cache(None)
def successor(shape):
    p = []
    for k in shape:
        i = len(p)
        p.extend(list(range(i+1,i+k))+[i])
    return tuple(p)

def lengths(p):
    seen = 0
    sizes = []
    for i in V:
        if seen>>i&1:
            continue
        k = 0
        while not seen>>i&1:
            seen |= 1<<i
            i = p[i]
            k += 1
        sizes.append(k)
    return tuple(sorted(sizes,reverse=True))

@lru_cache(None)
def exchanges(shape):
    p = successor(shape)
    result = []
    for k in (2,3,4):
        der = [d for d in permutations(range(k)) if all(i!=j for i,j in enumerate(d))]
        for tails in combinations(V,k):
            for d in der:
                new = tuple((tails[i],p[tails[j]]) for i,j in enumerate(d))
                if any(i==j or p[j]==i for i,j in new):
                    continue
                q = list(p)
                for i,j in new:
                    q[i] = j
                s = lengths(q)
                if s[-1]>=3 and (len(s)<len(shape) or (len(s)==len(shape) and s>shape)):
                    result.append(new)
    return result

def neg(x):
    return not x if type(x) is bool else -x

class CNF:
    def __init__(self):
        self.n = 0
        self.cl = []
    def var(self):
        self.n += 1
        return self.n
    def add(self, *lits):
        if not any(x is True for x in lits):
            self.cl.append([x for x in lits if x is not False])
    def bound(self, row, k, lower=False):
        k -= sum(x is True for x in row)
        row = [x for x in row if type(x) is not bool]
        if (lower and k<=0) or (not lower and k>=len(row)):
            return
        if (lower and k>len(row)) or (not lower and k<0):
            self.cl.append([])
            return
        op = CardEnc.atleast if lower else CardEnc.atmost
        e = op(lits=row,bound=k,top_id=self.n,encoding=EncType.seqcounter)
        self.cl.extend(e.clauses)
        self.n = max(self.n,e.nv)

def build(shape, word, n3, n4):
    p = successor(shape)
    f = CNF()
    arc = {(i,i):False for i in V}
    same = {}
    for i,j in combinations(V,2):
        if p[i]==j or p[j]==i:
            x,y = p[i]==j,p[j]==i
            assert not (x and word[i]+word[j]=='AB' or y and word[j]+word[i]=='AB')
            s = False
        else:
            s = f.var()
            if word[i]+word[j]=='AB':
                x,y = False,-s
            elif word[j]+word[i]=='AB':
                x,y = -s,False
            else:
                x,y = f.var(),f.var()
                f.add(s,x,y)
                f.add(-s,-x)
                f.add(-s,-y)
                f.add(-x,-y)
        same[i,j] = same[j,i] = s
        arc[i,j],arc[j,i] = x,y
    for i,j,k in combinations(V,3):
        a,b,c = same[i,j],same[i,k],same[j,k]
        f.add(neg(a),neg(b),c)
        f.add(neg(a),neg(c),b)
        f.add(neg(b),neg(c),a)
    for i in V:
        row = [same[i,j] for j in V if i!=j]
        f.bound(row,2)
        f.bound(row,2,True)
    lo = [f.var() for i in V]
    mid = [f.var() for i in V]
    f.bound(lo,n3)
    f.bound(mid,n3+n4)
    for i in V:
        f.add(-lo[i],mid[i])
        for row in ([arc[i,j] for j in V],[arc[j,i] for j in V]):
            f.bound(row+[lo[i],mid[i]],5,True)
    for new in exchanges(shape):
        f.add(*(neg(arc[e]) for e in new))
    return f,arc

def replay(cnf, proof):
    n = 0
    with Minisat22(bootstrap_with=cnf) as ck:
        for line in proof:
            z = list(map(int,line.split()))
            assert z.pop()==0
            ok,_ = ck.propagate(assumptions=[-l for l in z])
            assert not ok, ("non-RUP addition",n,z)
            ck.add_clause(z)
            n += 1
            if not z:
                return n
    raise AssertionError("proof missing empty clause")

def inspect_model(out, word, shape, n3, n4):
    full = (1<<15)-1
    inc = [sum(1<<j for j in V if out[j]>>i&1) for i in V]
    classes = [full & ~(out[i]|inc[i]) for i in V]
    assert len(set(classes))==5 and all(c.bit_count()==3 for c in classes)
    assert all(classes[j]==classes[i] for i in V for j in V if classes[i]>>j&1)
    assert all(not(out[i]&inc[i]) and not(out[i]>>i&1) for i in V)
    assert all(not(out[i]>>j&1) for i in V for j in V if word[i]+word[j]=='AB')
    assert all(out[i]>>j&1 for i,j in enumerate(successor(shape)))
    m = [min(x.bit_count(),y.bit_count()) for x,y in zip(out,inc)]
    assert min(m)>=3 and m.count(3)<=n3 and sum(x<=4 for x in m)<=n3+n4
    weight = sum((48,48,30,13,6,0,0)[x] for x in m)
    assert weight<48
    @lru_cache(None)
    def path(i, remaining):
        if not remaining:
            return (i,) if out[i]&1 else None
        avail = out[i]&remaining
        while avail:
            b = avail & -avail
            avail -= b
            tail = path(b.bit_length()-1,remaining^b)
            if tail is not None:
                return (i,)+tail
        return None
    cycle = path(0,full^1)
    if cycle is not None:
        assert len(set(cycle))==15 and all(out[cycle[i-1]]>>cycle[i]&1 for i in V)
    return cycle,classes,m,weight

def run(job):
    shape,h,n3,n4,word = job
    f,arc = build(shape,word,n3,n4)
    witnesses = []
    for _ in range(9):
        with Glucose4(bootstrap_with=f.cl,with_proof=True) as sol:
            sol.conf_budget(18000)
            res = sol.solve_limited()
            if res is None:
                return 'budget',0,None,witnesses
            if res is False:
                proof = [s for s in (sol.get_proof() or []) if not s.startswith('d')]
                if '0' not in proof:
                    proof.append('0')
                proof = proof[:proof.index('0')+1]
                n = replay(f.cl,proof)
                digest = sha256(('\n'.join(proof)+'\n').encode()).hexdigest()
                return 'UNSAT',n,digest,witnesses
            positive = {l for l in sol.get_model() if l>0}
            def val(x):
                return x if type(x) is bool else ((abs(x) in positive)==(x>0))
            out = [sum(1<<j for j in V if val(arc[i,j])) for i in V]
        cycle,classes,m,weight = inspect_model(out,word,shape,n3,n4)
        if cycle is None:
            print("LOCAL COUNTEREXAMPLE: masks for labels 0..14, class masks, semidegrees, weight",
                  out,sorted(set(classes)),m,weight,flush=True)
            return 'nonHamiltonian',0,None,witnesses
        # A Hamiltonian witness is itself an improving successor exchange.
        witnesses.append(cycle)
        f.add(*(neg(arc[cycle[i-1],cycle[i]]) for i in V))
    return 'more-exchanges',0,None,witnesses

shapes = [s for s in partitions(15,15) if len(s)>1]
jobs = [(s,h,n3,n4,w) for s in shapes for n3,n4 in [(2,3),(3,1)]
        for h in ((4,5) if n3==2 else (3,4,5)) for w in rolewords(s,h)]
assert len(jobs)==len(set(jobs))==1521
print("PySAT",pysat.__version__,"jobs",len(jobs),flush=True)
start = monotonic()
stats,steps = Counter(),Counter()
unresolved = []
aggregate = sha256()
extra = 0
for idx,job in enumerate(jobs):
    if monotonic()-start>255:
        break
    s,h,n3,n4,w = job
    status,n,d,witnesses = run(job)
    stats[n3,n4,status] += 1
    steps[n3,n4] += n
    extra += len(witnesses)
    if status!='UNSAT':
        unresolved.append((idx,job,status))
    else:
        aggregate.update(repr((idx,job,witnesses,n,d)).encode()+b'\n')
    if status=='nonHamiltonian':
        break
    if idx+1==len(jobs) or jobs[idx+1][0]!=s:
        print("through",idx,"shape",s,"seconds",round(monotonic()-start,1),
              "unresolved",len(unresolved),flush=True)
print("completed",sum(stats.values()),"/",len(jobs),"outcomes",dict(stats))
print("RUP additions by (n3,n4)",dict(steps),"extra Hamilton exchanges",extra)
print("aggregate certificate SHA-256",aggregate.hexdigest())
print("pending processed jobs",unresolved[:40],"pending processed count",len(unresolved))
```
