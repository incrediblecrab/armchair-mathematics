```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import comb, isqrt, prod
from time import monotonic
import numpy as np
from pysat.solvers import Glucose4

end = monotonic() + 263
sizes = (25775, 25777, 28275, 31445)
L = max(sizes)
isp = bytearray(b"\1")*(L+1)
isp[:2] = b"\0\0"
for p in range(2,isqrt(L)+1):
    if isp[p]:
        isp[p*p::p] = bytes((L-p*p)//p+1)
P = [p for p in range(2,L+1) if isp[p]]

def raw(n):
    rows = defaultdict(set)
    for t in range(4):
        m = n-t
        for p in P:
            if p>m:
                break
            v,step,c = m,1,1
            digits = []
            while v:
                d,v = v%p,v//p
                c *= d+1
                if c>384:
                    break
                if d:
                    digits.append((step,d))
                step *= p
            if c>384:
                continue
            terms = [(0,1)]
            for step,d in digits:
                terms = [(j+i*step,w*a%p)
                         for i,a in enumerate(comb(d,i)%p for i in range(d+1))
                         for j,w in terms]
            for h in range(t//2+1):
                half = 2*h==t
                D = Counter()
                for j,a in terms:
                    if half and 2*j>m:
                        continue
                    D[min(h+j,n-h-j)] += a
                w = tuple(sorted((k,a%p) for k,a in D.items() if k and a%p))
                rows[p].add((w,pow(2,m-1-int(half),p)))
    return rows

class UF:
    def __init__(self):
        self.parents = {}
        self.changes = 0

    def find(self,k):
        if k not in self.parents:
            return k,0
        j,b = self.parents[k]
        r,e = self.find(j)
        self.parents[k] = (r,b^e)
        return r,b^e

    def link(self,k,j,e):
        r,a = self.find(k)
        s,b = self.find(j)
        if r==s:
            assert a^b==e
        else:
            self.parents[max(r,s)] = min(r,s),e^a^b
            self.changes += 1

def reduced(row,p,uf):
    w,t = row
    D = Counter()
    for k,a in w:
        j,e = uf.find(k)
        if e:
            t -= a
            a = -a
        if j:
            D[j] += a
    z = tuple(sorted((k,a%p) for k,a in D.items() if a%p))
    scale = pow(z[0][1],-1,p) if z else 1
    return tuple((k,a*scale%p) for k,a in z),t*scale%p

def scalar_impossible(w,t,p):
    mask = (1<<p)-1
    v = 1
    for _,a in w:
        if (v>>t)&1:
            return False
        v |= ((v<<a)|(v>>(p-a)))&mask
    return not ((v>>t)&1)

def grouped(rows,p):
    cols = defaultdict(lambda:[0,0])
    target = [0,0]
    for i,(w,t) in enumerate(rows):
        target[i] = t
        for k,a in w:
            cols[k][i] = a
    groups = defaultdict(list)
    for k,v in sorted(cols.items()):
        a = tuple(v)
        b = tuple((-x)%p for x in v)
        if b<a:
            # a*x = a + (-a)*(1-x).
            for i in (0,1):
                target[i] -= a[i]
            groups[b].append(-k)
        else:
            groups[a].append(k)
    items = sorted(((tuple(g),a,b) for (a,b),g in groups.items()),
                   key=lambda z:(-len(z[0]),z))
    halves = [[],[]]
    counts = [1,1]
    for item in items:
        i = int(counts[0]>counts[1])
        halves[i].append(item)
        counts[i] *= len(item[0])+1
    return max(counts),tuple(halves[0]),tuple(halves[1]),tuple(t%p for t in target)

def codes(items,p):
    x = np.zeros(1,dtype=np.int64)
    y = np.zeros_like(x)
    for g,a,b in items:
        u = np.arange(len(g)+1,dtype=np.int64)[:,None]
        x = ((x+u*a)%p).ravel()
        y = ((y+u*b)%p).ravel()
    return x,y

def digitcols(items,idx):
    out = []
    for g,_,_ in items:
        radix = len(g)+1
        out.append((idx % radix).astype(np.int32))
        idx = idx//radix
    return out

class CNF:
    def __init__(self,n,sat):
        self.next = n+3
        self.s = sat
        self.s.add_clause([-1])  # raw variable k=0 has id 1
        self.one = self.new()
        self.s.add_clause([self.one])
        self.gecache = {}
        self.countcache = {}

    def new(self):
        self.next += 1
        return self.next

    def ge(self,g,j):
        if j<=0:
            return self.one
        if j>len(g):
            return -self.one
        if len(g)==1:
            return g[0]
        key = (g,j)
        if key not in self.gecache:
            x = g[-1]
            a,b = self.ge(g[:-1],j),self.ge(g[:-1],j-1)
            z = self.new()
            for c in ([-z,x,a],[-z,-x,b],[z,x,-a],[z,-x,-b]):
                self.s.add_clause(c)
            self.gecache[key] = z
        return self.gecache[key]

    def count(self,group,j):
        g = tuple(k+1 if k>0 else k-1 for k in group)
        key = (g,j)
        if key not in self.countcache:
            a,b = self.ge(g,j),-self.ge(g,j+1)
            if a==self.one or b==self.one:
                z = b if a==self.one else a
            else:
                z = self.new()
                for c in ([-z,a],[-z,b],[z,-a,-b]):
                    self.s.add_clause(c)
            self.countcache[key] = z
        return self.countcache[key]

    def table(self,groups,cols,N):
        # One selector per complete tuple of group counts, never per orbit
        # representative of individual signs. Swaps inside groups are free.
        ids = list(range(self.next+1,self.next+1+N))
        self.next += N
        self.s.add_clause(ids)
        for group,col in zip(groups,cols):
            choices = {int(j):self.count(group,int(j)) for j in np.unique(col)}
            for z,j in zip(ids,col.tolist()):
                self.s.add_clause([-z,choices[j]])

def process(job,p,uf,cnf):
    _,A,B,target = job
    x,y = codes(A,p)
    keys = x*p+y
    order = np.argsort(keys)
    keys = keys[order]
    x,y = codes(B,p)
    want = ((target[0]-x)%p)*p + (target[1]-y)%p
    ix = np.searchsorted(keys,want)
    hit = np.flatnonzero(keys[np.minimum(ix,len(keys)-1)]==want)
    if not len(hit):
        return False,0,False
    lo = ix[hit]
    hi = np.searchsorted(keys,want[hit],side="right")
    span = hi-lo
    N = int(span.sum())
    if N>30000:
        return True,N,False
    start = np.cumsum(span)-span
    lm = order[np.arange(N)+np.repeat(lo-start,span)]
    rm = np.repeat(hit,span)
    cols = digitcols(A,lm)+digitcols(B,rm)
    groups = [z[0] for z in A+B]
    seen = {bytes((N+7)//8):(0,0)}
    old = uf.changes
    for g,col in zip(groups,cols):
        if len(g)==2 and np.all(col==1):
            uf.link(abs(g[0]),abs(g[1]),1^(g[0]<0)^(g[1]<0))
        if not np.all((col==0)|(col==len(g))):
            continue
        v = (col!=0).astype(np.uint8)
        phase = int(v[0])
        key = np.packbits(v^phase).tobytes()
        if key not in seen:
            seen[key] = abs(g[0]),phase^(g[0]<0)
        k,e = seen[key]
        for j in g:
            uf.link(abs(j),k,e^phase^(j<0))
    added = False
    if 1<N<=1800 and N*len(groups)<=38000 and cnf.next<180000:
        cnf.table(groups,cols,N)
        added = True
    return True,N,added

def test(n,seconds):
    local = min(end,monotonic()+seconds)
    R = raw(n)
    uf = UF()
    checked,scalars = set(),set()
    joins = tables = 0
    with Glucose4() as sat:
        cnf = CNF(n,sat)
        posted = set()
        def unsat():
            for k in list(uf.parents):
                r,e = uf.find(k)
                key = (k,r,e)
                if key not in posted:
                    posted.add(key)
                    x,y = k+1,(-1 if e else 1)*(r+1)
                    sat.add_clause([-x,y])
                    sat.add_clause([x,-y])
            sat.conf_budget(18000)
            return sat.solve_limited() is False
        for cap in (150,1600,18000,140000,700000,1700000):
            while monotonic()<local:
                jobs = []
                for p,rawset in R.items():
                    red = sorted({reduced(row,p,uf) for row in rawset})
                    for w,t in red:
                        if (p,w,t) not in scalars:
                            scalars.add((p,w,t))
                            if scalar_impossible(w,t,p):
                                return "excluded",("scalar",p,len(w),uf.changes,joins,tables)
                    live = [r for r in red if r[0] and len(r[0])<=120]
                    for rows in [(r,) for r in live]+list(combinations(live,2)):
                        key = (p,rows)
                        if key in checked:
                            continue
                        job = grouped(rows,p)
                        if job[0]<=cap:
                            jobs.append((job[0],-len(rows),key,job))
                old = uf.changes
                jobs.sort(key=lambda z:z[:2])
                for _,_,key,job in jobs:
                    if monotonic()>=local:
                        break
                    p,rows = key
                    checked.add(key)
                    joins += 1
                    ok,N,added = process(job,p,uf,cnf)
                    tables += added
                    if not ok:
                        return "excluded",("grouped join",p,len(job[1])+len(job[2]),uf.changes,joins,tables)
                    if uf.changes!=old:
                        break
                    if added and tables%6==0 and unsat():
                        return "excluded",("incompatible complete tables",p,uf.changes,joins,tables)
                if uf.changes==old:
                    break
            if unsat():
                return "excluded",("incompatible complete tables",cap,uf.changes,joins,tables)
        return "unfinished",(uf.changes,joins,tables,cnf.next)

# Compare grouped joins against direct signed assignments and independently
# check the SAT count encoding on a group containing negative literals.
from random import Random
rng = Random(92317)
for z in range(40):
    p = rng.choice((3,7,17,31))
    ks = list(range(1,9))
    rows = tuple((tuple((k,rng.randrange(1,p)) for k in ks),rng.randrange(p)) for _ in range(2))
    sol = {m for m in range(256) if all(sum(a*((m>>(k-1))&1) for k,a in w)%p==t for w,t in rows)}
    with Glucose4() as sat:
        uf = UF()
        cnf = CNF(20,sat)
        ok,_,added = process(grouped(rows,p),p,uf,cnf)
        assert ok==bool(sol)
        for k in ks:
            r,e = uf.find(k)
            assert all(((m>>(k-1))&1)==(e^(((m>>(r-1))&1) if r else 0)) for m in sol)
        if added:
            for m in range(256):
                lits = [(k+1)*(1 if m>>(k-1)&1 else -1) for k in ks]
                assert sat.solve(assumptions=lits)==(m in sol)

for i,n in enumerate(sizes):
    if monotonic()>=end:
        print("not attempted",sizes[i:])
        break
    ans = test(n,(end-monotonic())/(len(sizes)-i))
    print(n,*ans,flush=True)
```
