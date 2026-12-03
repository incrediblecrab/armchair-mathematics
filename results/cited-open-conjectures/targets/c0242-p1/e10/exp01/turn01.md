```python
from math import comb
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="degree8199-"))
engine = r'''
from math import comb
from functools import lru_cache
from collections import Counter, defaultdict
from bisect import bisect_right
from time import monotonic
import pickle
import numpy as np
from sympy import primerange

n = 8199
mid = n // 2
full = (1 << (mid + 1)) - 1
C = [1]
for k in range(mid):
    C.append(C[-1] * (n-k) // (k+1))

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def make_rules():
    rules = []
    for m,p in [(12,683),(7,1171),(2,4099),(9,911)]:
        w = [(-1)**j * comb(m,j) for j in range(m+1)]
        vals = [0]
        for c in w:
            vals += [s+c for s in vals]
        masks = [i for i,s in enumerate(vals) if s%p == 0]
        print("stride",p,"order",m*p,"shifts",list(range(n-m*p+1)),
              "allowed",len(masks),"signed sums",dict(sorted(Counter(vals[i] for i in masks).items())))
        for h in range(n-m*p+1):
            loc = [h+j*p for j in range(m+1)]
            def fold(mask):
                L = R = 0
                for j in bits(mask):
                    k = loc[j]
                    if k <= mid: L |= 1 << k
                    else: R |= 1 << (n-k)
                return L,R
            lm,rm = fold((1<<(m+1))-1)
            rules.append((lm,rm,[fold(mask) for mask in masks]))
    return rules

def close_rules(rules,zl,zr):
    while True:
        old = zl,zr
        reduced = []
        for lm,rm,opts in rules:
            opts = [(l,r) for l,r in opts if not (l&zl or r&zr)]
            assert (0,0) in opts
            l_or = r_or = 0
            for l,r in opts:
                l_or |= l
                r_or |= r
            zl |= lm & ~l_or
            zr |= rm & ~r_or
            reduced.append((lm,rm,opts))
        rules = reduced
        if old == (zl,zr): return rules,zl,zr

def projections(rules,assigned):
    tests = []
    for lm,rm,opts in rules:
        a,b = lm&assigned,rm&assigned
        if a or b:
            allowed = {(l&a,r&b) for l,r in opts}
            if len(allowed) < (1 << (a.bit_count()+b.bit_count())):
                tests.append((a,b,allowed))
    return tests

def weights(p,inds):
    out = [[],[],[],[]]
    for k in inds:
        v = (C[k] if k%2 == 0 else -C[k]) % p
        t = (n-2*k) % p
        for row in out:
            row.append(v)
            v = v*t % p
    return out

# Each ternary digit is 0, +1, or -1. Sort one half by two residues;
# both search bounds are needed because distinct assignments can collide.
def half(a,b,p):
    x = np.zeros(1,dtype=np.int32)
    y = x.copy()
    for u,v in zip(a,b):
        x = np.concatenate((x,(x+u)%p,(x-u)%p))
        y = np.concatenate((y,(y+v)%p,(y-v)%p))
    return x,y

class StopStage(Exception):
    pass

class Side:
    def __init__(self,a,b,p):
        self.p = p
        self.cut = len(a)//2
        x,y = half(a[:self.cut],b[:self.cut],p)
        keys = x*p+y
        self.perm = np.argsort(keys)
        self.keys = keys[self.perm]
        self.x,self.y = half(a[self.cut:],b[self.cut:],p)
        self.factor = 3**self.cut
    def solve(self,t1,t2):
        p = self.p
        q = ((t1-self.x)%p)*p + (t2-self.y)%p
        lo = np.searchsorted(self.keys,q,side='left')
        hi = np.searchsorted(self.keys,q,side='right')
        count = int((hi-lo).sum(dtype=np.int64))
        if count > 90000: raise StopStage("individual side has %d matches"%count)
        for j in np.flatnonzero(hi>lo):
            base = int(j)*self.factor
            for i in self.perm[lo[j]:hi[j]]:
                yield base+int(i)

@lru_cache(maxsize=180000)
def decode(code):
    present = positive = 0
    j = 0
    while code:
        code,v = divmod(code,3)
        if v:
            present |= 1<<j
            if v == 1: positive |= 1<<j
        j += 1
    return present,positive

def expand(mask,inds):
    return sum(1<<inds[i] for i in bits(mask))

def step(p,prev,front,rules,zl,zr,limit=24,deadline=None):
    d = n-p
    assert 0 <= d <= mid
    free = [k for k in range(prev+1,d+1) if not ((zl&zr)>>k)&1]
    g = len(free)
    if g > limit: raise StopStage("new unfixed pair positions: %d"%g)
    newbits = (1<<g)-1
    w = weights(p,free)
    Ys = Side(w[0],w[2],p)
    Xs = Side(w[1],w[3],p)
    oldinds = sorted({k for L,R in front for k in bits(L|R)})
    oldw = dict(zip(oldinds,zip(*weights(p,oldinds))))
    @lru_cache(maxsize=50000)
    def sums(mask):
        s = [0]*4
        for k in bits(mask):
            v = oldw[k]
            for i in range(4): s[i] += v[i]
        return tuple(v%p for v in s)
    @lru_cache(maxsize=64)
    def ytable(t0,t2):
        by = defaultdict(list)
        for code in Ys.solve(t0,t2):
            s,pos = decode(code)
            by[s].append(pos)
        return by
    @lru_cache(maxsize=64)
    def xtable(t1,t3):
        return [decode(code) for code in Xs.solve(t1,t3)]
    @lru_cache(maxsize=50000)
    def lift(mask):
        return expand(mask,free)
    tests = projections(rules,(1<<(d+1))-1)
    nxt = []
    for L,R in front:
        if deadline is not None and monotonic()>deadline: raise StopStage("time budget")
        sl,sr = sums(L),sums(R)
        by = ytable((sr[0]-sl[0])%p,(sr[2]-sl[2])%p)
        # X=F(k)+F(n-k)-1 on new free pairs only.
        xx = xtable((-sl[1]-sr[1]-sum(w[1]))%p,(-sl[3]-sr[3]-sum(w[3]))%p)
        for sx,px in xx:
            sy = newbits ^ sx
            for py in by.get(sy,()):
                l = L | lift(px|py)
                r = R | lift(px|(sy^py))
                if l&zl or r&zr: continue
                if all((l&a,r&b) in opts for a,b,opts in tests):
                    nxt.append((l,r))
                    if len(nxt)>60000: raise StopStage("joined frontier exceeds 60000")
    assert (0,0) in nxt
    return nxt

def save(path,prev,front,rules,zl,zr,history):
    with open(path/'state.pkl','wb') as f:
        pickle.dump((prev,front,rules,zl,zr,history),f)

def certify(front):
    N = n-3
    row = [1]
    for j in range(N): row.append(-row[-1]*(N-j)//(j+1))
    hits = 0
    for L,R in front:
        support = sorted([*bits(L),*(n-k for k in bits(R))])
        S = tuple(sum(row[k-h] for k in support if h<=k<=h+N) for h in range(4))
        if support and S == (0,0,0,0):
            print("COUNTEREXAMPLE support",support,"differences",S)
            hits += 1
    print("EXHAUSTED; checked",len(front),"normalized profiles; nonconstant hits",hits)
'''
(work/"engine.py").write_text(engine)
exec(compile(engine,str(work/"engine.py"),"exec"))
rules,zl,zr = close_rules(make_rules(),1,0)
print("forced zero weights",sorted([*bits(zl),*(n-k for k in bits(zr))]))
primes = list(reversed(list(primerange(mid+1,n+1))))
print("outer prime count",len(primes),"gaps >=24",
      [(a,b,a-b) for a,b in zip(primes,primes[1:]) if a-b>=24])
front,prev,history = [(0,0)],-1,[]
deadline = monotonic()+220
for p in primes:
    try:
        nxt = step(p,prev,front,rules,zl,zr,deadline=deadline)
    except StopStage as e:
        print("TRUNCATED before prime",p,":",e)
        break
    front,prev = nxt,n-p
    history.append((p,prev,len(front)))
    if len(front)>1 or len(history)%50==0:
        print("stage",history[-1],flush=True)
save(work,prev,front,rules,zl,zr,history)
print("checkpoint directory",str(work))
print("last complete stage",history[-1:] or None,"peak",max((h[2] for h in history),default=1))
if len(front)<=4:
    print("last prefixes, supports from left and right",[(list(bits(l)),list(bits(r))) for l,r in front])
if prev==mid:
    certify(front)
```
