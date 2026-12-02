```python
from pathlib import Path
from tempfile import mkdtemp

source = r'''
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

class CNF:
    def __init__(self):
        self.nv = 1
        self.cs = [[1]]
        self.xors = {}
    def var(self):
        self.nv += 1
        return self.nv
    def add(self, *ls):
        s = set(ls)
        if 1 in s or any(-v in s for v in s):
            return
        s.discard(-1)
        self.cs.append(sorted(s, key=abs))
    def xor(self, a, b):
        if a == b: return -1
        if a == -b: return 1
        if abs(a) == 1: return -b if a == 1 else b
        if abs(b) == 1: return -a if b == 1 else a
        sign = 1 if (a > 0) == (b > 0) else -1
        a, b = sorted((abs(a), abs(b)))
        if (a,b) not in self.xors:
            v = self.var()
            self.xors[a,b] = v
            self.add(a,b,-v); self.add(-a,-b,-v)
            self.add(a,-b,v); self.add(-a,b,v)
        return sign*self.xors[a,b]
    def both(self, a, b):
        if a == -1 or b == -1 or a == -b: return -1
        if a == 1 or a == b: return b
        if b == 1: return a
        v = self.var()
        self.add(-v,a); self.add(-v,b); self.add(v,-a,-b)
        return v
    def mux(self, m, a, b):
        if m == 1: return a
        if m == -1 or a == b: return b
        if a == 1: return -self.both(-m,-b)
        if a == -1: return self.both(-m,b)
        if b == 1: return -self.both(m,-a)
        if b == -1: return self.both(m,a)
        v = self.var()
        self.add(-m,-a,v); self.add(-m,a,-v)
        self.add(m,-b,v); self.add(m,b,-v)
        return v
    def rank(self, word):
        p, out = -1, []
        for v in word:
            p = self.xor(p,v)
            out.append(p)
        return out

def encode(n, primitive=True):
    f = CNF()
    x, z, hi = ([f.var() for _ in range(n)] for _ in range(3))
    r, t = f.rank(x), f.rank(z)
    # A nonconstant minimum rotation starts at the beginning of a zero run.
    for w in (x,z):
        f.add(-w[0]); f.add(w[-1])

    # In orientation zero, flipping bit i already ranks below r iff r[i]=1.
    low_choices = [[hi[i],r[i]] for i in range(n)]
    for j in range(n):
        xx = x[j:]+x[:j]
        zz = z[j:]+z[:j]
        mz = [f.xor(a,b) for a,b in zip(zz,z)]
        mx = [f.xor(a,b) for a,b in zip(xx,x)]
        mt = [f.xor(a,b) for a,b in zip(xx,z)]
        eq = 1
        if j:
            for k in range(n):
                f.add(-eq,-mz[k],-t[k])
                eq = f.both(eq,-mz[k])

        # Given a matching Gray prefix, at the first differing Gray bit k
        # the rival is smaller iff the reference rank digit is 1.
        low = [None]*n + [1 if primitive else -1]
        high = [None]*n + [-1]
        for k in reversed(range(n)):
            low[k] = f.mux(mx[k],r[k],low[k+1])
            high[k] = f.mux(mt[k],-t[k],high[k+1])
        if j:
            # Excluding <= rather than < also excludes every proper period.
            f.add(-low[0])
        else:
            f.add(-high[0])
            f.add(*mt)  # r != t, hence r < t

        ex = et = 1
        for k in range(n):
            i = (j+k) % n
            if j:
                a = f.var()
                low_choices[i].append(a)
                # If the prefix differs already, canonicality of x rules
                # out a low witness. Otherwise the flip toggles mismatch k.
                f.add(-a,ex)
                f.add(-a,-mx[k],low[k+1])
                f.add(-a,mx[k],r[k])
                ex = f.both(ex,-mx[k])
            h = hi[i]
            f.add(-h,et,high[0])
            f.add(-h,-et,-mt[k],high[k+1])
            f.add(-h,-et,mt[k],-t[k])
            et = f.both(et,-mt[k])

    for c in low_choices: f.add(*c)
    # The Gray successor flips the rightmost zero rank digit. That flip
    # cannot take the high branch, since its displayed rank is r+1 <= t.
    for i in range(n):
        f.add(-hi[i],r[i],*[-v for v in r[i+1:]])
    return f,x,z,r,t

def gray(t): return t ^ (t >> 1)

def rank(w):
    a = 0
    while w:
        a ^= w
        w >>= 1
    return a

def rots(w,n):
    mask = (1<<n)-1
    for _ in range(n):
        yield w
        w = ((w<<1)&mask) | (w>>(n-1))

def C(w,n): return min(map(rank,rots(w,n)))

def check_model(model,x,z,n,primitive):
    pos = set(v for v in model if v>0)
    X,Z = (int(''.join('1' if v in pos else '0' for v in word),2)
           for word in (x,z))
    R,T = rank(X),rank(Z)
    assert 0 < X < (1<<n)-1 and 0 < Z < (1<<n)-1
    assert C(X,n)==R<T==C(Z,n)
    assert not primitive or len(set(rots(X,n)))==n
    neighbors = [C(X^(1<<i),n) for i in range(n)]
    assert all(v<R or v>T for v in neighbors)
    return dict(x=format(X,f'0{n}b'),z=format(Z,f'0{n}b'),r=R,t=T,
                low=sum(v<R for v in neighbors),high=sum(v>T for v in neighbors))

def timed(s,assumptions,seconds):
    timer = Timer(seconds,s.interrupt)
    start = monotonic()
    timer.start()
    try:
        ans = s.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()
    return ans,round(monotonic()-start,2)

def run(n,primitive,seconds,prefix_seconds=0):
    f,x,z,r,t = encode(n,primitive)
    print(f'n={n} primitive={primitive} vars={f.nv} clauses={len(f.cs)}',flush=True)
    with Solver(name='g4',bootstrap_with=f.cs) as s:
        for label,ass,limit in [('unrestricted',[],seconds),
                                ('x starts with 0^'+str(n//2),[-v for v in x[:n//2]],prefix_seconds)]:
            if not limit: continue
            before = s.accum_stats()['conflicts']
            ans,dt = timed(s,ass,limit)
            status = {True:'SAT',False:'UNSAT',None:'TIMEOUT'}[ans]
            print(label,status,'seconds',dt,'conflicts',s.accum_stats()['conflicts']-before,flush=True)
            if ans is True:
                print(check_model(s.get_model(),x,z,n,primitive),flush=True)
            if label=='unrestricted' and ans is not None: return ans
    return None
'''
module_path = Path(mkdtemp(prefix="dd-primitive-")) / "ddsat.py"
module_path.write_text(source)
print("Reusable encoding:", module_path, flush=True)
exec(compile(source,str(module_path),"exec"))
assert run(9,False,4) is True    # positive control: permit periodic predecessors
assert run(9,True,6) is False    # same size, primitive predecessors only
for n in (38,40,41):
    run(n,True,55,18)
```
