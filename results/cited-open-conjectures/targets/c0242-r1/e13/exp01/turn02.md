```python
from math import comb
from functools import lru_cache
from shutil import which
from sympy import primerange
import numpy as np

def span(l, h):
    return ((1 << (h-l+1))-1) << l

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def intervals(K):
    return list(zip(bits(K & ~(K << 1)), bits(K & ~(K >> 1))))

def prime_support(n,p):
    a,r = divmod(n-3,p)
    assert a in (1,2) and r+3 < p
    return sum(span(i*p,i*p+r+3) for i in range(a+1))

def schedule(n,K):
    done = {4129,4127,4111} | set(primerange(8147,n-2))
    todo = {int(p): prime_support(n,int(p)) for p in primerange(3001,n-2)
            if p not in done and (n-3) % p + 3 < p and (n-3)//p in (1,2)}
    while todo:
        p = min(todo, key=lambda p: ((todo[p] & ~K).bit_count(),-p))
        A = todo.pop(p)
        yield p,A,(A & ~K).bit_count()
        K |= A
        if p == 3121:
            break

def spaced_tests(n):
    tests = []
    for h,p in ((8,1033),(2,4133)):
        for s in range(n-h*p+1):
            idx = [s+j*p for j in range(h+1)]
            A = sum(1<<k for k in idx)
            choices = []
            for w in range(1<<(h+1)):
                if sum((-1)**j*comb(h,j)*((w>>j)&1) for j in range(h+1)) % p == 0:
                    choices.append(sum(1<<idx[j] for j in bits(w)))
            tests.append((A,choices))
    return tests

REP = sum(1 << (16*i) for i in range(4))
TOP = np.uint64(32768*REP)

def join(n,p,A,K,parents,tests):
    fresh = A & ~K
    if not fresh and parents == [0]:
        return parents
    indices = list(bits(fresh))
    l = len(indices)//2
    L,R = indices[:l],indices[l:]
    a,r = divmod(n-3,p)
    c = [1]
    for j in range(1,r+1):
        c.append(-c[-1]*(r-j+1)*pow(j,-1,p) % p)

    @lru_cache(None)
    def col(k):
        h,t = divmod(k,p)
        f = (-1)**h * comb(a,h)
        return tuple(f*c[t-s] % p if 0 <= t-s <= r else 0 for s in range(4))

    def pack(v):
        return np.uint64(sum((int(z)%p) << (16*j) for j,z in enumerate(v)))

    bias = np.uint64((32768-p)*REP)
    def add(x,y):
        z = x+y
        return z - (((z+bias) & TOP) >> np.uint64(15))*np.uint64(p)

    def table(idx,sign):
        v = np.empty(1<<len(idx),dtype=np.uint64)
        v[0] = 0
        for j,k in enumerate(idx):
            b = 1<<j
            v[b:2*b] = add(v[:b],pack([sign*z for z in col(k)]))
        return v

    left = table(L,1)
    perm = np.argsort(left)
    keys = left[perm]
    del left
    right = table(R,-1)
    newtests = [(T & (K|A),{y & (K|A) for y in choices})
                for T,choices in tests if T & fresh]
    out = []
    for parent in parents:
        v = [0]*4
        for k in bits(parent & A):
            for j,z in enumerate(col(k)):
                v[j] -= z
        off = pack(v)
        for start in range(0,len(right),65536):
            target = add(right[start:start+65536],off)
            lo = np.searchsorted(keys,target)
            hit = np.flatnonzero((lo < len(keys)) &
                                 (keys[np.minimum(lo,len(keys)-1)] == target))
            for j,hi in zip(hit,np.searchsorted(keys,target[hit],side='right')):
                base = parent | sum(1<<R[t] for t in bits(start+int(j)))
                for i in perm[lo[j]:hi]:
                    x = base | sum(1<<L[t] for t in bits(int(i)))
                    if all((x&T) in good for T,good in newtests):
                        out.append(x)
    return out

print("C++ compiler for larger joins:",which("g++") or which("clang++"),flush=True)
for n in (8266,8267):
    K = span(0,n-8147) | span(8147,n) | span(4111,n-4111)
    parents = [0]  # unique assignment on exactly these intervals in turn 1
    steps = list(schedule(n,K))
    print(n,"planned large joins",[(p,d) for p,A,d in steps if d>40],
          "steps to 3121",len(steps),flush=True)
    tests = spaced_tests(n)
    for step,(p,A,d) in enumerate(steps,1):
        if d > 42:
            print(n,"checkpoint before",p,"free",d,"known",intervals(K),
                  "parent count",len(parents),"zero only",parents==[0],flush=True)
            if len(parents)<=20:
                print("supports",[list(bits(x)) for x in parents],flush=True)
            break
        prev = len(parents)
        parents = join(n,p,A,K,parents,tests)
        K |= A
        assert parents and 0 in parents
        if prev>1 or len(parents)>1 or d>=30 or p in (3137,3121):
            print(n,step,p,"free",d,"parents",prev,"survivors",len(parents),flush=True)
```
