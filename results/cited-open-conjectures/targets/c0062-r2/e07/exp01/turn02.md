```python
import sys, pathlib, time
work = pathlib.Path("/tmp/rectmac-dr53v88_")
sys.path.insert(0, str(work))
src = r'''
from rect import parts, orbit, kernel, unpack
from functools import cache
from collections import Counter, defaultdict
from math import factorial
from hashlib import sha256

def tint(p, a):
    if a == 1: return p
    out = []
    s = 0
    for i in range(len(p)+a-1):
        if i < len(p): s += p[i]
        if i >= a: s -= p[i-a]
        out.append(s)
    return out

def untint(p, a):
    if a == 1: return p
    assert len(p) >= a and p[-1]
    q = []
    for i in range(len(p)-a+1):
        q.append(p[i] - (p[i-1] if i else 0) + (q[i-a] if i>=a else 0))
    assert tint(q,a) == p, ("inexact division",a)
    return q

def ratio(p, fac):
    for a,v in sorted(fac.items()):
        for _ in range(v): p = tint(p,a)
    for a,v in sorted(fac.items(),reverse=True):
        for _ in range(-v): p = untint(p,a)
    return p

@cache
def ct_factors(r,k):
    f = Counter()
    for a in range(1,r):
        for j in range(1,k):
            f[k*a+j] += 1
            f[j] -= 1
    assert ratio([factorial(r)],f) == list(kernel(r,k)[(0,)*r])
    return f

def pack(p,b):
    v = 0
    for a in reversed(p): v = (v<<b)+a
    return v

def contract(r,m,k):
    n = r*m
    # The unsigned sum bounding the numerator's coefficient heights is
    # at most 2^(r(r-1)k) W_nu(1^r;1) <= 2^(r(r-1)k) r^n.
    b = 8*((r*(r-1)*k + (r-1).bit_length()*n + 2 + 7)//8)
    @cache
    def G(n,j):
        if j==0 or j==n: return 1
        if j>n-j: return G(n,n-j)
        return G(n-1,j) + (G(n-1,j-1) << ((n-j)*b))
    D = defaultdict(dict)
    for v,p in kernel(r,k).items():
        w = tuple(m+a for a in v)
        if w[-1]<0: continue
        x,y = w[-2:]
        s = x+y
        c = orbit(v)*pack(p,b)
        table = D[w[:-2]]
        for h in range(x,s+1):
            eta = (h,s-h)
            table[eta] = table.get(eta,0) + c*G(2*h-s,h-x)
    for j in range(2,r):
        E = defaultdict(dict)
        for prefix,table in D.items():
            parent = prefix[:-1]
            N = n-sum(parent)
            s = N-prefix[-1]
            into = E[parent]
            for nu in parts(N,j if j+1==r else j+1):
                if j+1==r: nu = nu+(0,)
                total = 0
                if j==2:
                    a,c,d = nu
                    for i in range(max(c,s-c),min(a,s-d)+1):
                        l = s-i
                        u = table.get((i,l))
                        if u:
                            total += (G(a-c,a-i)*G(c-d,c-l))*u
                else:
                    a,c,d,e = nu
                    for i in range(max(c,s-c-d),min(a,s-d-e)+1):
                        g = G(a-c,a-i)
                        sub = 0
                        for h in range(max(d,s-i-d),min(c,s-i-e)+1):
                            l = s-i-h
                            u = table.get((i,h,l))
                            if u:
                                sub += (G(c-d,c-h)*G(d-e,d-l))*u
                        total += g*sub
                if total: into[nu] = into.get(nu,0)+total
        D = E
    f = Counter(k*a+j for a in range(r) for j in range(1,m+1))
    f.subtract(ct_factors(r,k))
    out = {}
    for tau in parts(n,r-1):
        p = unpack(D[()].get(tau+(0,),0),b)
        assert all(c%factorial(r)==0 for c in p)
        out[tau] = ratio([c//factorial(r) for c in p],f) if any(p) else [0]
    G.cache_clear()
    return out

def stats(out):
    S = Counter()
    digest = sha256()
    for shape,p in sorted(out.items()):
        digest.update((str(shape)+":"+str(p)+"\n").encode())
        S["entries"]+=1
        S["negative"]+=sum(x<0 for x in p)
        S["positive"]+=sum(x>0 for x in p)
        if not any(p):
            S["zero"]+=1
            continue
        lo = next(i for i,c in enumerate(p) if c)
        S["gaps"]+=p[lo:].count(0)
        S["not_monic"]+=int(p[-1]!=1)
        S["low_not_one"]+=int(p[lo]!=1)
        S["max_degree"]=max(S["max_degree"],len(p)-1)
        if any(c<0 for c in p):
            print("CANDIDATE tau=muprime",shape,"degree,coefficient",
                  next((i,c) for i,c in enumerate(p) if c<0),flush=True)
    return dict(S),digest.hexdigest()[:20]
'''
(work/"rectscan.py").write_text(src)
from rectscan import contract, stats
from collections import Counter
start = time.monotonic()
for r in (3,4):
    for k in (2,3,4,6):
        S = Counter()
        for m in range(1,14//r+1):
            out = contract(r,m,k)
            s,_ = stats(out)
            S.update({a:b for a,b in s.items() if a!="max_degree"})
        print("baseline",r,k,dict(S),"seconds",round(time.monotonic()-start,2),flush=True)
out = contract(4,3,2)
print("baseline specimen r,m,k=4,3,2; tau=(5,4,3):",out[(5,4,3)],flush=True)
```
