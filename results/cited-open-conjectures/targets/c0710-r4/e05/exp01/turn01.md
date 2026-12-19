```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="rudin53_"))
src = r'''
from functools import lru_cache
from math import gcd, prod, isqrt
from sympy import factorint, primerange

def insert(basis, x):
    while x:
        k = x.bit_length()-1
        if k not in basis:
            basis[k] = x
            return True
        x ^= basis[k]
    return False

@lru_cache(None)
def prime_factors(n):
    return tuple(map(int, factorint(abs(n))))

def val(n,p):
    assert n
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k

@lru_cache(maxsize=200000)
def loc(n,p):
    assert n
    if p == 0:
        return int(n < 0)
    k = val(n,p)
    u = n//p**k
    if p == 2:
        # Unit classes use coordinates for -1 and 5 modulo 8.
        return (k&1) | ({1:0,7:1,5:2,3:3}[u%8]<<1)
    return (k&1) | (int(pow(u%p,(p-1)//2,p)!=1)<<1)

def local_image(r,p):
    dim = 1 if p==0 else (3 if p==2 else 2)
    target = 1 if p==0 else (3 if p==2 else 2)
    b = {}
    for i,ri in enumerate(r):
        t = [ri-rj for rj in r]
        t[i] = prod(d for d in t if d)
        insert(b,loc(t[0],p) | (loc(t[1],p)<<dim))
    if len(b)<target and p:
        def try_x(n,den):
            t = [n-den*z for z in r]
            if 0 not in t:
                a,c,d = (loc(z,p) for z in t)
                # den is a square, so the three classes are unchanged.
                if a^c^d == 0:
                    insert(b,a | (c<<dim))
        for den in ([1,4,16] if p==2 else [1]):
            if len(b)==target: break
            depth=max(val(den*(a-c),p) for i,a in enumerate(r) for c in r[:i])
            for k in range(depth+4):
                if len(b)==target: break
                for ri in r:
                    if len(b)==target: break
                    for u in range(1,9 if p==2 else p):
                        if u%p:
                            try_x(den*ri+u*p**k,den)
                            if len(b)==target: break
    # E(Q_v)/2 has the stated dimension for full rational 2-torsion.
    # Never use an incomplete span as a local obstruction.
    assert len(b)==target,(r,p,b,target)
    return dim,tuple(b.values())

def descent(roots):
    r = tuple(sorted(roots))
    ps = sorted({2}.union(*(prime_factors(a-b) for i,a in enumerate(r) for b in r[:i])))
    gen = [-1]+ps
    n = len(gen)
    constraints = {}
    trace = []
    for p in [0]+ps:
        dim,image = local_image(r,p)
        col = [loc(z,p) for z in gen]
        col += [z<<dim for z in col]
        for h in range(1,1<<(2*dim)):
            if all((h&v).bit_count()%2==0 for v in image):
                row=sum(((h&v).bit_count()%2)<<j for j,v in enumerate(col))
                insert(constraints,row)
        trace.append(len(constraints))
    return 2*n-len(constraints)-2, (2*n,tuple([0]+ps),tuple(trace))

def tors_bound(roots):
    g=0
    witness=[]
    for p in primerange(3,350):
        p=int(p)
        r=[v%p for v in roots]
        if len(set(r))<3: continue
        sq={t*t%p for t in range(1,p)}
        cnt=1
        for x in range(p):
            y2=prod(x-v for v in r)%p
            cnt += 1 if y2==0 else 2*int(y2 in sq)
        new=gcd(g,cnt)
        if new!=g:
            witness.append((p,cnt))
            g=new
        if g==4: break
    return g,tuple(witness)

def mirror_curves(i):
    r=((26-i)**2,625,676)
    return r,tuple(-prod(r)//t for t in r)
'''
(work/"ell.py").write_text(src)
exec(src)
print("WORK",work)
print("i  direct(rank_upper,torsion_bound)  reciprocal(rank_upper,torsion_bound)")
zeros=[]
for i in range(2,26):
    out=[]
    for label,r in zip(("direct","reciprocal"),mirror_curves(i)):
        bound,trace=descent(r)
        tor,w=tors_bound(r)
        out.append((bound,tor))
        if bound==0:
            zeros.append((i,label,trace,w))
    print(i,*out)
print("Rank-zero certificates: i, quotient, (global bits, places [0=infinity], cumulative ranks), good reduction witnesses")
for v in zeros: print(*v)
print("Benchmark indices", [k for k in range(53) if isqrt(1+24*k)**2==1+24*k])
```
