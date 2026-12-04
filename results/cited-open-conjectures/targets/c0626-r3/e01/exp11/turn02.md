```python
from itertools import product
from functools import reduce, lru_cache
from operator import xor

# Put L=q/8. A solution modulo 8 lifts by taking L copies of each
# selected packet subset and L copies of each selected tail term.
# Floor the six capacities separately. At least four packets survive,
# and floor(h/L) + sum_j floor(t_j/L) >= 12 since h+sum(t_j)=16L.
K = 24
ALL = (1 << (8*(K+1))) - 1
LOW = [ALL//255*((1 << (8-z))-1) for z in range(8)]

def shift(v,d,z):
    return ((((v & LOW[z]) << z) | ((v & (ALL ^ LOW[z])) >> (8-z))) << (8*d)) & ALL

def pairs(v):
    while v:
        b = v & -v
        yield divmod(b.bit_length()-1,8)
        v ^= b

def conv(a,b):
    if a.bit_count() < b.bit_count():
        a,b = b,a
    out = 0
    for d,z in pairs(b):
        out |= shift(a,d,z)
    return out

def minimal(reps):
    kept = {}
    for v in sorted(reps,key=int.bit_count):
        if not any((u & v) == u for u in kept):
            kept[v] = reps[v]
    return kept

def packet(m):
    subsets = [I for mask in range(1<<m)
               if not reduce(xor,(i+1 for i in range(m) if mask>>i&1),0)
               for I in [tuple(i for i in range(m) if mask>>i&1)]]
    reps = {}
    for a in product(range(4),repeat=m):
        v = 0
        for I in subsets:
            v |= 1 << (8*len(I)+sum(a[i] for i in I)%8)
        reps.setdefault(v,a)
    reps = minimal(reps)
    levels = [{1:None}]
    cur = {v:1 for v in reps}
    for _ in range(5):
        cur = {v:conv(w,v) for v,w in cur.items()}
        levels.append(minimal({w:reps[v] for v,w in cur.items()}))
    return levels

@lru_cache(None)
def tails(n):
    reps = {}
    for a in range(n+1):
        for b in range(n-a+1):
            for c in range(n-a-b+1):
                t = (a,b,c,n-a-b-c)
                w = 1
                for z,m in enumerate(t):
                    for _ in range(m):
                        w |= shift(w,1,z)
                v = sum(1 << (8*(K-d)+(-z)%8) for d,z in pairs(w))
                reps.setdefault(v,t)
    return minimal(reps)

F,P = packet(7),packet(6)
for f,p in [(f,4-f) for f in range(5)]+[(5,0)]:
    C = minimal({conv(x,y):(a,b) for x,a in F[f].items() for y,b in P[p].items()})
    for n in range(12-f,17-f):
        T = tails(n)
        bad = [(w,v) for w in C for v in T if not w&v]
        print("floored full,punctured,tail:",f,p,n,"minimal profiles:",len(C),len(T),
              "failing profile pairs:",len(bad),flush=True)
        if not bad:
            break
        if n == 12-f:
            for w,v in bad[:3]:
                print("  failed small core (not a counterexample):",C[w],T[v])
```
