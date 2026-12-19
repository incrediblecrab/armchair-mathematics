```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import factorial, prod

# If E has the proposed marking, E is right-invariant under the affine
# stabilizer K of {0,1}. Test necessary integral coset counts for E.
X = tuple(range(16))
def mul(a,b):
    return tuple(b[i] for i in a)

def closure(gens):
    G = [X]
    seen = {X}
    for a in G:
        for b in gens:
            c = mul(a,b)
            if c not in seen:
                seen.add(c)
                G.append(c)
    return G

def parts(n, m=16):
    if not n:
        yield ()
    for i in range(min(n,m),0,-1):
        for t in parts(n-i,i):
            yield (i,)+t

shapes = list(parts(16))
def content(s):
    return sum(k*(k-1)//2-i*k for i,k in enumerate(s))

zero = [s for s in shapes if content(s)==0]
def dominates(a,b):
    return all(sum(a[:i])>=sum(b[:i]) for i in range(1,len(b)+1))
safe = [s for s in shapes if not any(dominates(z,s) for z in zero)]
print("zero-content shapes:", zero)
print("Young shapes with forced counts:",len(safe))

def group_profiles(G,p):
    N = len(G)
    idx = {x:i for i,x in enumerate(G)}
    M = [[idx[mul(a,b)] for b in G] for a in G]
    inv = [r.index(0) for r in M]
    conj = [[M[M[inv[g]][s]][g] for s in range(N)] for g in range(N)]
    def bits(S):
        return sum(1<<s for s in S)
    def members(a):
        while a:
            b = a & -a
            yield b.bit_length()-1
            a ^= b
    stack = [1]
    seen = {1}
    profiles = {}
    while stack:
        A = stack.pop()
        U = tuple(members(A))
        todo = set(X)
        orb = []
        while todo:
            x = min(todo)
            O = {G[s][x] for s in U}
            orb.append(len(O))
            todo -= O
        orb = tuple(sorted(orb,reverse=True))
        key = (len(U),orb)
        profiles.setdefault(key,U)
        for g in range(1,N):
            if A>>g&1:
                continue
            gp = 0
            for _ in range(p):
                gp = M[gp][g]
            if not (A>>gp&1) or any(not (A>>conj[g][s]&1) for s in U):
                continue
            B = A
            v = g
            for _ in range(1,p):
                B |= bits(M[s][v] for s in U)
                v = M[v][g]
            if B in seen:
                continue
            V = tuple(members(B))
            seen.update(bits(conj[h][s] for s in V) for h in range(N))
            stack.append(B)
    return profiles,len(seen)

@lru_cache(None)
def fits(orb,bins):
    if not orb:
        return True
    x = orb[0]
    for i,b in enumerate(bins):
        if b<x or (i and b==bins[i-1]):
            continue
        r = list(bins)
        r[i] -= x
        if fits(orb[1:],tuple(sorted((v for v in r if v),reverse=True))):
            return True
    return False

syl2 = closure([tuple(x^1 for x in X)] + [
    tuple(x ^ (((x>>j)&1)<<i) for x in X)
    for i,j in combinations(range(4),2)])
# Order 3: send 2 -> 4 -> 6 -> 2, fixing the bits 1 and 8.
syl3 = closure([tuple((x&9) ^ (4 if x&2 else 0) ^ (6 if x&4 else 0) for x in X)])
assert (len(syl2),len(syl3)) == (128,3)
for p,G in [(2,syl2),(3,syl3)]:
    profiles,nsub = group_profiles(G,p)
    hits = []
    near = []
    for shape in safe:
        order = prod(factorial(i) for i in shape)
        assert order%240==0
        count = order//240
        for (q,orb),U in profiles.items():
            if fits(orb,shape):
                if count%q:
                    hits.append((shape,count,q,orb,tuple(G[s] for s in U)))
                elif (count//q)%p:
                    near.append((shape,q,orb,count//q))
    print("prime",p,"subgroups",nsub,"order/orbit profiles",len(profiles),
          "obstructions",len(hits),"sharp cases",len(near))
    if hits:
        print("first obstruction (Young shape, forced |E intersect P|, subgroup order, point orbit sizes, subgroup):",hits[0])
    print("first sharp cases:",near[:12])
print("edge stabilizer order",16*15*14*12*8//120,
      "reduced rows per parity",factorial(16)//(2*16*15*14*12*8*13))
```
