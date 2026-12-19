```python
from itertools import combinations
from functools import lru_cache
from random import Random
from time import monotonic

# Seven macro-blocks of length q. Endpoint positions may move independently:
# D at (a,r) uses shape R[r] on exceptional layers 0 <= r < h, and Q otherwise.
# Test arbitrary selected shifts, not just shifts near the seven-point grid.
rng = Random(749003)
start = monotonic()
deadline = start + 260

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def rot(x,t,n):
    return ((x << t) | (x >> (n-t))) & ((1 << n)-1)

def rank(xs):
    piv = {}
    for x in xs:
        while x and x.bit_length() in piv:
            x ^= piv[x.bit_length()]
        if x:
            piv[x.bit_length()] = x
    return len(piv)

def fullrank(n,D,col):
    d = D.bit_count()
    return len(col) == n and all(0 <= v < 1<<d for v in col) and all(
        rank(col[i] for i in bits(rot(D,t,n))) == d for t in range(n))

def dual(n,D,col):
    fixed = list(bits(D))
    out = [0]*n
    for j,i in enumerate(bits(((1<<n)-1)^D)):
        out[i] = 1<<j
        for b in bits(col[i]):
            out[fixed[b]] |= 1<<j
    return out

@lru_cache(maxsize=2048)
def certificate(n,D):
    full = (1<<n)-1
    Q = D if D.bit_count()*2 <= n else full ^ D
    fixed = list(bits(Q))
    rest = list(bits(full ^ Q))
    d = len(fixed)
    shifts = sorted({rot(Q,t,n) for t in range(n)})
    inc = [[j for j,s in enumerate(shifts) if s>>i&1] for i in range(n)]
    ini = [[1<<k for k,i in enumerate(fixed) if not s>>i&1] for s in shifts]
    for trial in range(100):
        if monotonic() > deadline:
            raise TimeoutError
        normals = ini.copy()
        col = [0]*n
        for j,i in enumerate(fixed):
            col[i] = 1<<j
        rng.shuffle(rest)
        for i in rest:
            groups = sorted((normals[j] for j in inc[i]),key=len)
            eq = {}
            for g in groups:
                if len(g) != 1:
                    break
                a = 2*g[0]+1
                while a > 1 and a.bit_length() in eq:
                    a ^= eq[a.bit_length()]
                if a == 1:
                    break
                if a:
                    eq[a.bit_length()] = a
            if len(groups) and len(g) == 1 and a == 1:
                break
            equations = sorted(eq.values(),key=int.bit_length)
            for _ in range(30):
                z = 2*rng.getrandbits(d)+1
                for a in equations:
                    if (a&z).bit_count()%2:
                        z ^= 1<<(a.bit_length()-1)
                x = z>>1
                if all(any((b&x).bit_count()%2 for b in g) for g in groups):
                    break
            else:
                break
            col[i] = x
            for j in inc[i]:
                g = normals[j]
                u = next(b for b in g if (b&x).bit_count()%2)
                normals[j] = [b^u if (b&x).bit_count()%2 else b for b in g if b != u]
        else:
            assert fullrank(n,Q,col)
            if Q != D:
                col = dual(n,Q,col)
                assert fullrank(n,D,col)
            return tuple(col)
    return None

def expand(A,q):
    h = len(A)-1
    return sum(1<<(a*q+r) for r in range(q) for a in bits(A[min(r,h)]))

def template(m,h):
    return tuple(sum(((m>>(a*(h+1)+r))&1)<<a for a in range(7)) for r in range(h+1))

def shapes(h):
    n = 7*(h+1)
    out = set()
    for k in (0,2,4,6):
        for ends in combinations(range(n),k):
            x = sum(1<<i for i in ends)
            m = 0
            for i in range(n):
                if ((x>>i)&1) ^ ((m>>max(i-1,0))&1):
                    m |= 1<<i
            out.add(template(m,h))
            out.add(template(((1<<n)-1)^m,h))
    return sorted(out)

def equiv(A):
    h = len(A)-1
    def reverse(m,offset):
        return sum(1<<((offset-i)%7) for i in bits(m))
    # Reflection x -> h-1-x reverses exceptional layers; ordinary
    # layers reflect into the preceding macro-block.
    reflected = tuple(reverse(m,0) for m in reversed(A[:h]))+(reverse(A[-1],-1),)
    return min(tuple(rot(m,j,7)^c for m in a)
               for a in (A,reflected) for j in range(7) for c in (0,127))

def compressed_identity(A,q,T):
    h = len(A)-1
    D = expand(A,q)
    hot = sorted({(t+u)%q for t in T for u in range(h)})
    p = len(hot)
    loc = {r:i for i,r in enumerate(hot)}
    core = expand(A,p)
    for t in T:
        j,s = divmod(t,q)
        trans = rot(D,t,7*q)
        small = rot(core,j*p+loc[s],7*p)
        assert all(((trans>>(a*q+r))&1) == ((small>>(a*p+i))&1)
                   for i,r in enumerate(hot) for a in range(7))
        for r in set(range(q))-set(hot):
            layer = sum(((trans>>(a*q+r))&1)<<a for a in range(7))
            assert layer == rot(A[-1],(j+(r<s))%7,7)
    assert D.bit_count() == core.bit_count()+(q-p)*A[-1].bit_count()
    return p

def run():
    assert all(certificate(7,D) is not None for D in range(128))
    batches = {}
    for h in (1,2):
        allshapes = shapes(h)
        # One exceptional layer: every allowed template. Two exceptional
        # layers: perturb the Fano bulk shape P, with at most three runs.
        group = [a for a in allshapes if h == 1 or a[-1] == 11]
        reps = sorted({equiv(a) for a in group})
        batches[h] = reps
        for a in rng.sample(group,60):
            q = rng.randrange(12,65)
            compressed_identity(a,q,rng.sample(range(7*q),9))
        print("h",h,"templates",len(group),"classes",len(reps),
              "direct compression checks",60,flush=True)
    jobs = [(1,p) for p in range(1,10)]+[(2,p) for p in range(2,19)]
    for h,p in jobs:
        targets = {expand(a,p) for a in batches[h]}
        done = 0
        failed = []
        try:
            for D in sorted(targets):
                col = certificate(7*p,D)
                if col is None:
                    failed.append(D)
                else:
                    done += 1
        except TimeoutError:
            print("partial h,p",h,p,"distinct cores",len(targets),"certified",done,
                  "failed",len(failed),"sec",round(monotonic()-start,1),flush=True)
            return
        print("complete h,p",h,p,"distinct cores",len(targets),"certified",done,
              "failed",len(failed),"first failed",failed[:3],
              "sec",round(monotonic()-start,1),flush=True)

run()
```
