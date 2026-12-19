```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from pysat.solvers import Solver
from time import monotonic

# Drop both extra vertices from the 18-vertex seed. Can the rooted-hole
# test close the entire marked Clebsch square, irrespective of how a
# triangle meets it? First decide exactly which translated squares must
# also dominate, so the turn-12 false-clone exclusion can be transported.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def image(m,p):
    return sum(1<<p[j] for j in bits(m))

def key(G,s):
    return sum((G[i]>>j&1)<<k for k,(i,j) in enumerate(combinations(s,2)))

def patterns(k):
    out = {}
    for p in permutations(range(6)):
        A = [0]*6
        for i,j in zip(p,p[1:]):
            A[i] |= 1<<j
            A[j] |= 1<<i
        m = tuple(A[i]&((1<<k)-1) for i in range(k,6))
        if k==4:
            m += (A[4]>>5&1,)
        out.setdefault(key(A,range(k)),set()).add(m)
    return out

one,two = patterns(5),patterns(4)
D = (1,2,4,8,15)
G = tuple(sum(1<<(j^d) for d in D) for j in range(16))
cs = [[1,2,3,4],[16,-16]]
for s in combinations(range(16),5):
    for (m,) in one.get(key(G,s),()):
        cs.append([-(j+1) if m>>i&1 else j+1 for i,j in enumerate(s)])
T = []
with Solver(name='g3', bootstrap_with=cs) as so:
    while so.solve():
        m = so.get_model()[:16]
        T.append(sum(1<<(j-1) for j in m if j>0))
        so.add_clause([-j for j in m])
T.sort()
U = (1<<len(T))-1

def cols(T,n):
    return [sum(1<<i for i,t in enumerate(T) if t>>j&1) for j in range(n)]

def groups(s,on,U):
    g = [U]
    for j in s:
        g = [u&~on[j] for u in g]+[u&on[j] for u in g]
    return g

def limit(G,on,U,E,Z,subs):
    for s in subs:
        f = two.get(key(G,s))
        if f:
            g = groups(s,on,U)
            for u,w,e in f:
                if g[w]:
                    rel,allow = (E if e else Z),~g[w]
                    for i in bits(g[u]):
                        rel[i] &= allow

@lru_cache(None)
def paw(ds):
    return tuple(m for m in range(8) if sorted([d+(m>>i&1) for i,d in enumerate(ds)]
                                               +[m.bit_count()])==[1,2,2,3])

def peel(G,on,E,Z,active):
    n = len(G)
    old = (1<<n)-1
    N = [g|1<<j for j,g in enumerate(G)]
    @lru_cache(None)
    def anti(h):
        if not h:
            return old,active
        b = h&-h
        j = b.bit_length()-1
        o,e = anti(h^b)
        return o&~N[j],e&~on[j]
    marked,prom = [],set()
    for k in (2,3,4,5,6):
        for s in combinations(range(n),k):
            h = sum(1<<j for j in s)
            ds = tuple((G[j]&h).bit_count() for j in s)
            sd = sorted(ds)
            cyc6 = k==6 and sd==[2]*6 and not any(
                G[s[0]]&G[j]&h for j in bits(G[s[0]]&h))
            if k==3 or (k==4 and sd==[1,2,2,3]) or cyc6:
                o,c = anti(h)
                if not o:
                    marked.append((h,c))
            if k==2:
                tr = active
            elif k==3 and paw(ds):
                tr = 0
                gg = groups(s,on,active)
                for m in paw(ds):
                    tr |= gg[m]
            elif k==5 and sd==[1,1,2,2,2]:
                i,j = (j for j,d in zip(s,ds) if d==1)
                if G[i]>>j&1:
                    continue
                tr = active
                for j,d in zip(s,ds):
                    tr &= on[j] if d==1 else ~on[j]
            else:
                continue
            if tr:
                o,c = anti(h)
                for j in bits(o):
                    tr &= on[j]
                if tr:
                    prom.add((tr,c))
    pool = active
    while True:
        bad = 0
        for h,c in marked:
            A = c&pool
            if not A:
                return None,tuple(bits(h))
            for i in bits(pool & ~bad):
                if not (E[i]|Z[i]|1<<i)&A:
                    bad |= 1<<i
        for tr,c in prom:
            A = c&pool
            for i in bits(pool&tr&~bad):
                if not Z[i]&A:
                    bad |= 1<<i
        if not bad:
            return pool,None
        pool &= ~bad

def add(G,t):
    return tuple(g|((t>>j&1)<<len(G)) for j,g in enumerate(G))+(t,)

start = monotonic()
on = cols(T,16)
E,Z = [U]*len(T),[U]*len(T)
limit(G,on,U,E,Z,combinations(range(16),4))
pool,err = peel(G,on,E,Z,U)
assert err is None
print('one-vertex types, after antiwitness peeling',len(T),pool.bit_count(),flush=True)
B = (0,1,2,3)
squares = {sum(1<<(r^x) for x in (0,d,e,d^e)) for r in range(16)
           for d,e in combinations(D,2)}
def certified_squares(T,pool):
    return [h for h in sorted(squares) if all(T[i]&h for i in bits(pool))]
forced = certified_squares(T,pool)
covered = set(i for h in forced for i in bits(h))
print('certified dominating squares',len(forced),'/',len(squares),
      'vertices eligible for turn-12 exclusion',sorted(covered),flush=True)
pool &= ~sum(1<<i for i in bits(pool) if T[i] in {G[j] for j in covered})
ids = list(bits(pool))
def compact(m):
    return sum(1<<i for i,j in enumerate(ids) if m>>j&1)
E,Z = [compact(E[j]) for j in ids],[compact(Z[j]) for j in ids]
T = [T[j] for j in ids]
on = cols(T,16)
index = {t:i for i,t in enumerate(T)}
Auts = []
for low in permutations((1,2)):
    for high in permutations((4,8,15)):
        pp = [0]
        for t in (low+high)[:4]:
            pp += [i^t for i in pp]
        for b in B:
            p = [i^b for i in pp]
            assert all(image(g,p)==G[p[j]] for j,g in enumerate(G))
            Auts.append([index[image(t,p)] for t in T])
d = len(T)
pool = mask = (1<<d)-1
oo = [m|(m<<d) for m in on]+[mask<<d]
subs = [s+(16,) for s in combinations(range(16),3)]
for rnd in range(5):
    en,zn = E.copy(),Z.copy()
    gone = seen = 0
    for i in bits(pool):
        if seen>>i&1:
            continue
        orb = sum(1<<j for j in {p[i] for p in Auts})
        seen |= orb
        active = (Z[i]&pool)|((E[i]&pool)<<d)
        e = [((a|(a<<d))&active) for a in E]*2
        z = [((a|(a<<d))&active) for a in Z]*2
        child = add(G,T[i])
        limit(child,oo,active,e,z,subs)
        survivors,err = peel(child,oo,e,z,active)
        if err:
            gone |= orb
        else:
            for a in Auts:
                en[a[i]] &= image(survivors>>d,a)
                zn[a[i]] &= image(survivors&mask,a)
    for rel in (en,zn):
        for i in bits(pool&~gone):
            for j in bits(pool&~gone&~rel[i]):
                rel[j] &= ~(1<<i)
    p,err = peel(G,on,en,zn,pool&~gone)
    if err:
        print('CLOSED: permanent guard set',err,flush=True)
        pool = 0
        break
    forced = certified_squares(T,p)
    covered = {i for h in forced for i in bits(h)}
    p &= ~sum(1<<i for i in bits(p) if T[i] in {G[j] for j in covered})
    def score(p,e,z):
        return p.bit_count(),sum((e[i]&p).bit_count() for i in bits(p)),sum((z[i]&p).bit_count() for i in bits(p))
    before,after = score(pool,E,Z),score(p,en,zn)
    print('singleton round',rnd+1,before,'->',after,'forced squares',len(forced),flush=True)
    E,Z,pool = en,zn,p
    if before==after:
        break

if pool:
    old = 65535
    classes = list(range(16))+[16+i for i in bits(pool)]
    allv = old|(pool<<16)
    A = [g|((col&pool)<<16) for g,col in zip(G,on)]+[t|((e&pool)<<16) for t,e in zip(T,E)]
    Z0 = [(old&~(g|1<<i))|((pool&~col)<<16) for i,(g,col) in enumerate(zip(G,on))]+[
        (old&~t)|((z&pool)<<16) for t,z in zip(T,Z)]
    print('surviving types by number of base neighbors',
          sorted(Counter(T[i].bit_count() for i in bits(pool)).items()),flush=True)
    # Test every possible signed C4,C5,C6 pattern in each residual
    # component of the type graph. Repeated exterior types can denote
    # different real vertices. Old vertices, unlike types, cannot repeat.
    def hole(available,k):
        def go(dom):
            if not dom:
                return ()
            j = min(dom,key=lambda i:dom[i].bit_count())
            options = dom[j]
            for t in bits(options):
                nxt = {u:q & (A[t] if (u-j)%k in (1,k-1) else Z0[t])
                       for u,q in dom.items() if u!=j}
                if all(nxt.values()):
                    r = go(nxt)
                    if r is not None:
                        return ((j,t),)+r
            return None
        return go({i:available for i in range(k)})
    failures = []
    audit = Counter()
    for v in range(16):
        live = Z0[v]&allv
        rem = live & old
        while rem:
            x = next(bits(rem))
            f = comp = 1<<x
            while f:
                nbr = 0
                for j in bits(f):
                    nbr |= A[j]
                f = live & nbr & ~comp
                comp |= f
            rem &= ~comp
            for a in range(16):
                avail = comp & Z0[a]
                h = next((w for k in (4,5,6) if (w:=hole(avail,k)) is not None),None)
                audit[h is not None] += 1
                if h is None:
                    failures.append((v,x,a,(avail&old).bit_count(),(avail>>16).bit_count()))
    print('component/guard checks',dict(audit),'first impossible residual holes',failures[:12],
          'elapsed',round(monotonic()-start,1),flush=True)
```
