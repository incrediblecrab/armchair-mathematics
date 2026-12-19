```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# At the first edge leaving the false-clone class in G-N[0], the
# predecessor y is a clone. Turn 11 leaves exactly one possible base
# mask for the successor q: all 16 base vertices except 0. With the
# fixed triangle vertex z it also forces yz=qz=0. Test the coexistence
# of these vertices, not just the two overlapping seed projections.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def add(G,t):
    return tuple(g|((t>>j&1)<<len(G)) for j,g in enumerate(G))+(t,)

def key(G,s):
    return sum((G[i]>>j&1)<<k for k,(i,j) in enumerate(combinations(s,2)))

def patterns(k):
    out = {}
    for p in permutations(range(6)):
        g = [0]*6
        for i,j in zip(p,p[1:]):
            g[i] |= 1<<j
            g[j] |= 1<<i
        m = tuple(g[i] & ((1<<k)-1) for i in range(k,6))
        if k==4:
            m += (g[4]>>5&1,)
        out.setdefault(key(g,range(k)),set()).add(m)
    return out

one,two = patterns(5),patterns(4)

def p6(G):
    def go(x,free,p):
        if len(p)==6:
            return p
        for j in bits(G[x]&free):
            q = go(j,free & ~G[x],p+(j,))
            if q:
                return q
    for x in range(len(G)):
        q = go(x,((1<<len(G))-1)^(1<<x),(x,))
        if q:
            return q

def make_types(G):
    n = len(G)
    cs = [[1,2,3,4],[n,-n]]
    for s in combinations(range(n),5):
        for (u,) in one.get(key(G,s),()):
            cs.append([-(j+1) if u>>i&1 else j+1 for i,j in enumerate(s)])
    T = []
    with Solver(name='g3',bootstrap_with=cs) as so:
        while so.solve():
            m = so.get_model()[:n]
            T.append(sum(1<<(j-1) for j in m if j>0))
            so.add_clause([-j for j in m])
    return sorted(T)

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
                    R,m = (E if e else Z),~g[w]
                    for i in bits(g[u]):
                        R[i] &= m

@lru_cache(None)
def pawmasks(ds):
    return tuple(m for m in range(8) if sorted([d+(m>>i&1) for i,d in enumerate(ds)]
                                               +[m.bit_count()])==[1,2,2,3])

def inspect(G,T,on,E,Z,active):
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
    marked,prom,H = [],set(),[]
    for k in (2,3,4,5,6):
        for s in combinations(range(n),k):
            h = sum(1<<j for j in s)
            ds = tuple((G[j]&h).bit_count() for j in s)
            sd = sorted(ds)
            cyc = k>=4 and sd==[2]*k and (k!=6 or not any(
                G[s[0]]&G[j]&h for j in bits(G[s[0]]&h)))
            if cyc:
                H.append(h)
            if k==3 or (k==4 and sd==[1,2,2,3]) or (k==6 and cyc):
                o,c = anti(h)
                if not o:
                    marked.append((h,c))
            if k==2:
                tr = active
            elif k==3 and pawmasks(ds):
                tr = 0
                gg = groups(s,on,active)
                for m in pawmasks(ds):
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
    hist = [pool.bit_count()]
    while True:
        bad = 0
        for h,c in marked:
            A = c&pool
            if not A:
                return None,('no antiwitness',tuple(bits(h))),hist
            for i in bits(pool & ~bad):
                if not (E[i]|Z[i]|1<<i)&A:
                    bad |= 1<<i
        for tr,c in prom:
            A = c&pool
            for i in bits(pool&tr&~bad):
                if not Z[i]&A:
                    bad |= 1<<i
        if not bad:
            break
        pool &= ~bad
        hist.append(pool.bit_count())
    A = [g|((col&pool)<<n) for g,col in zip(G,on)]+[t|((e&pool)<<n) for t,e in zip(T,E)]
    allv = old|(pool<<n)
    for v in range(n):
        live = allv & ~(N[v]|(on[v]<<n))
        roots = live&old
        for a in range(n):
            safe = live & ~(N[a]|(on[a]<<n))
            target = safe & ~old
            for h in H:
                if not h&~safe:
                    target |= h
            f = seen = target
            for depth in range(4):
                if not roots&~seen or not f:
                    break
                u = 0
                for i in bits(f):
                    u |= A[i]
                    if not roots&~seen&~u:
                        break
                f = live & u & ~seen
                seen |= f
            if roots&~seen:
                return None,('no reachable rim',(v,next(bits(roots&~seen)),a)),hist
    return pool,None,hist

D = (1,2,4,8,15)
b = sum(1<<d for d in D)
base = tuple(sum(1<<(i^t) for t in D) for i in range(16))
def image(m,p):
    return sum(1<<p[j] for j in bits(m))
def autos(G,T):
    index = {t:i for i,t in enumerate(T)}
    ans = []
    for lo in permutations((1,2)):
        for hi in permutations((4,8,15)):
            p = [0]
            for t in (lo+hi)[:4]:
                p += [i^t for i in p]
            p += list(range(16,len(G)))
            if all(image(g,p)==G[p[j]] for j,g in enumerate(G)):
                ans.append([index[image(t,p)] for t in T])
    return ans

def check(name,G,deadline):
    print('branch',name,'order',len(G),flush=True)
    path = p6(G)
    if path:
        print('  CLOSED by induced P6',path,flush=True)
        return 'closed'
    n = len(G)
    T = make_types(G)
    on = cols(T,n)
    U = (1<<len(T))-1
    E,Z = [U]*len(T),[U]*len(T)
    limit(G,on,U,E,Z,combinations(range(n),4))
    pool,err,hist = inspect(G,T,on,E,Z,U)
    print('  initial types',hist,'obstruction',err,flush=True)
    if err:
        return 'closed'
    ids = list(bits(pool))
    def compact(m):
        return sum(1<<i for i,j in enumerate(ids) if m>>j&1)
    E,Z = [compact(E[j]) for j in ids],[compact(Z[j]) for j in ids]
    T = [T[j] for j in ids]
    on = cols(T,n)
    sym = autos(G,T)
    d = len(T)
    pool = mask = (1<<d)-1
    tt = T+[t|(1<<n) for t in T]
    oo = [m|(m<<d) for m in on]+[mask<<d]
    subs = [s+(n,) for s in combinations(range(n),3)]
    def score(p,e,z):
        return p.bit_count(),sum((e[i]&p).bit_count() for i in bits(p)),sum((z[i]&p).bit_count() for i in bits(p))
    for rnd in range(6):
        en,zn = E.copy(),Z.copy()
        seen = gone = 0
        why = Counter()
        for i in bits(pool):
            if seen>>i&1:
                continue
            orb = sum(1<<j for j in {p[i] for p in sym})
            seen |= orb
            active = (Z[i]&pool)|((E[i]&pool)<<d)
            e = [((a|(a<<d))&active) for a in E]*2
            z = [((a|(a<<d))&active) for a in Z]*2
            child = add(G,T[i])
            limit(child,oo,active,e,z,subs)
            p,err,_ = inspect(child,tt,oo,e,z,active)
            if err:
                gone |= orb
                why[err[0]] += orb.bit_count()
            else:
                for a in sym:
                    en[a[i]] &= image(p>>d,a)
                    zn[a[i]] &= image(p&mask,a)
            if monotonic()>deadline:
                print('  partial anchor scan',seen.bit_count(),'/',pool.bit_count(),
                      'closed anchor types',gone.bit_count(),flush=True)
                break
        for rel in (en,zn):
            for i in bits(pool & ~gone):
                for j in bits(pool & ~gone & ~rel[i]):
                    rel[j] &= ~(1<<i)
        p,err,_ = inspect(G,T,on,en,zn,pool&~gone)
        if err:
            print('  CLOSED at round',rnd+1,err,'anchor failures',dict(why),flush=True)
            return 'closed'
        prev,next_ = score(pool,E,Z),score(p,en,zn)
        print('  round',rnd+1,prev,'->',next_,'anchor failures',dict(why),flush=True)
        if prev==next_ or monotonic()>deadline:
            return 'open'
        pool,E,Z = p,en,zn

start = monotonic()
# y=16 is an arbitrary clone adjacent to q=17. This first check, if
# closed, proves the clone-class component lemma even without a triangle.
G = add(add(base,b),65534|(1<<16))
s = check('off-clone successor, no triangle assumed',G,start+85)
if s!='closed':
    # On a branch with z adjacent to both 0 and starting clone x,
    # q cannot see x (apply the flag=1 lemma to x). q misses z,
    # as does y (apply both flag lemmas to y). Only xy remains free.
    for sign in (0,1):
        H = add(add(base,b),b|1|(1<<16))  # x=16,z=17
        H = add(H,b|(sign<<16))            # y=18
        H = add(H,65534|(1<<18))           # q=19
        print('enriched branch outcome',sign,check(('xy',sign),H,
              min(start+270,monotonic()+82)),flush=True)
print('elapsed',round(monotonic()-start,1),flush=True)
```
