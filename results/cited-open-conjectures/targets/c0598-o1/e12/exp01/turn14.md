```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def img(m,p):
    return sum(1<<p[j] for j in bits(m))

def key(G,s):
    return sum((G[i]>>j&1)<<l for l,(i,j) in enumerate(combinations(s,2)))

def patterns(k):
    tab = {}
    for p in permutations(range(6)):
        g = [0]*6
        for i,j in zip(p,p[1:]):
            g[i] |= 1<<j
            g[j] |= 1<<i
        ms = tuple(g[i]&((1<<k)-1) for i in range(k,6))
        if k==4:
            ms += (g[4]>>5&1,)
        tab.setdefault(key(g,range(k)),set()).add(ms)
    return tab

one,two = patterns(5),patterns(4)
D = (1,2,4,8,15)
G = tuple(sum(1<<(i^t) for t in D) for i in range(16))
squares = {sum(1<<(r^x) for x in (0,d,e,d^e)) for r in range(16)
           for d,e in combinations(D,2)}
# All 40 squares were certified dominating in turn 13. Turn 12
# excludes a vertex inducing an open (false) clone of any base vertex.
T = [m for m in range(65536) if m not in G and all(m&h for h in squares)]
T = [m for m in T if all((sum((m>>j&1)<<i for i,j in enumerate(s)),) not in f
     for s,f in [])]  # remaining path constraints applied by bit columns below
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
                    R,allow = (E if e else Z),~g[w]
                    for i in bits(g[u]):
                        R[i] &= allow
on = cols(T,16)
U = (1<<len(T))-1
for s in combinations(range(16),5):
    f = one.get(key(G,s))
    if f:
        g = groups(s,on,U)
        for (u,) in f:
            U &= ~g[u]
T = [T[i] for i in bits(U)]
def add(G,t):
    return tuple(g|((t>>j&1)<<len(G)) for j,g in enumerate(G))+(t,)
@lru_cache(None)
def pm(ds):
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
            cyc6 = k==6 and sd==[2]*6 and not any(G[s[0]]&G[j]&h for j in bits(G[s[0]]&h))
            if k==3 or (k==4 and sd==[1,2,2,3]) or cyc6:
                o,c = anti(h)
                if not o:
                    marked.append(c)
            if k==2:
                tr = active
            elif k==3 and pm(ds):
                tr = 0
                g = groups(s,on,active)
                for m in pm(ds):
                    tr |= g[m]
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
        for c in marked:
            A = c&pool
            if not A:
                return None
            for i in bits(pool & ~bad):
                if not (E[i]|Z[i]|1<<i)&A:
                    bad |= 1<<i
        for tr,c in prom:
            A = c&pool
            for i in bits(pool&tr&~bad):
                if not Z[i]&A:
                    bad |= 1<<i
        if not bad:
            return pool
        pool &= ~bad

# The whole affine automorphism group can now be used: all forty
# dominating squares, rather than one square, are imposed.
PP = []
for ar in permutations(D):
    p = [0]
    for t in ar[:4]:
        p += [i^t for i in p]
    PP.extend([[j^r for j in p] for r in range(16)])
def compact(T,E,Z,U):
    ix = list(bits(U))
    def c(m):
        return sum(1<<j for j,i in enumerate(ix) if m>>i&1)
    return [T[i] for i in ix],[c(E[i]) for i in ix],[c(Z[i]) for i in ix]

start = monotonic()
U = (1<<len(T))-1
on = cols(T,16)
E,Z = [U]*len(T),[U]*len(T)
limit(G,on,U,E,Z,combinations(range(16),4))
pool = peel(G,on,E,Z,U)
T,E,Z = compact(T,E,Z,pool)
for rnd in range(8):
    n = len(T)
    U = (1<<n)-1
    on = cols(T,16)
    oo = [m|(m<<n) for m in on]+[U<<n]
    en,zn = E.copy(),Z.copy()
    ix = {t:i for i,t in enumerate(T)}
    # Only one relabeling per image of an anchor is needed: the
    # child filter is invariant under the entire anchor stabilizer.
    todo = set(T)
    gone = 0
    while todo:
        t = min(todo)
        orb = {img(t,p):p for p in PP}
        todo.difference_update(orb)
        i = ix[t]
        active = Z[i]|(E[i]<<n)
        e = [((a|(a<<n))&active) for a in E]*2
        z = [((a|(a<<n))&active) for a in Z]*2
        child = add(G,t)
        limit(child,oo,active,e,z,(s+(16,) for s in combinations(range(16),3)))
        survivors = peel(child,oo,e,z,active)
        if survivors is None:
            gone |= sum(1<<ix[u] for u in orb)
        else:
            yes = [T[j] for j in bits(survivors>>n)]
            no = [T[j] for j in bits(survivors&U)]
            for u,p in orb.items():
                en[ix[u]] &= sum(1<<ix[img(a,p)] for a in yes)
                zn[ix[u]] &= sum(1<<ix[img(a,p)] for a in no)
    # Replace i in the base by a true clone. The new base still has a
    # certified dominating square avoiding i. The other vertex must
    # still have a surviving type (and cannot be a false clone).
    alternate = Counter()
    for j in range(16):
        i = ix.get(G[j]|1<<j)
        if i is None:
            continue
        for q,t in enumerate(T):
            for rel,sign in ((en,1),(zn,0)):
                t1 = (t & ~(1<<j)) | (sign<<j)
                if t1 not in ix and rel[i]>>q&1:
                    rel[i] &= ~(1<<q)
                    alternate[sign] += 1
    for rel in (en,zn):
        for i in range(n):
            for j in bits(U & ~rel[i]):
                rel[j] &= ~(1<<i)
    pool = peel(G,on,en,zn,U&~gone)
    if pool is None:
        print('base closed in preprocessing',flush=True)
        break
    before = (n,sum(m.bit_count() for m in E),sum(m.bit_count() for m in Z))
    T,E,Z = compact(T,en,zn,pool)
    after = (len(T),sum(m.bit_count() for m in E),sum(m.bit_count() for m in Z))
    print('preprocess',rnd+1,before,'->',after,'base-swap deletions',dict(alternate),flush=True)
    if before==after:
        break

if pool is not None:
    ix = {t:i for i,t in enumerate(T)}
    todo = set(T)
    while todo:
        t = min(todo)
        orb = {img(t,p) for p in PP}
        todo.difference_update(orb)
        print('type orbit',t,len(orb),'degree into old base',t.bit_count())
    L = len(T)
    U = (1<<L)-1
    on = cols(T,16)
    A = [g|(m<<16) for g,m in zip(G,on)]+[t|(e<<16) for t,e in zip(T,E)]
    Z0 = [(65535&~(g|1<<i))|((U&~m)<<16) for i,(g,m) in enumerate(zip(G,on))]+[
        (65535&~t)|(z<<16) for t,z in zip(T,Z)]
    def hole(avail):
        def go(k,dom):
            if not dom:
                return True
            j = min(dom,key=lambda i:dom[i].bit_count())
            for q in bits(dom[j]):
                nxt = {u:m&(A[q] if (u-j)%k in (1,k-1) else Z0[q])
                       for u,m in dom.items() if u!=j}
                if all(nxt.values()) and go(k,nxt):
                    return True
            return False
        return any(go(k,{j:avail for j in range(k)}) for k in (4,5,6))
    def rooted(profile,v,x,a):
        live = Z0[v] & (65535|(profile<<16))
        f = seen = 1<<x
        while f:
            m = 0
            for j in bits(f):
                m |= A[j]
            f = live & m & ~seen
            seen |= f
        return hole(seen&Z0[a])

    # Necessary SAT constraints on which types can occur simultaneously.
    # No cap on multiplicities. The signed cycle test may reuse a type,
    # never an old vertex. Add cuts for failed rooted-hole obligations.
    cnf = []
    for i in range(L):
        for j in range(i):
            if not ((E[i]|Z[i])>>j&1):
                cnf.append([-(i+1),-(j+1)])
    for i,t in enumerate(T):
        for j,k in combinations(range(16),2):
            if (t|G[j]|G[k]|1<<j|1<<k)==65535:
                m = Z[i] & ~(on[j]|on[k])
                if not m>>i&1:
                    cnf.append([-(i+1)]+[q+1 for q in bits(m)])
    # Full base automorphism group lets each cut be transported.
    aut = [[ix[img(t,p)] for t in T] for p in PP]
    obs = [(v,x,a) for v in range(16) for x in range(16)
           if x!=v and not G[v]>>x&1 for a in range(16)]
    # Seed with all old-only failed obligations; finding a really
    # feasible abstract profile is harder than just passing them one by one.
    obs.sort(key=lambda q: rooted(0,*q))
    seenclauses = set()
    with Solver(name='g3',bootstrap_with=cnf) as so:
        for iteration in range(1000):
            if not so.solve():
                print('CLOSED: no joint type profile',iteration,'rooted cuts',
                      len(seenclauses),'elapsed',round(monotonic()-start,1),flush=True)
                break
            profile = sum(1<<(j-1) for j in so.get_model() if 0<j<=L)
            fail = next((q for q in obs if not rooted(profile,*q)),None)
            if fail is None:
                print('open relaxed joint profile',sorted(T[j] for j in bits(profile)),
                      'iterations',iteration,'rooted cuts',len(seenclauses),
                      'elapsed',round(monotonic()-start,1),flush=True)
                break
            # Monotone falsity on a maximal failing superset gives a valid
            # positive clause, even for completions with new connector vertices.
            for j in bits(U&~profile):
                bigger = profile|(1<<j)
                if not rooted(bigger,*fail):
                    profile = bigger
            cut = U ^ profile
            orbit = {img(cut,p) for p in aut}
            for h in orbit-seenclauses:
                so.add_clause([j+1 for j in bits(h)])
            seenclauses.update(orbit)
            if iteration<12:
                print('rooted fork',fail,'types',cut.bit_count(),'new orbit size',len(orbit),flush=True)
            if monotonic()-start>250:
                print('unfinished SAT cuts',iteration+1,len(seenclauses),flush=True)
                break
```
