```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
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

def patterns():
    tab = {}
    for p in permutations(range(6)):
        g = [0]*6
        for i,j in zip(p,p[1:]):
            g[i] |= 1<<j
            g[j] |= 1<<i
        tab.setdefault(key(g,range(4)),set()).add((g[4]&15,g[5]&15,g[4]>>5&1))
    return tab

two = patterns()
D = (1,2,4,8,15)
G = tuple(sum(1<<(i^t) for t in D) for i in range(16))
PP = []
for ar in permutations(D):
    p = [0]
    for t in ar[:4]:
        p += [i^t for i in p]
    PP.extend([[j^r for j in p] for r in range(16)])
# A degree-six type is N[j]. Swapping its vertex with j gives another
# marked Clebsch base with a dominating square avoiding j. A mismatch
# of incidences at j would change another surviving type's size by one.
# None of 6,8,12,16 differ by one. Thus such vertices are genuine true
# twins; deleting one preserves three-cop win/loss and contradicts minimality.
assert {img(6017,p) for p in PP}=={g|1<<j for j,g in enumerate(G)}
T = sorted({img(t,p) for p in PP for t in (6375,15615,65535)})
n = len(T)
ix = {t:i for i,t in enumerate(T)}
auts = [[ix[img(t,p)] for t in T] for p in PP]
U = (1<<n)-1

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

def add(G,t):
    return tuple(g|((t>>j&1)<<len(G)) for j,g in enumerate(G))+(t,)

@lru_cache(None)
def pm(ds):
    return tuple(m for m in range(8) if sorted([d+(m>>i&1) for i,d in enumerate(ds)]
                                               +[m.bit_count()])==[1,2,2,3])

class Context:
    def __init__(self,G,T,E,Z,active):
        self.G,self.T,self.E,self.Z,self.active = G,T,E,Z,active
        n = len(G)
        full = (1<<n)-1
        on = self.on = cols(T,n)
        N = self.N = [g|1<<j for j,g in enumerate(G)]
        @lru_cache(None)
        def anti(h):
            if not h:
                return full,active
            b = h&-h
            j = b.bit_length()-1
            o,e = anti(h^b)
            return o&~N[j],e&~on[j]
        marked,prom,H = set(),set(),[]
        for k in (2,3,4,5,6):
            for s in combinations(range(n),k):
                h = sum(1<<j for j in s)
                ds = tuple((G[j]&h).bit_count() for j in s)
                sd = sorted(ds)
                cyc = k>=4 and sd==[2]*k and (k!=6 or not any(G[s[0]]&G[j]&h for j in bits(G[s[0]]&h)))
                if cyc:
                    H.append(h)
                if k==3 or (k==4 and sd==[1,2,2,3]) or (k==6 and cyc):
                    o,c = anti(h)
                    if not o:
                        marked.add(c)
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
                o,c = anti(h)
                for j in bits(o):
                    tr &= on[j]
                if tr:
                    prom.add((tr,c))
        self.marked = marked
        self.requires = [[] for _ in T]
        for tr,c in prom:
            for i in bits(tr):
                self.requires[i].append(c & Z[i])
        self.A = [g|(m<<n) for g,m in zip(G,on)]+[t|(e<<n) for t,e in zip(T,E)]
        self.B = [(full&~g)|((active&~m)<<n) for g,m in zip(N,on)]+[
            (full&~t)|(z<<n) for t,z in zip(T,Z)]
        # Only seed components lacking their own witnessed hole need checking.
        self.obs = []
        for v in range(n):
            rem = full & ~N[v]
            while rem:
                x = next(bits(rem))
                comp = self.component(1<<x,rem)
                rem &= ~comp
                for a in range(n):
                    if not any(not h & ~(comp & ~N[a]) for h in H):
                        self.obs.append((v,x,a))

    def peel(self,p):
        p &= self.active
        while True:
            if any(not c&p for c in self.marked):
                return None
            bad = sum(1<<i for i in bits(p) if any(not c&p for c in self.requires[i]))
            if not bad:
                return p
            p &= ~bad

    def component(self,f,live):
        seen = f
        while f:
            r = 0
            for i in bits(f):
                r |= self.A[i]
                if not live & ~seen & ~r:
                    break
            f = live & r & ~seen
            seen |= f
        return seen

    @lru_cache(12000)
    def hole(self,s):
        def go(k,ds):
            if not ds:
                return True
            j = min(ds,key=lambda u:ds[u].bit_count())
            for q in bits(ds[j]):
                nxt = {u:m&(self.A[q] if (u-j)%k in (1,k-1) else self.B[q])
                       for u,m in ds.items() if u!=j}
                if all(nxt.values()) and go(k,nxt):
                    return True
            return False
        return bool(s) and any(go(k,{j:s for j in range(k)}) for k in (4,5,6))

    def rooted(self,p,ob):
        v,x,a = ob
        n = len(self.G)
        live = self.B[v] & (((1<<n)-1)|(p<<n))
        return self.hole(self.component(1<<x,live)&self.B[a])

start = monotonic()
on = cols(T,16)
E,Z = [U]*n,[U]*n
limit(G,on,U,E,Z,combinations(range(16),4))
def anchored(i,E,Z,pool):
    active = (Z[i]&pool)|((E[i]&pool)<<n)
    tt = T+[t|(1<<16) for t in T]
    e = [((a|(a<<n))&active) for a in E]*2
    z = [((a|(a<<n))&active) for a in Z]*2
    g = add(G,T[i])
    limit(g,cols(tt,17),active,e,z,(s+(16,) for s in combinations(range(16),3)))
    return Context(g,tt,e,z,active)
reps = sorted({min(a[i] for a in auts) for i in range(n)})
pool = U
for rnd in range(10):
    root = Context(G,T,E,Z,pool)
    p = root.peel(pool)
    if p is None:
        break
    en,zn = E.copy(),Z.copy()
    gone = 0
    for i in reps:
        if not (p>>i&1):
            continue
        ctx = anchored(i,E,Z,p)
        q = ctx.peel(ctx.active)
        orb = {a[i]:a for a in auts}
        if q is None:
            gone |= sum(1<<j for j in orb)
        else:
            for j,a in orb.items():
                en[j] &= img(q>>n,a)
                zn[j] &= img(q&U,a)
    for rel in (en,zn):
        for i in bits(p&~gone):
            for j in bits(p&~gone&~rel[i]):
                rel[j] &= ~(1<<i)
    new = p&~gone
    stats = (new.bit_count(),sum((en[i]&new).bit_count() for i in bits(new)),
             sum((zn[i]&new).bit_count() for i in bits(new)))
    print('preprocess',rnd+1,stats,flush=True)
    if new==pool and E==en and Z==zn:
        break
    E,Z,pool = en,zn,new
assert p is not None
root = Context(G,T,E,Z,pool)
reps = [i for i in reps if pool>>i&1]
contexts = {i:anchored(i,E,Z,pool) for i in reps}
images = {}
for i in reps:
    for a in auts:
        if a[i] not in images:
            inv = [0]*n
            for u,w in enumerate(a):
                inv[w] = u
            images[a[i]] = (i,a,inv)
print('canonical anchor contexts',[(T[i],contexts[i].active.bit_count(),
                                    len(contexts[i].obs)) for i in reps],flush=True)

# A presence profile has no cardinality bound on each type. Demand
# every rooted obligation also AFTER promoting each present type to a
# first/second guard or root. A type in the profile must still admit
# at least one sign relative to that specific promoted vertex.
def lift(profile,i):
    if i is None:
        return root.peel(profile)
    return contexts[i].peel(profile|(profile<<n))

def violation(profile,i):
    ctx = root if i is None else contexts[i]
    p = lift(profile,i)
    if p is None:
        return ('anti',)
    missing = profile & ~(p|(p>>n)) & ~(0 if i is None else 1<<i)
    if missing:
        return ('type',next(bits(missing)))
    for ob in ctx.obs:
        if not ctx.rooted(p,ob):
            return ('rooted',ob)
    return None

def still_bad(profile,i,why):
    p = lift(profile,i)
    if p is None:
        return True
    if why[0]=='anti':
        return False
    if why[0]=='type':
        return not ((p|(p>>n))>>why[1]&1)
    ctx = root if i is None else contexts[i]
    return not ctx.rooted(p,why[1])

cnf = [[-(j+1)] for j in bits(U&~pool)]
for i in bits(pool):
    for j in bits(pool & ((1<<i)-1) & ~(E[i]|Z[i])):
        cnf.append([-(i+1),-(j+1)])
cuts,counts = set(),Counter()
with Solver(name='g3',bootstrap_with=cnf) as so:
    so.add_clause([n,-n])
    for step in range(1000):
        if not so.solve():
            print('CLOSED marked Clebsch-square base: no joint profile.',
                  'iterations',step,'cuts',len(cuts),'kinds',dict(counts),flush=True)
            break
        profile = sum(1<<(j-1) for j in so.get_model() if 0<j<=n)
        for anchor in [None]+list(bits(profile)):
            if anchor is None:
                i,P = None,profile
            else:
                i,a,inv = images[anchor]
                P = img(profile,inv)
            why = violation(P,i)
            if why is not None:
                break
        else:
            print('RELAXATION OPEN joint profile',[T[j] for j in bits(profile)],
                  'iterations',step,'cuts',len(cuts),'kinds',dict(counts),flush=True)
            break
        for j in bits(pool&~P):
            if still_bad(P|(1<<j),i,why):
                P |= 1<<j
        positive = pool&~P
        neg = (0 if i is None else 1<<i) | (1<<why[1] if why[0]=='type' else 0)
        orbit = {(img(neg,a),img(positive,a)) for a in auts}
        for h,c in orbit-cuts:
            so.add_clause([-(j+1) for j in bits(h)]+[j+1 for j in bits(c)])
        assert orbit-cuts
        cuts |= orbit
        counts[why[0]] += 1
        if step<20 or step%20==0:
            print('cut',step,'anchor',None if i is None else T[i],why,
                  'alternatives',positive.bit_count(),'orbit',len(orbit),flush=True)
        if monotonic()-start>235:
            print('unfinished',step+1,'cuts',len(cuts),'kinds',dict(counts),flush=True)
            break
print('elapsed',round(monotonic()-start,1),flush=True)
```
