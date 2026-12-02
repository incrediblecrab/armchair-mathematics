```python
import tempfile, pathlib, sys, time, pickle
work = pathlib.Path(tempfile.mkdtemp(prefix="offset_chow_", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
from functools import cache, lru_cache, reduce
from collections import Counter
from math import gcd, comb
import numpy as np

def bits(m):
    while m:
        z = m & -m
        yield z
        m ^= z

def points(m):
    return tuple(z.bit_length() for z in bits(m))

def mask(ps):
    return sum(1 << (p-1) for p in ps)

def subsets(m):
    a = m
    while True:
        yield a
        if not a: break
        a = (a-1) & m

@lru_cache(180000)
def rank(m):
    basis = {}
    for p in points(m):
        while p and p.bit_length() in basis:
            p ^= basis[p.bit_length()]
        if p: basis[p.bit_length()] = p
    return len(basis)

class Group:
    def __init__(self,n):
        p = (1<<n)-1
        images = [(0,)]
        for _ in range(n):
            images = [a + tuple(v^x for x in a) for a in images
                      for v in range(1,p+1) if v not in a]
        perm = np.array([a[1:] for a in images],dtype=np.uint8).reshape(len(images),p)
        if p: perm -= 1
        idx = {row.tobytes():i for i,row in enumerate(perm)}
        inv = np.array([idx[row.tobytes()] for row in np.argsort(perm,axis=1).astype(np.uint8)])
        unit = 1 << perm.astype(np.uint16)
        def lut(i,j):
            arr = np.zeros((len(images),1<<(j-i)),dtype=np.uint16)
            for k in range(i,j):
                h = 1<<(k-i)
                arr[:,h:2*h] = arr[:,:h] | unit[:,k,None]
            return arr
        self.cut = min(8,p)
        self.lo = lut(0,self.cut)
        self.hi = lut(self.cut,p)
        self.lowmask = (1<<self.cut)-1
        self.srep = np.full(1<<p,-1,dtype=np.int32)
        self.sback = self.srep.copy()
        self.trep = {}
        self.tback = {}
        self.stab = {}
        self.pairs = []
        allg = np.arange(len(perm))
        for s in range(1<<p):
            if self.srep[s]>=0: continue
            im = self.act(allg,s)
            vs,ii = np.unique(im,return_index=True)
            self.srep[vs] = s
            self.sback[vs] = inv[ii]
            st = self.stab[s] = allg[im==s]
            tr = self.trep[s] = np.full(1<<p,-1,dtype=np.int32)
            tb = self.tback[s] = tr.copy()
            for t in subsets(((1<<p)-1)^s):
                if tr[t]>=0: continue
                it = self.act(st,t)
                vt,jj = np.unique(it,return_index=True)
                tr[vt] = t
                tb[vt] = inv[st[jj]]
                self.pairs.append((s,t))
    def act(self,g,m):
        return self.lo[g,m & self.lowmask] | self.hi[g,m >> self.cut]
    def normalize(self,s,t):
        i = int(self.sback[s])
        s = int(self.srep[s])
        t = int(self.act(i,t))
        return s,int(self.trep[s][t]),i,int(self.tback[s][t])

GL = [Group(n) for n in range(5)]
lin = [mask(p for p in range(1,16) if (p & (1<<i)).bit_count()%2) for i in range(4)]

@cache
def pivots(t):
    basis = {}
    for a in lin:
        v = a & t
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v: basis[v.bit_length()] = v
    return tuple((1<<(k-1),basis[k]) for k in sorted(basis,reverse=True))

def reduce_label(t,b):
    for p,v in pivots(t):
        if b&p: b ^= v
    return b

@cache
def labelmap(s,t):
    g = GL[4]
    st = g.stab[s]
    st = st[g.act(st,t)==t]
    free = t ^ sum(p for p,v in pivots(t))
    out = {}
    for b in subsets(free):
        if b in out: continue
        im = g.act(st,b)
        for p,v in pivots(t):
            im = np.where((im&p)!=0,im^v,im)
        orb = list(map(int,np.unique(im)))
        least = min(orb)
        for a in orb: out[a] = least
    assert len(out) == 1<<(t.bit_count()-rank(t))
    return out

@lru_cache(250000)
def canon(n,a,b):
    if n<=4:
        s,t,_,_ = GL[n].normalize(a,b)
        return n,s,t
    s = a & 32767
    assert a == s | (s<<16)
    lab = b>>16
    t = (b&32767) | lab
    assert b == (t^lab) | (lab<<16)
    s,t,i,j = GL[4].normalize(s,t)
    lab = int(GL[4].act(j,int(GL[4].act(i,lab))))
    lab = labelmap(s,t)[reduce_label(t,lab)]
    return n,s|(s<<16),(t^lab)|(lab<<16)

def lift(s,t,b):
    return canon(5,s|(s<<16),(t^b)|(b<<16))

def charts(n):
    p = (1<<n)-1
    cur = {0:(0,)}
    allspaces = {}
    for w in range(n+1):
        allspaces.update(cur)
        if w==n: break
        nxt = {}
        for u,im in cur.items():
            for v in range(1,p+1):
                if u & (1<<(v-1)): continue
                coset = tuple(x^v for x in im)
                uu = u | mask(coset)
                if uu not in nxt: nxt[uu] = im+coset
        cur = nxt
    allspaces[(1<<p)-1] = tuple(range(p+1))
    return {u:(len(im).bit_length()-1,
               {1<<(v-1):1<<(j-1) for j,v in enumerate(im) if j})
            for u,im in allspaces.items()}

spaces = [charts(n) for n in range(6)]
@lru_cache(180000)
def chart(n,u,m):
    tab = spaces[n][u][1]
    return sum(tab[z] for z in bits(m))

MAXH = 12
@lru_cache(55000)
def kernels(n,b):
    # In a map into a space of cardinality q, all maps killing C
    # number q^(n-dim C). Invert on spans of subsets of the thin points.
    flats = [(w,b&u) for u,(w,_) in spaces[n].items() if rank(b&u)==w]
    exact = []
    out = []
    for w,bb in sorted(flats,reverse=True):
        co = [0]*(n+1)
        co[n-w] = 1
        for cc,old in exact:
            if bb & ~cc == 0:
                for k,v in enumerate(old): co[k] -= v
        exact.append((bb,co))
        vals = tuple(sum(v<<(k*j) for k,v in enumerate(co)) for j in range(MAXH+1))
        assert min(vals)>=0
        out.append((bb,vals))
    return out

@lru_cache(60000)
def rules(state):
    n,a,b = state
    profiles = Counter()
    for u,(w,_) in spaces[n].items():
        aa,bb = a&u,b&u
        if rank(aa|bb)!=w: continue
        if w==n:
            profiles[state] += 1
        else:
            profiles[canon(w,chart(n,u,aa),chart(n,u,bb))] += 1
    edges = {}
    for (w,aa,bb),mult in profiles.items():
        for surv,vals in kernels(w,bb):
            if rank(aa|surv)!=w: continue
            ch = canon(w,aa,surv)
            row = edges.setdefault(ch,[0]*(MAXH+1))
            for j,v in enumerate(vals): row[j] += mult*v
    return tuple(edges.items())

G = [[1]]
for h in range(1,MAXH+1):
    old = G[-1]
    G.append([1]+[old[i-1]+(old[i]<<i) for i in range(1,h)]+[1])

# Geometric lattice flag h-numbers count EL chains. F*(1),H*(1)
# are at most 2^r times the number of ambient complete binary flags,
# hence < 2^152 for r<=16. Packing in base 2^160 is exact.
P = 160
X = 1<<P

@lru_cache(220000)
def FH(h,state):
    n,a,b = state
    r = h+n
    if not r: return 1,1
    assert (not h or a) and rank(a|b)==n and r<=16
    sums = [0]*(r+1)
    for ch,vals in rules(state):
        w,aa,_ = ch
        for i in range((h if aa else 0)+1):
            m = vals[h-i]
            if not m: continue
            e = r-w-i
            if not e:
                assert ch==state and m==1
                continue
            sums[e] += G[h][i]*m*FH(i,ch)[0]
    num = tail = 0
    for e in range(1,r+1):
        z = -sums[e] if e%2 else sums[e]
        num += z - (z<<(P*(e+1)))
        tail += z<<(P*e)
    f,rem = divmod(num,X-1)
    assert not rem
    return f,f+tail

def gamma(h,state):
    r = h+state[0]
    v = FH(h,state)[1]
    H = [(v>>(P*i)) & (X-1) for i in range(r)]
    assert v>>(P*r)==0 and H==H[::-1] and H[0]>0
    g = []
    for j in range((r-1)//2+1):
        g.append(H[j]-sum(a*comb(r-1-2*i,j-i) for i,a in enumerate(g)))
    return tuple(g)

def primitive(a):
    while a and not a[-1]: a.pop()
    if a:
        g = reduce(gcd,a,0)
        if g>1: a = [v//g for v in a]
    return a

def sturm(g):
    a = primitive(list(g))
    z = 0
    while a and not a[0]:
        z += 1
        a = a[1:]
    assert a
    degree = len(a)-1
    seq = [a]
    b = primitive([i*a[i] for i in range(1,len(a))])
    while b:
        seq.append(b)
        rem = a[:]
        while len(rem)>=len(b):
            k = len(rem)-len(b)
            c,d = rem[-1],b[-1]
            div = gcd(c,d)
            fac,mul = abs(d)//div,(c//div)*(1 if d>0 else -1)
            rem = [v*fac for v in rem]
            for i,v in enumerate(b): rem[i+k] -= mul*v
            rem = primitive(rem)
        a,b = b,[-v for v in rem]
    def var(values):
        signs = [v>0 for v in values if v]
        return sum(x!=y for x,y in zip(signs,signs[1:]))
    left = var([v[-1]*(-1)**(len(v)-1) for v in seq])
    right = var([v[0] for v in seq])
    return degree+z,degree-len(seq[-1])+1+int(z>0),left-right,z,left,right

def ratio(g):
    rr = sorted(abs(z) for z in np.roots(np.array(g[::-1],dtype=float)/g[-1]))
    return min(y/x for x,y in zip(rr,rr[1:]))
'''
(work/"engine.py").write_text(src)
sys.path.insert(0,str(work))
import engine as E
S = E.mask([1,2,3,4])
T = E.mask([5,8,9,10,12,15])
parent = E.canon(4,S,T)
ref = (270275670,8852876220,44842254439,43840191759,4212023875)
assert E.gamma(5,parent)==ref
s,t = parent[1:]
labs = sorted(set(E.labelmap(s,t).values())-{0})
print("reference parent matched; canonical S,T",E.points(s),E.points(t),
      "nonzero label reps",list(map(E.points,labs)),flush=True)
assert E.gamma(4,E.lift(s,t,0))==ref
for b in labs:
    child = E.lift(s,t,b)
    for d in range(5,13):
        g = E.gamma(d-1,child)
        print("pilot",d,E.points(b),E.sturm(g),
              "Gamma="+str(g) if d==5 else "",flush=True)

parents = [(s,t) for s,t in E.GL[4].pairs if s and t and E.rank(s|t)==4]
eligible = [(s,t) for s,t in parents if t.bit_count()>E.rank(t)]
nclass = sum(len(set(E.labelmap(s,t).values()))-1 for s,t in eligible)
print("parent orbits, eligible, nonzero offset orbits:",len(parents),len(eligible),nclass,flush=True)
order = []
for s,t in eligible:
    score,d = min((E.ratio(E.gamma(d,(4,s,t))),d) for d in range(5,13))
    order.append((score,d,s,t))
order.sort()
with (work/"order.pkl").open("wb") as f: pickle.dump(order,f)
print("tightest parents (numerical ratio only for scheduling):",
      [(v,d,E.points(s),E.points(t)) for v,d,s,t in order[:10]],flush=True)
```
