```python
import time, itertools, math
from collections import Counter
from functools import cache, lru_cache, reduce
import numpy as np

start = time.monotonic()
def pts(m):
    while m:
        z = m & -m
        yield z.bit_length()
        m ^= z
def mask(v):
    return sum(1 << (x-1) for x in v)
def subs(m):
    a = m
    while True:
        yield a
        if not a: break
        a = (a-1) & m
@lru_cache(120000)
def rk(m):
    basis = {}
    for x in pts(m):
        while x and x.bit_length() in basis:
            x ^= basis[x.bit_length()]
        if x: basis[x.bit_length()] = x
    return len(basis)
r4 = [rk(m) for m in range(32768)]

class Group:
    def __init__(self,n):
        p = (1<<n)-1
        L = [(0,)]
        for _ in range(n):
            L = [a+tuple(v^x for x in a) for a in L for v in range(1,p+1) if v not in a]
        arr = np.array([a[1:] for a in L],np.uint8).reshape(len(L),p)
        if p: arr -= 1
        ix = {r.tobytes():i for i,r in enumerate(arr)}
        inv = np.array([ix[r.tobytes()] for r in arr.argsort(axis=1).astype(np.uint8)])
        unit = 1 << arr.astype(np.uint16)
        def lut(i,j):
            tab = np.zeros((len(L),1<<(j-i)),np.uint16)
            for k in range(i,j):
                h = 1<<(k-i)
                tab[:,h:2*h] = tab[:,:h] | unit[:,k,None]
            return tab
        self.cut = min(8,p)
        self.lo,self.hi = lut(0,self.cut),lut(self.cut,p)
        self.lm = (1<<self.cut)-1
        self.s = np.full(1<<p,-1,np.int32)
        self.i = self.s.copy()
        self.t,self.j,self.st,self.pairs = {},{},{},[]
        allg = np.arange(len(L))
        for s in range(1<<p):
            if self.s[s]>=0: continue
            im = self.act(allg,s)
            vs,idx = np.unique(im,return_index=True)
            self.s[vs],self.i[vs] = s,inv[idx]
            st = self.st[s] = allg[im==s]
            tr = self.t[s] = np.full(1<<p,-1,np.int32)
            tb = self.j[s] = tr.copy()
            for t in subs(((1<<p)-1)^s):
                if tr[t]>=0: continue
                it = self.act(st,t)
                vt,jj = np.unique(it,return_index=True)
                tr[vt],tb[vt] = t,inv[st[jj]]
                self.pairs.append((s,t))
    def act(self,i,m):
        return self.lo[i,m & self.lm] | self.hi[i,m >> self.cut]

GL = [Group(n) for n in range(5)]
lin = [mask(p for p in range(1,16) if p & (1<<i)) for i in range(4)]
@cache
def piv(t):
    basis = {}
    for x in lin:
        x &= t
        while x and x.bit_length() in basis: x ^= basis[x.bit_length()]
        if x: basis[x.bit_length()] = x
    return tuple((1<<(k-1),basis[k]) for k in sorted(basis,reverse=True))
def red(t,b):
    for p,v in piv(t):
        if b&p: b ^= v
    return b
@cache
def labels(s,t):
    g = GL[4]
    st = g.st[s]
    st = st[g.act(st,t)==t]
    tab = {}
    for b in subs(t ^ sum(p for p,v in piv(t))):
        if b in tab: continue
        im = g.act(st,b)
        for p,v in piv(t): im = np.where((im&p)!=0,im^v,im)
        orb = tuple(map(int,np.unique(im)))
        tab.update(dict.fromkeys(orb,min(orb)))
    assert len(tab)==1<<(t.bit_count()-r4[t])
    return tab,20160//len(st)

@lru_cache(300000)
def norm(n,a,b):
    if n<=4:
        g = GL[n]
        s = int(g.s[a])
        return n,s,int(g.t[s][g.act(int(g.i[a]),b)])
    g = GL[4]
    s = a&32767
    lab = b>>16
    t = (b&32767)|lab
    assert a==s|(s<<16) and b==(t^lab)|(lab<<16)
    i = int(g.i[s])
    s = int(g.s[s])
    t1 = int(g.act(i,t))
    j = int(g.j[s][t1])
    t = int(g.t[s][t1])
    lab = labels(s,t)[0][red(t,int(g.act(j,int(g.act(i,lab)))))]
    return n,s|(s<<16),(t^lab)|(lab<<16)

spaces, dims, tabs = [],[],[]
for n in range(6):
    p = (1<<n)-1
    cur = {0:(0,)}
    proper = []
    for w in range(n):
        nxt = {}
        for u,im in cur.items():
            proper.append((w,u,im))
            for z in range(1,p+1):
                if u & (1<<(z-1)): continue
                ext = tuple(x^z for x in im)
                uu = u|mask(ext)
                if uu not in nxt: nxt[uu] = im+ext
        cur = nxt
    spaces.append([u for _,u,_ in proper]+[(1<<p)-1])
    dims.append([w for w,_,_ in proper])
    lut = np.zeros(((p+7)//8,len(proper),256),np.uint16)
    for k,(w,u,im) in enumerate(proper):
        for j,z in enumerate(im[1:]):
            slot,bit = divmod(z-1,8)
            h = 1<<bit
            lut[slot,k,:].reshape(-1,2*h)[:,h:] |= 1<<j
    tabs.append(lut)

@lru_cache(26000)
def project(n,m):
    tab = tabs[n]
    v = np.zeros(len(dims[n]),np.uint16)
    for part in tab:
        v |= part[:,m&255]
        m >>= 8
    return tuple(map(int,v))
@lru_cache(16000)
def kernel_counts(n,b):
    flats = sorted({b&u for u in spaces[n]},key=int.bit_count,reverse=True)
    done = []
    for cc in flats:
        ex = n-(r4[cc] if n<=4 else rk(cc))
        co = [0]*(n+1)
        co[ex] = 1
        for other,old in done:
            if cc & ~other == 0:
                for j,v in enumerate(old): co[j] -= v
        done.append((cc,co))
    return [(cc,tuple(sum(v<<(i*q) for i,v in enumerate(co)) for q in range(13)))
            for cc,co in done]

G = [[1]]
for h in range(1,13):
    p = G[-1]
    G.append([1]+[p[i-1]+(p[i]<<i) for i in range(1,h)]+[1])
P = 160
X = 1<<P
# For a type, F[h] is K^{-1}_{0,Xflat} evaluated at X, or zero
# for a nonspanned flat. A[h], B[h] include ALL lifts with this
# projection, weighting their F by (-1)^gap and (-X)^gap.
@cache
def solve(state):
    n,a,b = state
    N = 12 if n==5 else 13
    F,A,B,H = [],[],[],[]
    if not n:
        return ([1]+[0]*(N-1),[(-1)**h for h in range(N)],
                [(-X)**h for h in range(N)],[1]+[0]*(N-1))
    prof = Counter(norm(w,aa,bb) for w,aa,bb in
                   zip(dims[n],project(n,a),project(n,b)) if r4[aa|bb]==w)
    a0,b0 = [0]*N,[0]*N
    for ch,m in prof.items():
        w = ch[0]
        _,ca,cb,_ = solve(ch)
        c = n-w
        m *= (-1)**c
        for h in range(N if a else 1):
            a0[h] += m*ca[h]
            b0[h] += (m*cb[h])<<(P*c)
    if not a:
        f,rem = divmod(a0[0]-X*b0[0],X-1)
        assert not rem
        return ([f]+[0]*(N-1),[(-1)**h*f for h in range(N)],
                [((-X)**h)*f for h in range(N)],[f+b0[0]]+[0]*(N-1))
    edges = []
    for cc,vals in kernel_counts(n,b):
        if (r4[a|cc] if n<=4 else rk(a|cc))!=n: continue
        cf = F if cc==b else solve(norm(n,a,cc))[0]
        edges.append((cf,vals))
    for h in range(N):
        aa = bb = 0
        for i in range(h):
            q = h-i
            z = sum(f[i]*v[q] for f,v in edges)
            z *= (-1 if q&1 else 1)*G[h][i]
            aa += z
            bb += z<<(P*q)
        ta,tb = a0[h]+aa,b0[h]+bb
        f,rem = divmod(ta-(tb<<P),X-1)
        assert not rem
        F.append(f)
        H.append(f+tb)
        A.append(f+aa)
        B.append(f+bb)
    return F,A,B,H

def gamma(state,h):
    r = state[0]+h
    v = solve(state)[3][h]
    co = [(v>>(P*i)) & (X-1) for i in range(r)]
    assert v>>(P*r)==0 and co==co[::-1] and co[0]>0
    g = []
    for j in range((r-1)//2+1):
        g.append(co[j]-sum(a*math.comb(r-1-2*i,j-i) for i,a in enumerate(g)))
    return tuple(g)
def primitive(a):
    while a and not a[-1]: a.pop()
    if a:
        g = reduce(math.gcd,a,0)
        if g>1: a = [v//g for v in a]
    return a
def cert(g):
    a = primitive(list(g))
    zeros = 0
    while a and not a[0]:
        zeros += 1
        a = a[1:]
    assert a
    deg = len(a)-1
    seq = [a]
    b = primitive([i*a[i] for i in range(1,len(a))])
    while b:
        seq.append(b)
        r = a[:]
        while len(r)>=len(b):
            k = len(r)-len(b)
            c,d = r[-1],b[-1]
            gg = math.gcd(c,d)
            mul = (c//gg)*(1 if d>0 else -1)
            r = [v*(abs(d)//gg) for v in r]
            for i,v in enumerate(b): r[k+i] -= mul*v
            r = primitive(r)
        a,b = b,[-v for v in r]
    def var(L):
        s = [v>0 for v in L if v]
        return sum(a!=b for a,b in zip(s,s[1:]))
    left = var([p[-1]*(-1)**(len(p)-1) for p in seq])
    right = var([p[0] for p in seq])
    return deg+zeros,deg-len(seq[-1])+1+int(zeros>0),left,right,zeros
def ratio(g):
    rr = sorted(abs(z) for z in np.roots(np.array(g[::-1],float)/g[-1]))
    return min(y/x for x,y in zip(rr,rr[1:]))
def lifted(s,t,b):
    return norm(5,s|(s<<16),(t^b)|(b<<16))
s,t = mask([1,2,3,4]),mask([6,8,11,13,14,15])
assert gamma((4,s,t),5)==(270275670,8852876220,44842254439,43840191759,4212023875)
assert gamma(lifted(s,t,mask([6])),4)==(272775510,8928212856,45195009515,44166252627,4242265371)
eligible = [(s,t) for s,t in GL[4].pairs if s and t.bit_count()>r4[t] and r4[s|t]==4]
order = sorted((min(ratio(gamma((4,s,t),d)) for d in range(5,13)),s,t) for s,t in eligible)
print("eligible",len(order),"initial seconds",round(time.monotonic()-start,1),flush=True)
counts = Counter()
best = {}
orbits = represented = parents = 0
worst = None
stop = False
for score,s,t in order:
    lm,pm = labels(s,t)
    for b,num in sorted(Counter(lm.values()).items()):
        if not b: continue
        state = lifted(s,t,b)
        for d in range(5,13):
            g = gamma(state,d-1)
            c = cert(g)
            counts[d,c] += 1
            if c[1] != c[2]-c[3]+int(c[4]>0):
                print("DEFICIT",d,tuple(pts(s)),tuple(pts(t)),tuple(pts(b)),g,c,flush=True)
                stop = True
                break
            v = ratio(g)
            if d not in best or v < best[d][0]:
                best[d] = (float(v),s,t,b,g,c)
        if stop: break
        orbits += 1
        represented += pm*num*(1<<r4[t])
        if orbits%1000==0:
            print("offset orbits",orbits,"seconds",round(time.monotonic()-start,1),flush=True)
        if time.monotonic()-start>276:
            stop = True
            break
    if stop: break
    parents += 1
print("complete parents",parents,"offset orbits",orbits,"labeled triples",represented)
print("exact (degree,squarefree degree,V(-inf),V(0),zero multiplicity):",sorted(counts.items()))
for d,(v,s,t,b,g,c) in sorted(best.items()):
    print("minimum observed ratio",d,v,tuple(pts(s)),tuple(pts(t)),tuple(pts(b)))
d = min(best,key=lambda d:best[d][0])
print("closest case Gamma ascending",d,best[d][-2],flush=True)
```
