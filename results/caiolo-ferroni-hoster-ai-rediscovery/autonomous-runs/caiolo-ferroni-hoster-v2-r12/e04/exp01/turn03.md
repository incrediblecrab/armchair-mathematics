```python
import time, itertools, math
from collections import Counter
from functools import cache
import numpy as np

start = time.monotonic()
ALL = 32767
S = 9
E = 160
X = 1 << E

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()
        m ^= z

def subs(m):
    z = 0
    while True:
        yield z
        if z == m: break
        z = (z-m) & m

def basis(m):
    span, piv = [0], 0
    for v in bits(m):
        if v not in span:
            piv |= 1 << (v-1)
            span += [v^w for w in span]
    return piv, sum(1 << (w-1) for w in span if w)

tmp = [basis(m) for m in range(32768)]
pv, closure = map(list, zip(*tmp))
del tmp
rk = [p.bit_count() for p in pv]
spaces = sorted(set(closure))
vs = {v:[u for u in spaces if not u & ~v] for v in spaces}
lin = [sum(1 << (w-1) for w in range(1,16) if (w&t).bit_count()%2) for t in range(16)]
@cache
def corr(D):
    return {v & pv[D]:v & D for v in lin}
def norm(D,c):
    return (c & D) ^ corr(D)[c & pv[D]]

perms = []
for p in itertools.permutations(range(1,16),4):
    a = [0]
    for v in p:
        if v in a: break
        a += [v^w for w in a]
    else: perms.append(a[1:])
p = np.array(perms,dtype=np.uint8)
del perms
assert p.shape == (20160,15) and list(p[0]) == list(range(1,16))
idx = {row.tobytes():i for i,row in enumerate(p)}
inv = [idx[row.tobytes()] for row in (p.argsort(axis=1)+1).astype(np.uint8)]
del idx
one = np.left_shift(np.uint16(1),p.astype(np.uint16)-1)
def tab(cols):
    t = np.zeros((len(p),1<<cols.shape[1]),np.uint16)
    for i,c in enumerate(cols.T):
        n = 1 << i
        t[:,n:2*n] = t[:,:n] | c[:,None]
    return t
lo,hi = tab(one[:,:8]),tab(one[:,8:])
def act(g,m): return lo[g,m&255] | hi[g,m>>8]
def classify(g,domain):
    reps,stabs = {},{}
    for m in subs(domain):
        if m in reps: continue
        im = act(g,m)
        vals,first = np.unique(im,return_index=True)
        for v,j in zip(vals,g[first]): reps[int(v)] = (m,inv[int(j)])
        stabs[m] = g[im==m]
    return reps,stabs

ar,astab = classify(np.arange(20160),ALL)
dr,stab = {},{}
for A,g in astab.items():
    dr[A],s0 = classify(g,ALL^A)
    stab.update({(A,D):l for D,l in s0.items()})

omap = {}
def off(A,D,c):
    if not c: return 0
    t = omap.setdefault((A,D),{})
    if c not in t:
        images = {norm(D,int(z)) for z in act(stab[A,D],c)}
        m = min(images)
        t.update(dict.fromkeys(images,m))
    return t[c]
@cache
def canonical(A,D,c):
    a,g = ar[A]
    d,h = dr[a][int(act(g,D))]
    z = norm(d,int(act(h,int(act(g,c)))))
    return a,d,off(a,d,z)

jobs = []
colourings = 0
for A,D in stab:
    if not A or not D or rk[A|D]!=4: continue
    colourings += 1
    for c in subs(D ^ pv[D]):
        if c and off(A,D,c)==c: jobs.append((A,D,c))
assert (colourings,len(jobs)) == (2050,5848)
print("rank-one jobs",len(jobs),"setup seconds",round(time.monotonic()-start,2),flush=True)

# Every thin flat is cut out by an ambient subspace of F2^5.
# Such a subspace over V either contains the vertical line or is a graph.
cuts = set()
for V in spaces:
    cuts.add((V,V))
    for f in lin: cuts.add((V & ~f,V & f))
assert len(cuts)==374

@cache
def flats(D,c):
    if not c:
        js = {D&V for V in spaces}
    else:
        d0 = D ^ c
        js = {(d0&a)|(c&b) for a,b in cuts}
    return tuple(sorted(((j,rk[j],int(bool(norm(j,c)))) for j in js),
                        key=lambda w:-(w[1]+w[2])))

@cache
def strata(D,c):
    # Invert "contains J" to "exactly J", grouping terms with equal
    # (projected rank, vertical dependency rank).
    out = []
    for j,t,h in flats(D,c):
        d = {(t,h):1}
        for u,terms in out:
            if j & ~u: continue
            for t1,h1,n in terms:
                k = t1,h1
                d[k] = d.get(k,0)-n
        out.append((j,tuple(sorted((t1,h1,n) for (t1,h1),n in d.items() if n))))
    return tuple(out)

@cache
def gb(s,k):
    if k<0 or k>s: return 0
    if not k: return 1
    return gb(s-1,k-1)+(gb(s-1,k)<<k)
@cache
def weights(v,terms):
    out = []
    for s in range(S+1):
        col = []
        for k in range(s+1):
            n = sum(mu*(gb(s-h,k-h)<<((s-k)*(v-t))) for t,h,mu in terms if h<=k)
            if n:
                assert n>0
                col.append((k,n))
        out.append(tuple(col))
    return tuple(out)

def finish(L,r):
    a = b = 0
    for j,p in enumerate(L):
        if (r-j)&1: p = -p
        a += p
        b += p << (E*(r-j))
    h,rem = divmod(a-b,X-1)
    assert rem==0
    return h-b,h

@cache
def pure(D,c):
    if not D: return 1
    r = rk[D]+bool(c)
    L = [0]*r
    for j,t,h in flats(D,c):
        if j==D: continue
        _,u,z = canonical(0,j,c&j)
        L[t+h] += pure(u,z)
    return finish(L,r)[0]

@cache
def solve(A,D,c):
    vtop,htop = rk[A|D],int(bool(c))
    Ls = [[0]*(vtop+s) for s in range(S+1)]
    selfN = None
    for V in vs[closure[A|D]]:
        av,dv = A&V,D&V
        v = rk[V]
        if rk[av|dv]!=v: continue
        a,d,z = canonical(av,dv,c&dv)
        if not a:
            for j,t,h in flats(d,z):
                if t!=v: continue
                _,u,e = canonical(0,j,z&j)
                val = pure(u,e)
                for s in range(htop,S+1): Ls[s][v+h] += val
            continue
        for j,terms in strata(d,z):
            if rk[a|j]!=v: continue
            n = weights(v,terms)
            if v==vtop and j==d:
                selfN = n
                continue
            lower = solve(*canonical(a,j,z&j))[0]
            for s in range(htop,S+1):
                L = Ls[s]
                for k,ct in n[s]: L[v+k] += ct*lower[k]
    assert selfN is not None
    bs = [None]*(S+1)
    hs = [None]*(S+1)
    for s in range(htop,S+1):
        for k,ct in selfN[s]:
            if k!=s: Ls[s][vtop+k] += ct*bs[k]
        bs[s],hs[s] = finish(Ls[s],s+vtop)
    return tuple(bs),tuple(hs)

def getq(p,r):
    a = []
    for i in range(r):
        p,v = divmod(p,X)
        a.append(v)
    assert p==0 and a==a[::-1] and a[0]>0
    q = []
    for k in range((r-1)//2+1):
        v = a[k]
        q.append(v)
        for j in range(r-2*k): a[j+k] -= v*math.comb(r-1-2*k,j)
    assert not any(a)
    return tuple(q)

def primitive(p):
    g = math.gcd(*p)
    return [v//g for v in p] if g else []
def variation(a):
    s = [v>0 for v in a if v]
    return sum(i!=j for i,j in zip(s,s[1:]))
@cache
def cert(q):
    p = list(q)
    k = 0
    while p[-1]==0:
        k+=1
        p.pop()
    def sturm(p):
        a = primitive(p)
        chain = [a]
        b = primitive([z*(len(a)-1-i) for i,z in enumerate(a[:-1])])
        while b:
            chain.append(b)
            while a and len(a)>=len(b):
                f = abs(b[0])
                u = a[0] if b[0]>0 else -a[0]
                a = [f*v-(u*b[j] if j<len(b) else 0) for j,v in enumerate(a)]
                while a and not a[0]: a.pop(0)
                a = primitive(a)
            a,b = b,[-v for v in a]
        return chain
    chain = sturm(p)
    if len(chain[-1])>1:
        import sympy as sp
        y = sp.Symbol("y")
        p = list(map(int,sp.Poly.from_list(p,y).sqf_part().clear_denoms(convert=True)[1].all_coeffs()))
        chain = sturm(p)
    return (k,len(p)-1,variation([a[0]*(-1)**(len(a)-1) for a in chain]),
            variation([a[-1] for a in chain]))

control = getq(solve(*canonical(0x8b,0x334,0))[1][5],9)
assert control==(1083895470,30194568002,141688930244,133712922886,12694919684)
# Mix thin nullities, so even a partial run covers dense and sparse thin sets.
import random
random.Random(7303).shuffle(jobs)
hist = {7:Counter(),9:Counter()}
seen = {7:set(),9:set()}
for i,(A,D,c) in enumerate(jobs,1):
    hh = solve(A,D,c)[1]
    for s in (7,9):
        q = getq(hh[s],4+s)
        result = cert(q)
        seen[s].add(q)
        hist[s][result] += 1
        if i==1 or result[2]-result[3]!=result[1]:
            print("record",i,hex(A),hex(D),hex(c),s,q,result,flush=True)
        if result[2]-result[3]!=result[1]:
            raise SystemExit("DEFICIT: verify by independent flag enumeration")
    if i%500==0:
        print("completed",i,"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>273: break
print("TOTAL",i,"of",len(jobs),"distinct Q",{s:len(z) for s,z in seen.items()},
      "Sturm histograms",hist,"seconds",round(time.monotonic()-start,2),flush=True)
```
