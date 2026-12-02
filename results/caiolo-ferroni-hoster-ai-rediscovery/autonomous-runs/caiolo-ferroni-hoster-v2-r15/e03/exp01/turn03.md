```python
from collections import Counter, defaultdict
from functools import reduce
from itertools import groupby
from math import comb, gcd, prod
import time
import numpy as np

def geometry(q, n):
    def norm(v):
        a = next((x for x in v if x), 1)
        return tuple(x * pow(a, -1, q) % q for x in v)
    pts = [tuple(a // q**i % q for i in range(n)) for a in range(1, q**n)]
    pts = [v for v in pts if v == norm(v)]
    ix = {v:i for i,v in enumerate(pts)}
    p = len(pts)
    ident = bytes(range(p))
    gens = []
    if n >= 2:
        for op in (lambda v:v[1:]+v[:1], lambda v:(v[1],v[0])+v[2:],
                   lambda v:((v[0]+v[1])%q,)+v[1:],
                   lambda v:(-v[0]%q,)+v[1:]):
            gens.append(bytes.maketrans(ident, bytes(ix[norm(op(v))] for v in pts)))
    el = [ident]
    ids = {ident:0}
    for g in el:
        for h in gens:
            z = g.translate(h)
            if z not in ids:
                ids[z] = len(el)
                el.append(z)
    P = np.frombuffer(b''.join(el), np.uint8).reshape(len(el),p)
    inv = np.array([ids[row.tobytes()] for row in np.argsort(P,axis=1).astype(np.uint8)])
    k = p//2
    def lut(i,j):
        L = np.zeros((len(el),1<<(j-i)), np.uint16)
        for t in range(i,j):
            b = 1<<(t-i)
            L[:,b:2*b] = L[:,:b] | (np.uint16(1)<<P[:,t:t+1].astype(np.uint16))
        return L
    L,R = lut(0,k),lut(k,p)
    def image(g,mask):
        return L[g,mask&((1<<k)-1)] | R[g,mask>>k]

    size = 1<<p
    frep = np.full(size,-1,np.int32)
    transport = np.zeros(size,np.int32)
    thinrep = {}
    orbs = []
    for f in range(size):
        if frep[f] >= 0:
            continue
        a = image(slice(None),f)
        orb,gi = np.unique(a,return_index=True)
        frep[orb] = f
        transport[orb] = inv[gi]
        stab = np.flatnonzero(a==f)
        tr = np.full(size,-1,np.int32)
        thinrep[f] = tr
        comp = (size-1)^f
        t = 0
        while True:
            if tr[t] < 0:
                orb2 = np.unique(image(stab,t))
                tr[orb2] = t
                orbs.append((f,t,len(orb)*len(orb2)))
            if t == comp:
                break
            t = (t-comp)&comp
    def canon(f,t):
        a = int(frep[f])
        b = int(thinrep[a][image(transport[f],t)])
        assert b >= 0
        return a,b

    subs = []
    for u in range(n+1):
        m = (q**u-1)//(q-1)
        us,gi = np.unique(image(slice(None),(1<<m)-1),return_index=True)
        for U,g in zip(us,gi):
            compress = np.zeros(size,np.uint16)
            for i,pos in enumerate(map(int,P[g,:m])):
                compress.reshape(-1,2,1<<pos)[:,1,:] |= np.uint16(1<<i)
            subs.append((u,int(U),compress))
    rank = np.full(size,n,np.int8)
    for u,U,_ in reversed(subs):
        v = U
        while True:
            rank[v] = u
            if not v:
                break
            v = (v-1)&U
    orbs = [(f,t,m) for f,t,m in orbs if rank[f|t]==n]
    labelled = sum(m for f,t,m in orbs if f and t)
    assert labelled == sum((1<<s.bit_count())-2 for s in range(1,size) if rank[s]==n)
    return dict(canon=canon,subs=subs,rank=rank,orbs=orbs,group=len(el),
                labelled=labelled,pts=pts)

def prepare(q,n):
    gs = [geometry(q,u) for u in range(n+1)]
    types = [(u,f,t) for u,g in enumerate(gs) for f,t,_ in g['orbs']]
    ix = {s:i for i,s in enumerate(types)}
    groups,same = [],[]
    for number,(v,f,t) in enumerate(types):
        hist = Counter()
        for u,U,compress in gs[v]['subs']:
            ff,tt = int(compress[f]),int(compress[t])
            gu = gs[u]
            if gu['rank'][ff|tt] != u:
                continue
            # Inside this upper flat, identify the available section with
            # a subspace of a chosen splitting. B is the lift map's kernel.
            for b,B,_ in gu['subs']:
                th = tt&B
                if gu['rank'][ff|th] == u:
                    a,c = gu['canon'](ff,th)
                    hist[ix[(u,a,c)],u-b] += 1
        g = defaultdict(list)
        for (z,s),m in hist.items():
            g[types[z][0],s].append((z,m))
        assert g[v,0] == [(number,1)]
        groups.append([(u,s,pile) for (u,s),pile in sorted(g.items())])
        same.append([(v-u,pile) for (u,s),pile in g.items() if not s and u<v])
    mixed = {a for a,(u,f,t) in enumerate(types) if u==n and f and t}
    print('q,n,PGL order,mixed orbits,labelled spanning mixed:',
          q,n,gs[-1]['group'],len(mixed),gs[-1]['labelled'],flush=True)
    return types,groups,same,mixed,gs[-1]['pts']

def invert(q,n,types,groups,same,mixed,keep):
    ranks = (7,9,11,13)
    R = max(ranks)
    K = R-n
    flags = prod((q**a-1)//(q-1) for a in range(1,R+1))
    # More than enough bits per coefficient: at most 2^R subchains per
    # ambient maximal chain, with coefficient 1-norm at most 2^R per weight.
    w = ((1<<(2*R+1))*flags).bit_length()
    X = 1<<w
    gauss = [[1]]
    for j in range(1,K+1):
        prev = gauss[-1]
        gauss.append([1]+[prev[i-1]+q**i*prev[i] for i in range(1,j)]+[1])
    weight = [[[gauss[j][i]*prod(q**(j-i)-q**h for h in range(s))
                if s<=j-i else 0 for s in range(n+1)]
               for i in range(j+1)] for j in range(K+1)]
    history = []
    out = {}
    for j in range(K+1):
        F = [0]*len(types)
        for a,(v,f,t) in enumerate(types):
            r = j+v
            if not r:
                F[a] = 1
                continue
            if j and not keep and not f:
                continue
            C = [0]*(r+1)
            for d,pile in same[a]:
                C[d] = sum(F[b]*m for b,m in pile)
            for i,prev in enumerate(history):
                wt = weight[j][i]
                for (u,s,_),val in zip(groups[a],prev[a]):
                    if val and wt[s]:
                        C[r-i-u] += wt[s]*val
            signed = [(d,c if d%2 else -c) for d,c in enumerate(C) if c]
            num = sum((c<<(w*(d+1)))-c for d,c in signed)
            F[a],rem = divmod(num,X-1)
            assert rem == 0
            if r not in ranks or a not in mixed:
                continue
            H = F[a]-sum(c<<(w*d) for d,c in signed)
            h = tuple((H>>(w*l))&(X-1) for l in range(r))
            assert H>>(w*r)==0 and h==h[::-1] and h[0]>0
            gamma = []
            for l in range((r-1)//2+1):
                gamma.append(h[l]-sum(g*comb(r-1-2*b,l-b) for b,g in enumerate(gamma)))
            assert min(gamma) >= 0
            out[r,f,t] = tuple(gamma)
        if j != K:
            history.append([[sum(F[b]*m for b,m in pile) for _,_,pile in row]
                            for row in groups])
    assert len(out) == 4*len(mixed)
    return out

def prim(p):
    while p and not p[-1]:
        p.pop()
    if not p:
        return []
    g = reduce(gcd,p,0)
    return [v//g for v in p]

def negrem(p,b):
    a = p[:]
    while len(a)>=len(b):
        shift = len(a)-len(b)
        aa = a[-1] if b[-1]>0 else -a[-1]
        bb = abs(b[-1])
        a = [v*bb for v in a]
        for j,v in enumerate(b):
            a[j+shift] -= aa*v
        a = prim(a)
    return [-v for v in a]

def variations(a):
    s = [v>0 for v in a if v]
    return sum(i!=j for i,j in zip(s,s[1:]))

def sturm(g):
    a = prim(list(g))
    b = prim([i*a[i] for i in range(1,len(a))])
    S = [a]
    while b:
        S.append(b)
        a,b = b,negrem(a,b)
    deg = len(S[0])-1
    sf = deg-(len(S[-1])-1)
    return (deg,sf,variations([p[-1]*(-1)**(len(p)-1) for p in S]),
            variations([p[0] for p in S]),variations([p[-1] for p in S]))

allg = defaultdict(list)
for q,n in [(3,3),(2,4)]:
    start = time.monotonic()
    types,groups,same,mixed,pts = prepare(q,n)
    for keep in (False,True):
        out = invert(q,n,types,groups,same,mixed,keep)
        counts = Counter()
        for (r,f,t),g in out.items():
            stat = sturm(g)
            counts[r,stat] += 1
            d,sf,vm,v0,vp = stat
            if vm-v0 != sf:
                print('APPARENT FAILURE',q,n,r,keep,'full',[pts[i] for i in range(len(pts)) if f>>i&1],
                      'thin',[pts[i] for i in range(len(pts)) if t>>i&1],g,stat,flush=True)
            allg[r].append(g)
        print('q,keep; counts keyed by (r,(degree,squarefree degree,V(-inf),V(0),V(+inf))):',
              q,keep,sorted(counts.items()),flush=True)
        if not keep:
            key = next(k for k in out if k[0]==7 and
                       ((q==3 and k[1].bit_count()==k[2].bit_count()==4) or
                        (q==2 and k[1].bit_count()==1 and k[2].bit_count()==3)))
            r,f,t = key
            print('Example q,r,K,keep:',q,r,r-n,keep,'full:',
                  [pts[i] for i in range(len(pts)) if f>>i&1],
                  'thin:',[pts[i] for i in range(len(pts)) if t>>i&1],
                  'gamma:',out[key],flush=True)
    print('Elapsed for field:',round(time.monotonic()-start,1),flush=True)

from fractions import Fraction
def sign_at(g,x):
    a,b = x.numerator,x.denominator
    z = sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))
    return (z>0)-(z<0)

for r,gs in sorted(allg.items()):
    d = (r-1)//2
    distinct = {tuple(prim(list(g))) for g in gs}
    print('r, tests, distinct primitive gamma:',r,len(gs),len(distinct),flush=True)
    if not all(len(g)==d+1 for g in distinct):
        continue
    roots = [np.roots(np.array(g[::-1],dtype=float)) for g in distinct]
    if any(max(abs(z.imag) for z in rr)>1e-8 for rr in roots):
        continue
    roots = np.array([sorted(z.real for z in rr) for rr in roots])
    seps = []
    for i in range(d-1):
        lo,hi = roots[:,i].max(),roots[:,i+1].min()
        if not lo<hi:
            break
        for e in range(30):
            b = 1<<e
            a = int(np.floor(lo*b))+1
            if a<hi*b:
                seps.append(Fraction(a,b))
                break
    if len(seps)==d-1 and all(sign_at(g,x)==(-1)**(d-i-1)
                              for g in distinct for i,x in enumerate(seps)):
        print('Common exact interior separators across BOTH fields and kernel choices:',
              r,[str(x) for x in seps],flush=True)
```
