```python
import itertools, math, time
from functools import cache
from collections import Counter
import numpy as np

start = time.monotonic()
print("Building the rank-two search", flush=True)
ALL, S, E = 32767, 9, 160
X = 1 << E

def subs(m):
    z = 0
    while True:
        yield z
        if z == m: break
        z = (z-m) & m

def basis(m):
    span, piv = [0], 0
    while m:
        z = m & -m
        m ^= z
        v = z.bit_length()
        if v not in span:
            piv |= z
            span += [v^w for w in span]
    return piv, sum(1<<(w-1) for w in span if w)

piv, cl = map(list,zip(*(basis(m) for m in range(32768))))
rk = [v.bit_count() for v in piv]
spaces = sorted(set(cl))
below = {V:[W for W in spaces if not W&~V] for V in spaces}
lin = [sum(1<<(j-1) for j in range(1,16) if (j&t).bit_count()%2) for t in range(16)]
@cache
def corr(D): return {f&piv[D]:f&D for f in lin}
def norm(D,c): return (c&D)^corr(D)[c&piv[D]]
def height(a,b): return int(bool(a or b)) + int(bool(a and b and a!=b))

perms = []
for B in itertools.permutations(range(1,16),4):
    v = [0]
    for b in B:
        if b in v: break
        v += [b^w for w in v]
    else: perms.append(v[1:])
P = np.array(perms,dtype=np.uint8)
del perms
assert P.shape==(20160,15) and list(P[0])==list(range(1,16))
index = {v.tobytes():i for i,v in enumerate(P)}
inv = np.array([index[v.tobytes()] for v in (P.argsort(axis=1)+1).astype(np.uint8)],np.int32)
del index
one = np.left_shift(np.uint16(1),P.astype(np.uint16)-1)
def tab(cols):
    t = np.zeros((len(P),1<<cols.shape[1]),np.uint16)
    for i,c in enumerate(cols.T):
        n = 1<<i
        t[:,n:2*n] = t[:,:n] | c[:,None]
    return t
lo,hi = tab(one[:,:8]),tab(one[:,8:])
def act(g,m): return lo[g,m&255] | hi[g,m>>8]
def move(g,m): return int(lo[g,m&255]) | int(hi[g,m>>8])

dr, stabs = {}, {}
G = np.arange(len(P),dtype=np.int32)
for D in range(ALL):  # A nonempty => the thin set is never ALL.
    if D in dr: continue
    z = act(G,D)
    vals,idx = np.unique(z,return_index=True)
    dr.update({int(v):(D,int(inv[g])) for v,g in zip(vals,idx)})
    stabs[D] = G[z==D]

tables, rawrows, amap = {}, {}, {}
jobs = []
hist, labelled = Counter(), Counter()
for D,g in stabs.items():
    raw = list(subs(D^piv[D]))
    K = len(raw)
    n = K.bit_length()-1
    code = {z:i for i,z in enumerate(raw)}
    action = np.zeros((len(g),K),np.uint16)
    for i in range(n):
        k = 1<<i
        z = act(g,raw[k])
        col = np.array([code[norm(D,int(w))] for w in z],np.uint16)
        action[:,k:2*k] = action[:,:k] ^ col[:,None]
    trans = np.full(K*K,-1,np.int32)
    rep = np.zeros(K*K,np.int32)
    tables[D] = (code,K,trans,rep)
    vrange = np.arange(K,dtype=np.int32)
    for u in range(K):
        vv = vrange if u==0 else vrange[(vrange>u)&(vrange<(vrange^u))]
        for v in vv:
            v = int(v)
            key = u*K+v
            if trans[key]>=0: continue
            xx,yy = action[:,u],action[:,v]
            zz = xx^yy
            aa = np.minimum(np.minimum(xx,yy),zz)
            bb = aa ^ np.maximum(np.maximum(xx,yy),zz)
            orbit = aa.astype(np.int32)*K+bb
            trans[orbit] = inv[g]
            rep[orbit] = key
            gs = g[orbit==key]
            rawrows[D,key] = (raw[v],raw[u],int(v!=0)+int(u!=0))
            cm = {}
            amap[D,key] = cm
            for A in subs(ALL^D):
                if A in cm: continue
                imgs = act(gs,A)
                cm.update(dict.fromkeys(map(int,np.unique(imgs)),A))
                if u and A and rk[A|D]==4:
                    jobs.append((A,D,key))
                    hist[n] += 1
                    labelled[n] += 20160//int(np.count_nonzero(imgs==A))
direct = sum((20160//len(g))*sum(bool(A) and rk[A|D]==4 for A in subs(ALL^D)) *
             ((K-1)*(K-2)//6) for D,g in stabs.items() for K in [tables[D][1]])
assert direct==sum(labelled.values())
print("rank-two orbit counts by nullity",sorted(hist.items()),"total",len(jobs),
      "labelled plane classes",direct,"seconds",round(time.monotonic()-start,1),flush=True)

@cache
def canonical(A,D,a,b):
    d,g = dr[D]
    code,K,trans,rep = tables[d]
    i,j = code[norm(d,move(g,a))],code[norm(d,move(g,b))]
    u = min(i,j,i^j)
    v = u ^ max(i,j,i^j)
    k = u*K+v
    key,h = int(rep[k]),int(trans[k])
    assert h>=0
    return amap[d,key][move(h,move(g,A))],d,key

# Enumerate binary subspaces via their intersection with a fixed hyperplane.
def ambient(m):
    W = [(1,(0,))]
    for i in range(m):
        k = 1<<i
        new = W.copy()
        for mask,els in W:
            rest = (1<<k)-1
            while rest:
                c = (rest&-rest).bit_length()-1
                coset = tuple(c^v for v in els)
                t = sum(1<<v for v in coset)
                rest ^= t
                new.append((mask|(t<<k),els+tuple(k+v for v in coset)))
        W = new
    return [v for v,_ in W]
ambient_masks = [ambient(4+h) for h in range(3)]
assert list(map(len,ambient_masks))==[67,374,2825]

@cache
def flats(D,key):
    a,b,h = rawrows[D,key]
    if h==0:
        js = {D&V for V in spaces}
    else:
        mask = (((D&~(a|b)) | ((a&~b)<<16) | ((b&~a)<<32) | ((a&b)<<48))<<1)
        js = set()
        for z in {mask&W for W in ambient_masks[h]}:
            z >>= 1
            js.add((z | (z>>16) | (z>>32) | (z>>48)) & ALL)
    return tuple(sorted(((j,rk[j],height(norm(j,a),norm(j,b))) for j in js),
                        key=lambda w:-(w[1]+w[2])))

@cache
def strata(D,key):
    out = []
    for j,t,h in flats(D,key):
        row = {(t,h):1}
        for u,terms in out:
            if j&~u: continue
            for tt,hh,n in terms:
                k = tt,hh
                row[k] = row.get(k,0)-n
        out.append((j,tuple(sorted((tt,hh,n) for (tt,hh),n in row.items() if n))))
    return tuple(out)

@cache
def gb(s,k):
    if k<0 or k>s: return 0
    if not k: return 1
    return gb(s-1,k-1)+(gb(s-1,k)<<k)

@cache
def weights(v,terms,h0):
    out = []
    for s in range(S+1):
        col = []
        if s>=h0:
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
    assert not rem
    return h-b,h

@cache
def pure(D,key):
    if not D: return 1
    a,b,h0 = rawrows[D,key]
    r = rk[D]+h0
    L = [0]*r
    for j,t,h in flats(D,key):
        if j==D: continue
        _,u,z = canonical(0,j,a&j,b&j)
        L[t+h] += pure(u,z)
    return finish(L,r)[0]

@cache
def solve(A,D,key):
    a,b,h0 = rawrows[D,key]
    vtop = rk[A|D]
    Ls = [[0]*(vtop+s) for s in range(S+1)]
    selfN = None
    for V in below[cl[A|D]]:
        av,dv = A&V,D&V
        v = rk[V]
        if rk[av|dv]!=v: continue
        av,d,z = canonical(av,dv,a&dv,b&dv)
        p,q,h1 = rawrows[d,z]
        if not av:
            for j,t,h in flats(d,z):
                if t!=v: continue
                _,u,e = canonical(0,j,p&j,q&j)
                val = pure(u,e)
                for s in range(h0,S+1): Ls[s][v+h] += val
            continue
        for j,terms in strata(d,z):
            if rk[av|j]!=v: continue
            N = weights(v,terms,h1)
            if v==vtop and j==d:
                selfN = N
                continue
            lower = solve(*canonical(av,j,p&j,q&j))[0]
            for s in range(h0,S+1):
                L = Ls[s]
                for k,ct in N[s]: L[v+k] += ct*lower[k]
    assert selfN is not None
    bs = [None]*(S+1)
    hs = [None]*(S+1)
    for s in range(h0,S+1):
        for k,ct in selfN[s]:
            if k!=s: Ls[s][vtop+k] += ct*bs[k]
        bs[s],hs[s] = finish(Ls[s],s+vtop)
    return tuple(bs),tuple(hs)

def getq(p,r):
    a = []
    for _ in range(r):
        p,v = divmod(p,X)
        a.append(v)
    assert not p and a==a[::-1] and a[0]>0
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

q0 = getq(solve(*canonical(0x8b,0x334,0,0))[1][5],9)
assert q0==(1083895470,30194568002,141688930244,133712922886,12694919684)
q1 = getq(solve(*canonical(0x1be,0x6641,0x400,0))[1][7],11)
assert q1==(5047966616802480,116826704057969314,707020221106127896,1270559752877352546,
           577150917057009550,30013524564366090)
print("zero- and rank-one controls agree; starting rank-two solves",flush=True)
jobs.sort(key=lambda j:(j[1].bit_count()-rk[j[1]],j[1],j[2],j[0]))
counts = {s:Counter() for s in (7,9)}
seen = {s:set() for s in (7,9)}
done = Counter()
for i,(A,D,key) in enumerate(jobs,1):
    hh = solve(A,D,key)[1]
    aa,bb,h = rawrows[D,key]
    assert h==2
    for s in (7,9):
        q = getq(hh[s],4+s)
        result = cert(q)
        seen[s].add(q)
        counts[s][result] += 1
        if i==1 or result[2]-result[3]!=result[1]:
            print("record",i,hex(A),hex(D),hex(aa),hex(bb),s,q,result,flush=True)
        if result[2]-result[3]!=result[1]:
            raise SystemExit("DEFICIT: verify using flag counts")
    done[D.bit_count()-rk[D]]+=1
    if i%2000==0:
        print("completed",i,"of",len(jobs),"seconds",round(time.monotonic()-start,1),flush=True)
    if time.monotonic()-start>273: break
print("TOTAL",i,"of",len(jobs),"by nullity",sorted(done.items()),"distinct Q",
      {s:len(z) for s,z in seen.items()},"Sturm histograms",counts,
      "seconds",round(time.monotonic()-start,2),flush=True)
```
