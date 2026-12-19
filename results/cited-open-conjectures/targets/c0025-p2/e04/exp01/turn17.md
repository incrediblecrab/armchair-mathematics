```python
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm
from random import Random
from time import monotonic
from functools import lru_cache
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

start = monotonic()
N = 604800
generators = [bytes.fromhex(t) for t in (
    "521550361419631853281c340132482d5746580725413f4c0d4a4f222e1e37600c102a565d02091d123a00515a442f275f0f134d2b49265e170b394b1a3b063024202c59550a3843113c236208405c33053e1b611654044e5b3d471f21354531030e4229",
    "5b5d454138242a4d0b4244112d0a05503151192f4b300d5f0e014823123c5c4f604c2b1b331656631703363b212839135e535a49401c080037183a61551e091f52043d54474e02203f2e1559271d46340c571a2c3e1435065807322943264a6225220f10")]
def closure0(gs):
    I = bytes(range(len(gs[0])))
    tabs = [s + bytes(range(len(I),256)) for s in gs]
    els,seen = [I],{I}
    for v in els:
        for s in tabs:
            w = v.translate(s)
            if w not in seen:
                seen.add(w)
                els.append(w)
    return els
def ord0(s):
    rem = set(range(len(s)))
    k = 1
    while rem:
        j = next(iter(rem))
        t = 0
        while j in rem:
            rem.remove(j)
            j = s[j]
            t += 1
        k = lcm(k,t)
    return k

els = closure0(generators)
assert len(els)==N
P = np.frombuffer(b''.join(els),dtype=np.uint8).reshape(N,100)
del els
A = np.arange(N,dtype=np.int32)
B,stab = [],A
while len(stab)>1:
    freq = np.zeros(100,dtype=np.int64)
    for off in range(0,len(stab),16384):
        freq += (P[stab[off:off+16384]]==np.arange(100)).sum(axis=0)
    j = int(freq.argmin())
    B.append(j)
    stab = stab[P[stab,j]==j]
B = np.array(B)
PB = np.ascontiguousarray(P[:,B])
IB = np.empty_like(PB)
for i in range(0,N,8192):
    IB[i:i+8192] = np.argsort(P[i:i+8192],axis=1)[:,B]

# Compress base prefixes so multiplication does not need an N by N table.
prefix = np.zeros(N,dtype=np.int32)
tables = []
for j in range(len(B)):
    z = 100*prefix+PB[:,j]
    lu = np.full(int(z.max())+1,-1,dtype=np.int32)
    uz,prefix = np.unique(z,return_inverse=True)
    prefix = prefix.astype(np.int32)
    lu[uz] = np.arange(len(uz)) if j+1<len(B) else np.argsort(z).astype(np.int32)
    tables.append(lu)
def ids(v):
    z = 0
    for j,t in enumerate(tables):
        z = t[100*z+v[...,j]]
    return z
assert np.array_equal(ids(PB),A)
def left(s,z): return ids(P[s,PB[z]])
def multiply(z,w): return ids(P[z[:,None],PB[w]])
def conjugate(z,s): return ids(P[z[:,None],P[s,IB[z]]])
@lru_cache(maxsize=12)
def allconj(s): return conjugate(A,s)
gi = [int(ids(np.array(list(g))[B])) for g in generators]
edges = [ids(P[np.ix_(left(s,A),IB[s])]) for s in gi]
graph = csr_matrix((np.ones(2*N,dtype=np.uint8),np.column_stack(edges).ravel(),
                    np.arange(0,2*N+1,2,dtype=np.int32)),shape=(N,N))
cl = connected_components(graph,directed=False)[1]
del graph,edges
er = np.unique(cl,return_index=True)[1]
def powers(s):
    t,pw = s,[0]
    while t:
        pw.append(int(t))
        t = int(ids(P[t,PB[s]]))
    return np.array(pw,dtype=np.int32)
ordc = np.array([len(powers(s)) for s in er])
order = ordc[cl]
cols = []
rcmap = np.full(len(er),-1,dtype=np.int32)
for s in sorted(er,key=lambda s:order[s]):
    if rcmap[cl[s]]>=0: continue
    pw = powers(s)
    prim = pw[[i for i in range(len(pw)) if gcd(i,len(pw))==1]]
    norm = int(np.isin(allconj(s),prim).sum())
    rcmap[np.unique(cl[prim])] = len(cols)
    cols.append((int(s),len(pw),len(prim),norm))
rc = rcmap[cl]
def marks(H):
    counts = np.bincount(rc[H],minlength=len(cols))
    ans = []
    for v,(_,_,phi,norm) in zip(counts,cols):
        m,r = divmod(int(v)*norm,len(H)*phi)
        assert not r
        ans.append(m)
    return ans
x = []
for i,(s,k,phi,norm) in enumerate(cols):
    row = marks(powers(s))
    assert not any(row[i+1:])
    w,r = divmod(N-sum(z*t for z,t in zip(x,row)),row[i])
    assert not r and w==N//norm*phi
    x.append(w)
assert x==np.bincount(rc).tolist()
print("J2 cyclic columns",len(x),"weights sum",sum(x),flush=True)

def closure(gs,limit):
    seen = np.zeros(N,dtype=bool)
    seen[0] = True
    z = np.array([0],dtype=np.int32)
    total = 1
    while len(z):
        v = np.unique(np.concatenate([left(s,z) for s in gs]))
        z = v[~seen[v]]
        seen[z] = True
        total += len(z)
        if total>limit: return None
    return np.flatnonzero(seen)
def mask(H):
    hm = np.zeros(N,dtype=bool)
    hm[H] = True
    return hm
def compact(H):
    cur,gs = np.array([0],dtype=np.int32),[]
    while len(cur)<len(H):
        diff = np.setdiff1d(H,cur,assume_unique=True)
        gs.append(int(diff[np.argmax(order[diff])]))
        cur = closure(gs,len(H))
        assert cur is not None
    return gs
def transport(gs,m):
    z = np.flatnonzero(m[allconj(gs[0])])
    for s in gs[1:]:
        if not len(z): break
        z = z[m[conjugate(z,s)]]
    return z
def central(gs):
    z = np.flatnonzero(allconj(gs[0])==gs[0])
    for s in gs[1:]:
        z = z[conjugate(z,s)==s]
    return z

elementary,simple,normalizers = [],[],[]
def register(H,gs,store):
    if any(len(L)==len(H) and len(transport(gs,lm)) for L,_,lm in store): return
    hm = mask(H)
    store.append((H,gs,hm))
    normalizers.append(transport(gs,hm))
for s,k,_,_ in cols:
    if k>1 and all(k%i for i in range(2,isqrt(k)+1)):
        register(powers(s),[s],elementary)
for H,gs,hm in elementary:
    p = order[gs[0]]
    ce,ng = central(gs),transport(gs,hm)
    done = hm.copy()
    for t in ce[order[ce]==p]:
        if done[t]: continue
        done[conjugate(ng,t)] = True
        L = closure(gs+[t],p*len(H))
        assert L is not None and len(L)==p*len(H)
        register(L,gs+[t],elementary)
print("Elementary abelian subgroup classes",len(elementary),flush=True)

# CFSG and order divisibility leave these proper nonabelian simple
# possibilities: A5,L2(7),A6,L2(8),A7,U3(3),A8,L3(4).
def alternating(d):
    gs = []
    for j in range(2,d):
        p = list(range(d))
        p[0],p[1],p[j] = 1,j,0
        gs.append(bytes(p))
    return gs
def binary(a,b,mod):
    q = 1<<(mod.bit_length()-1)
    r = 0
    while b:
        if b&1: r ^= a
        b >>= 1
        a <<= 1
        if a&q: a ^= mod
    return r
def projective(q,add,mul,bar,unitary):
    def norm(v):
        a = next(i for i in v if i)
        b = next(b for b in range(1,q) if mul(a,b)==1)
        return tuple(mul(b,i) for i in v)
    pts = sorted({norm(v) for v in product(range(q),repeat=3) if any(v)
                  and (not unitary or add(add(mul(v[0],bar(v[0])),mul(v[1],bar(v[1]))),
                                          mul(v[2],bar(v[2])))==0)})
    fs = [lambda x,y,z:(y,z,x)]
    if unitary:
        def trans(x,y,z):
            k = mul(3,add(add(x,y),z))
            return tuple(add(t,k) for t in (x,y,z))
        fs += [lambda x,y,z:(mul(3,x),mul(6,y),z),trans]
    else:
        fs += [lambda x,y,z:(add(x,y),y,z),lambda x,y,z:(mul(2,x),mul(3,y),z)]
    return [bytes(pts.index(norm(f(*v))) for v in pts) for f in fs]
m8 = lambda a,b:binary(a,b,11)
models = [(f"A{d}",h,alternating(d)) for d,h in ((5,60),(6,360),(7,2520),(8,20160))]
models += [
    ("L2(7)",168,[bytes([(i+1)%7 for i in range(7)]+[7]),
                  bytes([7]+[(-pow(i,-1,7))%7 for i in range(1,7)]+[0])]),
    ("L2(8)",504,[bytes([i^1 for i in range(8)]+[8]),bytes([m8(i,2) for i in range(8)]+[8]),
                  bytes([8]+[next(j for j in range(1,8) if m8(i,j)==1) for i in range(1,8)]+[0])]),
    ("L3(4)",20160,projective(4,lambda a,b:a^b,lambda a,b:binary(a,b,7),None,False)),
    ("U3(3)",6048,projective(9,lambda a,b:(a%3+b%3)%3+3*((a//3+b//3)%3),
                lambda a,b:(a%3*(b%3)-(a//3)*(b//3))%3+3*((a%3*(b//3)+(a//3)*(b%3))%3),
                lambda a:a%3+3*((-(a//3))%3),True))]
rng = Random(N)
for name,h,mg in models:
    es = closure0(mg)
    assert len(es)==h
    by = {}
    for g in es: by.setdefault(ord0(g),[]).append(g)
    if not set(by)<=set(ordc):
        print(name,"excluded by element order",sorted(set(by)-set(ordc)),flush=True)
        continue
    while True:
        a0 = rng.choice(by[2])
        k = rng.choice(sorted(k for k in by if k>=3))
        b0 = rng.choice(by[k])
        if len(closure0([a0,b0]))==h: break
    alphabet = [b0+bytes(range(len(b0),256)),a0+bytes(range(len(a0),256))]
    tests = []
    for w in ("ab","abb","ababb","abbb","abababb","ababbabb","ababbabbb","ababbababb",
              "abbababbb","abbbabbababb","ababbabbbabbabab"):
        v = es[0]
        for c in w: v = v.translate(alphabet[c=="a"])
        tests.append((w,ord0(v)))
    for a in er[ordc==2]:
        cand = np.flatnonzero(order==k)
        for w,target in tests:
            if not len(cand): break
            v = np.zeros_like(cand)
            for c in reversed(w):
                v = left(a,v) if c=="a" else multiply(cand,v)
            cand = cand[order[v]==target]
        done = np.zeros(N,dtype=bool)
        ce = central([a])
        for b in cand:
            if done[b]: continue
            done[conjugate(ce,b)] = True
            H = closure([a,b],h)
            if H is not None and len(H)==h:
                assert len(central([a,b]))<60  # rules out commuting simple factors
                register(H,[a,b],simple)
    print("Pair test complete:",name,flush=True)

# Every maximal H normalizes a minimal normal subgroup. All elementary
# abelian possibilities and all simple factors have now been covered.
maxima,results = [],[]
for H in sorted(normalizers,key=len,reverse=True):
    assert len(H)<N
    gs = compact(H)
    if any(len(transport(gs,m)) for m in maxima): continue
    maxima.append(mask(H))
    row = marks(H)
    assert sum(m*w for m,w in zip(row,x))==N
    omit = [(j,cols[j][1],w) for j,(m,w) in enumerate(zip(row,x)) if not m]
    D = sum(w for _,_,w in omit)
    assert D==N-np.isin(cl,np.unique(cl[H])).sum()
    results.append((N//len(H),D))
    if 325*D<=89*N:
        print("CANDIDATE H generators",P[gs].tolist(),"index",row[0],"omitted",omit,
              "margin",89*N-325*D,flush=True)
assert (100,343224) in results
print("J2 maximal (index,D)",sorted(results),"minimum",Fraction(min(d for _,d in results),N),
      "seconds",round(monotonic()-start,1))
```
