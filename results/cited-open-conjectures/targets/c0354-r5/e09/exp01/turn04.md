```python
from math import comb
from functools import cache
from collections import Counter
import base64, zlib
import numpy as np

def pack(data):
    return base64.b85encode(zlib.compress(bytes(data), 9)).decode("ascii")

def mask(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")

def members(A):
    while A:
        b = A & -A
        yield b.bit_length()-1
        A -= b

@cache
def L(p,i):
    return sum(comb(p+2*i,k) for k in range(i+1))

@cache
def M(p,q):
    return max(L(p,i)*L(q,5-i) for i in range(6))

G = sorted((u,c) for u in range(5) for c in range(5-u))

@cache
def coeff(p,q):
    return np.array([comb(p,u)*comb(q,c) for u,c in G], dtype=np.int64)

pc = np.array([w.bit_count() for w in range(1024)], dtype=np.int16)
pref = np.array([pc[np.arange(1024)&((1<<k)-1)] for k in range(11)])
D = np.maximum.reduce([r[:,None]+r-k for k,r in enumerate(pref)])
types = sorted((u,w,c) for u in range(6) for c in range(6-u) for w in range(1024)
               if D[w,w]>=max(2*u,2*c+2*int(pc[w])-10))
u,w,c = np.asarray(types, dtype=np.int16).T
j = pc[w]+c-u
esc = np.stack([pref[2*i,w]-u<i+np.maximum(0,j-5) for i in range(6)])
conf = D[w[:,None],w] < np.maximum(u[:,None]+u,(pc[w]+c)[:,None]+pc[w]+c-10)
assert np.array_equal(conf,conf.T) and not conf.diagonal().any()
a = (1024,562,232,67,12,1)
for x in range(6):
    for y in range(6-x):
        assert np.count_nonzero((u==x)&(c==y))==a[x+y]
for i in range(6):
    anchor = types.index((i,(1<<(2*i))-1,5-i))
    assert np.all(conf[anchor] | ~esc[i])
idx = np.flatnonzero(u+c<5)
gid = np.array([G.index((types[v][0],types[v][2])) for v in idx])
w5 = coeff(5,5)[gid]
deg = conf[np.ix_(idx,idx)] @ w5
order = sorted(range(len(idx)), key=lambda k:(int(deg[k]),-int(w5[k]),types[idx[k]]))
idx, gid = idx[order], gid[order]
T = [types[v] for v in idx]
conf = conf[np.ix_(idx,idx)]
j,esc = j[idx],esc[:,idx]
ad = [mask(row) for row in conf]
grp = [mask(gid==k) for k in range(len(G))]
full = (1<<len(T))-1
index = {t:v for v,t in enumerate(T)}
escbit = [sum(int(esc[i,v])<<i for i in range(6)) for v in range(len(T))]
out = [[mask(esc[i] & (j==h)) for h in range(11)] for i in range(6)]

def gate(i,h):
    x = min(2*i,h,i+max(0,h-5)-1)
    y = min(h-x, 10-2*i)
    return index.get((max(0,-x), ((1<<max(0,x))-1) | (((1<<y)-1)<<(2*i)), h-x-y),-1)

gates = [[gate(i,h) for h in range(11)] for i in range(6)]
# Audit gate domination in every feasibility regime. Larger p prepends
# common ones to leftmost representatives; larger q appends common zeros.
for p in range(2,6):
    for q in range(2,6):
        feasible = np.array([u<=p and c<=q for u,w,c in T])
        left = [((1<<(p-u))-1) | (w<<p) | (((1<<c)-1)<<(p+10))
                if ok else 0 for (u,w,c),ok in zip(T,feasible)]
        prefixes = np.array([[(b&((1<<k)-1)).bit_count() for k in range(p+q+11)]
                             for b in left],dtype=np.int16)
        for i in range(6):
            for h,g in enumerate(gates[i]):
                sel = feasible & esc[i] & (j==h)
                if sel.any():
                    assert g>=0 and sel[g] and np.all(prefixes[sel]<=prefixes[g])
                    assert np.all(prefixes[sel,-1]==prefixes[g,-1])

def gap(n):
    return comb(n+6,5)-6*sum(x*comb(n,r) for r,x in enumerate(a[:5]))

row = [gap(357+k) for k in range(6)]
fd = []
while row:
    fd.append(row[0])
    row = [y-x for x,y in zip(row,row[1:])]
assert min(fd)>0

pairs = [(p,q) for p in range(2,179) for q in range(p,357-p)]
W = np.array([coeff(*pq) for pq in pairs])
caps = np.array([M(*pq) for pq in pairs],dtype=np.int64)

def clique(A,adj):
    while A:
        v = (A&-A).bit_length()-1
        yield v
        A &= adj[v]

def unit(A):
    result = []
    for group in grp:
        S = A & group
        n = 0
        while S:
            for v in clique(S,ad):
                S ^= 1<<v
            n += 1
        result.append(n)
    return result

def quotient(A):
    d = {}
    for v in members(A):
        d.setdefault(A&ad[v],[]).append(v)
    classes = list(d.values())
    reps = [C[0] for C in classes]
    adj = [mask(row) for row in conf[np.ix_(reps,reps)]]
    H = np.array([np.bincount(gid[C],minlength=len(G)) for C in classes])
    return adj,H

def layers(adj,weights,limit,auditing):
    r = list(weights)
    S = sum(1<<v for v,x in enumerate(r) if x)
    ds, cost = [],0
    while S:
        C = list(clique(S,adj))
        d = min(r[v] for v in C)
        cost += d
        if cost>limit:
            return None
        if auditing:
            Q = sum(1<<v for v in C)
            assert all((Q & ~adj[v])==1<<v for v in C)
        ds.append(d)
        for v in C:
            r[v] -= d
            if r[v]==0:
                S ^= 1<<v
    assert not any(r)
    return ds

# audit(saved, emit) emits every actual branch record and every ordered
# charge vector; use emit=print to stream the full expanded certificate.
# With saved supplied there is no search for rectangle cuts.
def audit(saved=None, emit=lambda *record:None):
    code = bytearray()
    stats = Counter()
    sample = []
    def mark(ch):
        if saved is not None:
            assert len(code)<len(saved) and saved[len(code)]==ord(ch)
        code.append(ord(ch))
    root = unit(full)
    opened = np.flatnonzero(W@root>caps)
    emit("root",G,root,len(pairs)-len(opened))
    def visit(A,E,ids,path):
        rv = [(g&A).bit_count() for g in grp]
        bad = ids[W[ids]@rv>caps[ids]]
        if not len(bad):
            mark("R")
            emit("raw",path,rv)
            return
        uv = unit(A) if path else root
        rem = bad[W[bad]@uv>caps[bad]]
        emit("bounds",path,rv,uv,len(ids),len(rem))
        if not len(rem):
            mark("U")
            return
        if E!=63:
            mark("G")
            i = next(i for i in (2,3,1,4,0,5) if not E>>i&1)
            for h,g in enumerate(gates[i]):
                if g>=0 and A>>g&1:
                    visit(A&~ad[g],E|escbit[g],rem,path+((i,h),))
                A &= ~out[i][h]
            return
        mark("Q")
        adj,H = quotient(A)
        def rect(ids):
            ps,qs = zip(*(pairs[t] for t in ids))
            p,P,q,Q = min(ps),max(ps),min(qs),max(qs)
            bounds = (p,P,q,Q)
            wt = (H@coeff(P,Q)).tolist()
            ds = None
            if saved is None or saved[len(code)]!=ord("/"):
                ds = layers(adj,wt,M(p,q),saved is not None)
            if ds is not None:
                mark(".")
                emit("charges",path,bounds,len(ids),ds)
                stats["rectangle branch-pairs"] += len(ids)
                stats["emitted integer charges"] += len(ds)
                if not sample:
                    sample.extend([path,bounds,sum(ds),M(p,q),len(ds),pack(bytes(ds)) if max(ds)<256 else
                                   pack(np.asarray(ds,dtype="<u4").tobytes())])
                return
            assert len(ids)>1, ("unproved singleton",path,bounds)
            mark("/")
            axis = 0 if P-p>=Q-q else 1
            mid = (P+p)//2 if axis==0 else (Q+q)//2
            emit("cut",path,bounds,axis,mid)
            lo = [t for t in ids if pairs[t][axis]<=mid]
            hi = [t for t in ids if pairs[t][axis]>mid]
            assert lo and hi
            rect(lo)
            rect(hi)
        rect(rem)
    visit(full,0,opened,())
    if saved is not None:
        assert bytes(code)==saved
    return bytes(code),stats,sample

word,stats,sample = audit()
encoded = pack(word)
decoded = zlib.decompress(base64.b85decode(encoded))
replay,stats2,sample2 = audit(decoded)
assert (word,stats,sample)==(replay,stats2,sample2)
print("tail differences",fd,"nonanchor types",len(T),"finite pairs",len(pairs))
print("records",dict(Counter(word.decode())),"totals",dict(stats))
print("first full charge vector [path, rectangle, cost, M0, terms, zlib/base85 little-endian uint32 vector]",sample)
print("complete preorder branch record, zlib/base85 ASCII (R=raw,U=unit,G=gate,Q=quotient,/=cut,.=cover)")
print(encoded)
```
