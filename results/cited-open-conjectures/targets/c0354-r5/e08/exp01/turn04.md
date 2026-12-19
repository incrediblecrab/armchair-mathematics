```python
from collections import Counter, defaultdict
from hashlib import sha256
import numpy as np

M = 2046
def low(k): return (1 << k) - 1
def pack(row):
    return int.from_bytes(np.packbits(row, bitorder="little").tobytes(), "little")
def typ(x):
    return 2-(x&3).bit_count(), (x>>2)&1023, (x>>12).bit_count()

# Independent audit: derive the conflict graph from literal intersection/union
# tests, not the prefix criterion. Propagate conflicts along shifts in EACH argument.
pc = np.array([x.bit_count() for x in range(1<<14)], dtype=np.uint8)
R = range(2,13)
X = {r:np.flatnonzero(pc==r).astype(np.uint16) for r in R}
pred = {}
for r in R:
    pos = {int(x):j for j,x in enumerate(X[r])}
    pred[r] = [[pos[x^(3<<k)] for k in range(13) if ((x>>k)&3)==2]
               for x in map(int,X[r])]
    assert all(all(h<j for h in ls) for j,ls in enumerate(pred[r]))

def propagate(B,r):
    a = np.packbits(B,axis=1,bitorder="little")
    rows = [int.from_bytes(row.tobytes(),"little") for row in a]
    for j,parents in enumerate(pred[r]):
        v = rows[j]
        for h in parents: v |= rows[h]
        rows[j] = v
    w = a.shape[1]
    a = np.frombuffer(b"".join(v.to_bytes(w,"little") for v in rows),
                      dtype=np.uint8).reshape(len(rows),w)
    return np.unpackbits(a,axis=1,count=B.shape[1],bitorder="little")

def block(r,s):
    x,y = X[r][:,None],X[s]
    direct = (pc[x&y]<2) | (pc[x|y]>12)
    return propagate(propagate(direct,r).T,s).T

good = {}
state = {}
for r in R:
    ok = block(r,r).diagonal()==0
    good[r] = np.flatnonzero(ok)
    for x,b in zip(X[r],ok):
        assert state.setdefault(typ(int(x)),bool(b))==bool(b)
T = sorted(t for t in state if state[t])
idx = {t:j for j,t in enumerate(T)}
N = len(T)
ids,first,inv = {},{},{}
wt0 = np.zeros(N,dtype=np.int16)
rep0 = [None]*N
for r in R:
    xx = list(map(int,X[r][good[r]]))
    jj = [idx[typ(x)] for x in xx]
    ids[r],first[r],inv[r] = np.unique(jj,return_index=True,return_inverse=True)
    for x,j in zip(xx,jj):
        wt0[j] += 1
        if rep0[j] is None: rep0[j] = x
A = np.zeros((N,N),dtype=bool)
for r in R:
    for s in range(r,13):
        B = block(r,s)[np.ix_(good[r],good[s])]
        B0 = B[np.ix_(first[r],first[s])]
        assert np.array_equal(B,B0[np.ix_(inv[r],inv[s])])
        A[np.ix_(ids[r],ids[s])] = B0
        A[np.ix_(ids[s],ids[r])] = B0.T
assert N==2990 and int(wt0.sum())==4944 and not A.diagonal().any()
assert np.array_equal(A,A.T)
print("literal shift-ideal audit: feasible masks/types, conflicting type pairs:",
      int(wt0.sum()),N,int(A.sum())//2,flush=True)

deg = A.astype(np.int16) @ wt0
perm = sorted(range(N),key=lambda j:(int(deg[j]),-int(wt0[j]),T[j]))
bad = [pack(A[j,perm]) for j in perm]
wt = list(map(int,wt0[perm]))
xx = [rep0[j] for j in perm]
ix = {T[j]:k for k,j in enumerate(perm)}
layers = [pack(np.asarray(wt)==a) for a in (1,2,4)]
def mass(S):
    return sum(a*(b&S).bit_count() for a,b in zip((1,2,4),layers))

def outside(x,i):
    a=2+2*i
    k=(x&low(a)).bit_count()
    return k<2+i or x.bit_count()-k>5-i
prod=[sum(not outside(x,i) for x in range(1<<14)) for i in range(6)]
gates,outs,esc = {},{},{}
for i in range(6):
    a=2+2*i
    for r in R:
        t=min(r,a,max(2+i,r-5+i)-1)
        g=None if t<0 or r-t>14-a else low(t)|(low(r-t)<<a)
        j=None if g is None else ix.get(typ(g))
        gates[i,r]=j
        outs[i,r]=sum(1<<v for v,x in enumerate(xx)
                      if x.bit_count()==r and outside(x,i))
        if j is None: assert not outs[i,r]
        else:
            assert outs[i,r]&(1<<j)
            esc[j]=sum(1<<h for h in range(6) if outside(g,h))

def certificate(S,look):
    rem=wt.copy()
    live=S
    cost=0
    while live:
        cand=live
        chosen=0
        cl=[]
        while cand:
            b=cand&-cand
            v=b.bit_length()-1
            if look>1 and cl:
                tail=cand^b
                score=(bad[v]&cand).bit_count()
                for _ in range(look-1):
                    if not tail: break
                    b=tail&-tail
                    tail ^= b
                    j=b.bit_length()-1
                    s=(bad[j]&cand).bit_count()
                    if s>score: v,score=j,s
            assert chosen & ~bad[v] == 0
            chosen |= 1<<v
            cl.append(v)
            cand &= bad[v]
        charge=min(rem[j] for j in cl)
        assert charge>0
        cost+=charge
        for j in cl:
            rem[j]-=charge
            if not rem[j]: live ^= 1<<j
    assert all(rem[j]==0 for j in range(N) if S&(1<<j))
    return cost

stats=Counter()
covers=defaultdict(list)
per_rank={}
proof=sha256()
def bound(S,E,path):
    raw=mass(S)
    if raw<=M:
        stats["raw"]+=1
        return raw
    if E==63:
        val=certificate(S,1)
        mode=1
        if val>M:
            v=certificate(S,5)
            if v<val: val,mode=v,5
        assert val<=M
        stats["cover"+str(mode)]+=1
        covers[path[0][1]].append(val)
        proof.update(f"{path}:{mode}:{val}\n".encode("ascii"))
        return val
    stats["split"]+=1
    i=next(i for i in (2,3,1,4,0,5) if not E&(1<<i))
    upper=0
    for r in R:
        j=gates[i,r]
        if j is not None and S&(1<<j):
            v=bound(S&~bad[j],E|esc[j],path+((i,r),))
            if not path: per_rank[r]=v
            upper=max(upper,v)
        S &= ~outs[i,r]
    no_escape=mass(S)
    assert no_escape<=prod[i]
    if not path: per_rank["none"]=no_escape
    return max(upper,no_escape)

ans=bound(low(N),0,())
print("product sizes:",prod)
print("first split 2, first outsider rank -> rigorous branch upper bound:",per_rank)
print("fully escaped residuals by first rank (rank, count, min cover, max cover):",
      [(r,len(v),min(v),max(v)) for r,v in sorted(covers.items())])
print("node counts:",dict(stats),"DFS cover-ledger sha256:",proof.hexdigest())
print("global upper bound and attained product:",ans,max(prod))
assert ans==max(prod)==2046
```
