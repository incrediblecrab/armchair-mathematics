```python
from array import array
from collections import Counter
from functools import lru_cache
from time import monotonic
import gc
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import breadth_first_order

# Self-contained: no files from another run are needed.
# g = (base-8 syllable string << 1) | final b-bit.
# Syllable digits 1,...,5 spell a,ba,c,bc,cbc, respectively.
@lru_cache(120000)
def step(g,s):
    p,e = g>>1,g&1
    if s == 1:
        return g^1,1-2*e,not e
    v = p&7
    off = 2 if s == 2 else 0
    if not v or (v>=3) != (s==2):
        return (((p<<3) | (off+1+e))<<1),1,True
    i,m = v-off,3+(s==2)
    if not e:
        j,f,d,c = max(0,i-2),int(i>=2),-1,False
    elif i+1 == m:
        j,f,d,c = m-2,1,-1,False
    elif i+2 == m:
        j,f,d,c = m-1,1,1,False
    else:
        j,f,d,c = i+2,0,1,True
    u = p>>3
    if j:
        u = (u<<3)|(off+j)
    return (u<<1)|f,d,c

@lru_cache(160000)
def trim(x,h,b):
    nx = ((x>>1).bit_length()+2)//3
    nh = ((h>>1).bit_length()+2)//3
    cut = min(nx-1,nh-1-b)
    if cut <= 0:
        return x,h
    sx,sh = 1+3*(nx-cut),1+3*(nh-cut)
    if x>>sx != h>>sh:
        return None
    return x&((1<<sx)-1),h&((1<<sh)-1)

def machine(k):
    t = monotonic()
    tails = [0]
    ti = {0:0}
    def tid(g):
        v = ti.get(g)
        if v is None:
            v = ti[g] = len(tails)
            assert v < 1<<20
            tails.append(g)
        return v
    ids = {0:0}
    states = array("Q",[0])
    dest = array("i")
    labels = bytearray()
    offsets = array("i",[0])
    finals = array("i")
    for p,v in enumerate(states):
        W,Y,i,j,m,d = v&15,v>>4&15,v>>8&7,v>>11&7,v>>14&1,v>>15&3
        X,H = tails[v>>17&0xfffff],tails[v>>37]
        if i==k and m and j+1+2*d==k and X==H:
            finals.append(p)
        for s in range(3):
            V,dw,can = step(W,s)
            if dw<0 or not can:
                continue
            Y1,dy,_ = step(Y,s)
            if dy<0:
                continue
            for dx in range(1+(i<k)):
                ni = i+dx
                if dx:
                    X1 = X
                else:
                    X1,sg,_ = step(X,s)
                    if sg<0:
                        continue
                for dj,mk in ((0,0),(0,1),(1,0)):
                    nj,nm = j+dj,m+mk
                    if nm>1 or nj+1+2*d>k:
                        continue
                    if dj or mk:
                        H1,nd = H,d
                    else:
                        H1,sg,_ = step(H,s)
                        nd = d+(sg<0)
                    budget = (k-nj-1)//2-nd
                    if budget<0:
                        continue
                    if ni==k and nm and nj+1+2*nd==k and X1!=H1:
                        continue
                    pair = trim(X1,H1,budget)
                    if pair is None:
                        continue
                    a,b = pair
                    h = ((V&15) | ((Y if dj else Y1&15)<<4) | ni<<8
                         | nj<<11 | nm<<14 | nd<<15 | tid(a)<<17 | tid(b)<<37)
                    q = ids.get(h)
                    if q is None:
                        q = ids[h] = len(states)
                        states.append(h)
                    dest.append(q)
                    labels.append(2*s+dx)
        offsets.append(len(dest))
        if p and not p%1000000:
            print("building",k,p,len(states),round(monotonic()-t,1),flush=True)
    n = len(states)
    print("reachable",k,n,"arcs",len(dest),"tails",len(tails),"finals",len(finals),
          "seconds",round(monotonic()-t,2),flush=True)
    del states,ids,tails,ti
    step.cache_clear()
    trim.cache_clear()
    gc.collect()
    G = csr_matrix((np.ones(len(dest),np.int8),np.frombuffer(dest,np.int32),
                    np.frombuffer(offsets,np.int32)),shape=(n,n))
    R = G.transpose().tocsr()
    del G
    J = np.concatenate((R.indices,np.asarray(finals,dtype=np.int32)))
    I = np.append(R.indptr,np.int32(len(J)))
    del R
    R = csr_matrix((np.ones(len(J),np.int8),J,I),shape=(n+1,n+1))
    live = np.sort(breadth_first_order(R,n,directed=True,return_predecessors=False))[:-1]
    del R,I,J
    assert live[0]==0
    ix = np.full(n,-1,np.int32)
    ix[live] = np.arange(len(live),dtype=np.int32)
    dst = ix[np.frombuffer(dest,np.int32)]
    F = {int(ix[p]) for p in finals}
    rows = [tuple((labels[j],int(dst[j])) for j in range(offsets[p],offsets[p+1])
                  if dst[j]>=0) for p in live.tolist()]
    print("coaccessible",k,len(rows),sum(map(len,rows)),flush=True)
    col = [int(p in F) for p in range(len(rows))]
    sizes = [len(set(col))]
    while True:
        ids = {}
        col = [ids.setdefault((col[p],tuple(sorted((a,col[q]) for a,q in r))),len(ids))
               for p,r in enumerate(rows)]
        sizes.append(len(ids))
        if sizes[-1]==sizes[-2]:
            break
    out = [None]*sizes[-1]
    for p,r in enumerate(rows):
        if out[col[p]] is None:
            out[col[p]] = tuple(sorted((a,col[q]) for a,q in r))
    assert col[0]==0
    print("weighted quotient",k,sizes,"arcs",sum(map(len,out)),
          "seconds",round(monotonic()-t,2),flush=True)
    return out,{col[p] for p in F}

def count(rows,F,w,D):
    v = {0:1}
    for i,s in enumerate(w):
        a = 2*s+(i in D)
        nv = Counter()
        for p,n in v.items():
            for b,q in rows[p]:
                if a==b:
                    nv[q]+=n
        v=nv
    return sum(v.get(p,0) for p in F)

def spell(g):
    u = []
    p = g>>1
    while p:
        u.append(("", "a", "ba", "c", "bc", "cbc")[p&7])
        p >>= 3
    return tuple("abc".index(s) for s in "".join(reversed(u))+"b"*(g&1))

def nf(word):
    g=0
    for s in word:
        g=step(g,s)[0]
    return g

def reference(k,M):
    from itertools import combinations
    rows,F=M
    hist=Counter()
    front=[0]
    for L in range(1,9):
        front=[h for g in front for s in range(3) for h,d,c in [step(g,s)] if d>0 and c]
        if L<k:
            continue
        for g in front:
            w=spell(g)
            I={0}
            for s in w:
                I |= {step(h,s)[0] for h in I}
            deg=Counter()
            for y in I:
                v=spell(y)
                lo={nf(v[:j]+v[j+1:]) for j in range(len(v))}
                assert len(lo)==len(v) and lo<=I
                deg.update(lo)
            for D in combinations(range(L),k):
                x=nf(s for i,s in enumerate(w) if i not in D)
                if len(spell(x))!=L-k:
                    continue
                n=count(rows,F,w,D)
                assert n==deg[x],(w,D,n,deg[x])
                hist[n-k]+=1
    print("full-interval checks",k,sorted(hist.items()),flush=True)

def profile(k,M,limit=25000):
    rows,F=M
    start=((0,1),)
    ids={start:0}
    vs=[start]
    largest=0
    outcomes=Counter()
    for p,v in enumerate(vs):
        largest=max(largest,len(v))
        outcomes[min(k+1,sum(m for q,m in v if q in F))]+=1
        moves=[{} for _ in range(6)]
        for q,m in v:
            for a,h in rows[q]:
                r=moves[a]
                r[h]=min(k+1,r.get(h,0)+m)
        for r in moves:
            h=tuple(sorted(r.items()))
            if h not in ids:
                ids[h]=len(vs)
                vs.append(h)
        if len(vs)>=limit:
            break
    print("capped subset BFS",k,"expanded",p+1,"discovered",len(vs),
          "closed",p+1==len(vs),"max support",largest,"outputs",sorted(outcomes.items()),flush=True)

M3=machine(3)
reference(3,M3)
M5=machine(5)
reference(5,M5)
profile(3,M3)
profile(5,M5)
```
