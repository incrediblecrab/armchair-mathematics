```python
import itertools
from collections import Counter
from functools import lru_cache
from math import isqrt
import numpy as np

# Distinguish "an old neighbor is positive in I_w" from "the SAME
# neighbor was positive in I_H and stays positive in I_w".
S = "abcd"
B = 1 << 20
P = (1, 1 << 21, 1 << 42)
E = (B+1)*sum(P)
slot = (0, -1, 1, 2)

def leaf(x,i):
    return ((x >> (21*i)) & (2*B-1))-B

def value(x,s):
    if s!=1:
        return leaf(x,slot[s])
    a,c,d = (leaf(x,i) for i in range(3))
    h = 13+a*a+c*c+d*d
    t = np.sqrt(h).astype(np.int64) if isinstance(x,np.ndarray) else isqrt(h)
    assert np.all(t*t==h)
    return t-a-c-d

def step(x,s,v):
    if s!=1:
        assert np.all(v!=-B)
        return x-(2*P[slot[s]])*v
    for i in range(3):
        y = leaf(x,i)+v
        assert np.all((y>=-B)&(y<B))
    return x+sum(P)*v

def wordkey(w):
    x,L = E,0
    for ch in w:
        s = S.index(ch)
        v = value(x,s)
        assert v
        L += 1 if v>0 else -1
        x = int(step(x,s,v))
    return x,L

def spelling(x):
    x = int(x)
    rev = []
    while x!=E:
        s = next(s for s in range(4) if value(x,s)<0)
        rev.append(S[s])
        x = int(step(x,s,value(x,s)))
    return "".join(rev[::-1])

def interval(w):
    a = np.array([E],np.int64)
    for ch in w:
        s = S.index(ch)
        v = value(a,s)
        take = v>0
        a = np.union1d(a,step(a[take],s,v[take]))
    return a

class Graph:
    def __init__(self,w):
        self.w = w
        self.L = L = len(w)
        self.keys = keys = interval(w)
        self.n = n = len(keys)
        R = np.empty((4,n),np.int32)
        last = np.full(n,4,np.uint8)
        for s in range(3,-1,-1):
            v = value(keys,s)
            y = step(keys,s,v)
            j = np.searchsorted(keys,y)
            hit = (j<n)&(keys[np.minimum(j,n-1)]==y)
            R[s] = np.where(hit,j,n)
            assert np.all(hit[v<0]) and np.all(v!=0)
            last[v<0] = s
        e = int(np.searchsorted(keys,E))
        assert np.count_nonzero(last==4)==1 and last[e]==4
        p = R[np.minimum(last,3),np.arange(n)]
        p[e] = e
        length = (np.arange(n)!=e).astype(np.int32)
        while np.any(p!=e):
            length += length[p]
            p = p[p]
        assert length.max()==L
        perm = np.argsort(length,kind="stable")
        self.number = num = np.empty(n+1,np.int32)
        num[perm] = np.arange(n,dtype=np.int32)
        num[n] = n
        self.key = keys[perm]
        self.length = length[perm]
        self.off = off = np.r_[0,np.cumsum(np.bincount(length))]
        assert off[-1]-off[-2]==1 and self.key[-1]==wordkey(w)[0]
        R = num[R[:,perm]]
        last = last[perm]
        self.down = down = [np.empty((1,0),np.int32)]
        for l in range(1,L+1):
            lo,hi = off[l:l+2]
            m = np.empty((hi-lo,l),np.int32)
            for s in range(4):
                j = np.flatnonzero(last[lo:hi]==s)
                if len(j):
                    p = R[s,lo+j]
                    assert np.all((p>=off[l-1])&(p<lo))
                    m[j,0] = p
                    m[j,1:] = R[s,down[l-1][p-off[l-1]]]
            assert m.max()<lo
            down.append(m)

    def degrees(self,inside=None):
        d = self.length.copy()
        for l,m in enumerate(self.down[1:],1):
            lo,hi = self.off[l:l+2]
            a = m if inside is None else m[inside[lo:hi]]
            b = np.bincount(a.ravel())
            d[:len(b)] += b
        return d

    def nearest(self,pos):
        r = np.full(self.n,100,np.int16)
        for l in range(self.L,0,-1):
            lo,hi = self.off[l:l+2]
            r[self.down[l][pos[lo:hi]]] = l
        return r

def exact_example(H,w,x):
    # Independent unpacked action, unrestricted subwords, and explicit
    # left-reflection tests. No graph-deletion or degree tables are reused.
    rho = (1,1,1,1)
    def act(u,v=rho):
        a,b,c,d = v
        for s in u:
            if s=="a": a,b = -a,b+2*a
            elif s=="c": c,b = -c,b+2*c
            elif s=="d": d,b = -d,b+2*d
            else: a,b,c,d = a+b,-b,c+b,d+b
        return a,b,c,d
    def subwords(u):
        A = {rho:""}
        for s in u:
            old = list(A.items())
            for v,p in old:
                v1 = act(s,v)
                if v1 not in A or len(p)+1<len(A[v1]):
                    A[v1] = p+s
        return A
    h,A = subwords(H),subwords(w)
    refs = set()
    for u in A.values():
        for j,s in enumerate(u):
            p = u[:j]
            refs.add(act(p+s+p[::-1]))
    def neighbors(v):
        u = A[v]
        return {y for t in refs if (y:=act(u,t)) in A}
    v = act(x)
    N = neighbors(v)
    assert len(N)==len(w) and len(N & h.keys())==len(H)
    up = sorted((y for y in N if len(A[y])>len(A[v])),key=lambda y:(len(A[y]),A[y]))
    oldrows,newrows = [],[]
    for y in up:
        Ny = neighbors(y)
        if y in h:
            oldrows.append((A[y],len(Ny & h.keys())-len(H),
                            len(Ny-h.keys()),len(Ny)-len(w)))
        else:
            newrows.append((A[y],len(Ny)-len(w)))
    print("DIRECT EXAMPLE",dict(H=H,w=w,x=x,lengths=(len(H),len(w),len(A[v])),
          interval_sizes=(len(h),len(A)),degrees_at_x=(len(N & h.keys()),len(N)),
          old_upward_word_qH_gain_qw=oldrows,new_upward_word_qw=newrows),flush=True)

done_example = False
allstat,allhist = Counter(),Counter()
for k in range(2,7):
    stats,hist = Counter(),Counter()
    allkeys = set()
    for leaves in itertools.product("cd",repeat=k):
        if len(set(leaves))<2:
            continue
        H = "".join("bab"+s for s in leaves)+"bab"
        assert wordkey(H)[1]==len(H)
        hkeys = interval(H)
        tops = {}
        for j in range(len(H)+1):
            u = H[:j]+"cd"+H[j:]
            key,l = wordkey(u)
            if l==len(u):
                tops.setdefault(key,u)
        assert not allkeys.intersection(tops)
        allkeys.update(tops)
        for w in tops.values():
            G = Graph(w)
            stats["tops"] += 1
            d = G.degrees()
            q = d-G.L
            loc = np.searchsorted(G.keys,hkeys)
            assert np.array_equal(G.keys[loc],hkeys)
            old = np.zeros(G.n,bool)
            old[G.number[loc]] = True
            dh = G.degrees(old)
            qh = dh-len(H)
            g = d-dh
            assert np.all(q[old]==(qh+g-2)[old])
            oh = G.nearest(old & (qh>0))
            base = old & (qh==0) & (oh<100) & (oh>G.length+1)
            kept = base & (q==0)
            stats["old_no_cover_detected"] += int(base.sum())
            stats["kept_zero"] += int(kept.sum())
            if not np.any(kept):
                continue
            lost = G.nearest(old & (qh>0) & (q==0))
            same = G.nearest(old & (qh>0) & (q>0))
            stats["some_old_detector_killed"] += int((kept & (lost<100)).sum())
            stats["all_old_detectors_killed"] += int((kept & (same==100)).sum())
            stats["some_old_detector_survives_at_old_min_rise"] += int((kept & (same==oh)).sum())
            for l,m in enumerate(G.down[1:],1):
                lo,hi = G.off[l:l+2]
                y = np.flatnonzero(old[lo:hi] & (qh[lo:hi]>0))
                if not len(y):
                    continue
                count = kept[m[y]].sum(axis=1)
                for j in np.flatnonzero(count):
                    z = lo+y[j]
                    hist[int(qh[z]),int(g[z]),int(q[z])] += int(count[j])
            if not done_example:
                newnear = G.nearest(q>0)
                ex = np.flatnonzero(kept & (same==G.length+3) & (newnear==same))
                if len(ex):
                    exact_example(H,w,spelling(G.key[ex[0]]))
                    done_example = True
    print("UNWEIGHTED",k,dict(stats),"edge_hist_qH_gain_qw",sorted(hist.items()),flush=True)
    allstat.update(stats)
    allhist.update(hist)
print("TOTAL",dict(allstat),"edge_hist",sorted(allhist.items()),flush=True)
```
