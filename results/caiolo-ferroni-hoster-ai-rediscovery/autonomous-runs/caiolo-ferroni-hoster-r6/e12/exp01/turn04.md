```python
from math import comb, factorial
from time import monotonic
import numpy as np

R = 52
W = 64*((((R+2)**4*factorial(R+1)).bit_length()+63)//64)
B = 23
BASE = 1 << B
MASK = (1 << W)-1

def advance(layer,pos):
    nxt = {}
    for key,(D,A) in layer.items():
        h = len(D)
        tail,pref = sum(D)+sum(A),0
        tails,prefs = [tail],[pref]
        for v,w in zip(D,A):
            tail -= v+w
            pref += v
            tails.append(tail)
            prefs.append(pref)
        for e in range(3-len(key)):
            if pos==1:
                nxt[(1,)*e] = ((factorial(e+1),)+(0,)*e,(0,)*(e+1))
            elif e==0:
                nxt[key] = (tails,[a<<W for a in prefs])
            else:
                m = ([2*i for i in range(h+1,0,-1)] if e==1 else
                     [3*i*(i+1) for i in range(h+1,0,-1)])
                nxt[key+(pos,)*e] = ([a*b for a,b in zip(tails,m)]+[0]*e,
                                     [(a*b)<<W for a,b in zip(prefs,m)]+[0]*e)
    return nxt

def intervals(r):
    h = r-2
    A,F = [1],[1]+[0]*h
    for m in range(1,h+1):
        A = [(k+1)*(A[k] if k<len(A) else 0)+(m-k)*(A[k-1] if k else 0)
             for k in range(m)]
        for k,a in enumerate(A):
            F[k+1] += comb(h,m)*a
    G = []
    for k in range(h//2+1):
        v = F[k]
        G.append(v*(-1)**k)
        for i in range(h-2*k+1):
            F[k+i] -= v*comb(h-2*k,i)
    assert not any(F)
    deg = len(G)-1
    prec = 2*r+64
    scaled = [v<<(prec*(deg-i)) for i,v in enumerate(G)]
    def sign(p):
        v = scaled[-1]
        for c in reversed(scaled[:-1]):
            v = v*p+c
        return (v>0)-(v<0)
    for fine in (4,6,9):
        found = []
        prev,sg = 0,1
        for exp in range(-r-6,r+7):
            base = 1<<(prec+exp-fine)
            for k in range(1<<fine,2<<fine):
                p = k*base
                t = sign(p)
                if t==0:
                    found.append((p,p,0))
                elif t*sg<0:
                    found.append((prev,p,sg))
                sg,prev = t,p
            if len(found)==deg:
                break
        if len(found)==deg:
            break
    assert len(found)==deg
    out = []
    for a,b,sg in found[:(r-1)//2-1]:
        while b-a>1:
            c = (a+b)//2
            t = sign(c)
            if t==sg:
                a = c
            elif t:
                b = c
            else:
                a = b = c
        out.append((a,b,prec))
    return out

def stats(r):
    n = r+1
    counts = [1]+[0]*n
    for a in range(1,n+1):
        for i in range(a,n+1):
            counts[i] += counts[i-a]
    t = sum(v-2 for v in counts[2:])
    mixed = sum(counts[i]-2-i//2 for i in range(3,n+1))
    return t,mixed,t*n,t*n*((r-1)//2-1)

def check(layer,r):
    n,s,d = r+1,r-1,(r-1)//2
    keys = [key for key in layer if len(key)==2]
    h,k = np.array(keys).T-1
    diag = h==k
    order = np.argsort(h[diag])
    exactrows = []
    last = []
    for key in keys:
        D,A = layer[key]
        tail,acc = sum(D)+sum(A),0
        row = []
        for v,w in zip(D,A):
            acc += tail
            row.append(acc)
            tail -= v+w
        assert tail==0 and len(row)==n and acc>>((d+1)*W)==0
        assert row[0]&MASK and row[0]>>(d*W)
        exactrows.append(row)
        last.append(acc)
    e = [max(0,max(((t>>(i*W))&MASK).bit_length() for t in last)-2*B)
         for i in range(d+1)]
    weights = []
    for j,(a,b,prec) in enumerate(intervals(r),1):
        weights.append([((a**i if (i+j)%2==0 else -b**i)<<(prec*(d-i)))
                        for i in range(d+1)])
    wm = []
    for row in weights:
        w = [v<<ei for v,ei in zip(row,e)]
        f = max(0,max(abs(v).bit_length() for v in w)-2*B)
        wm.append([v>>f for v in w])
    wm = np.array(wm,dtype=np.int64).T.copy()
    wh,wl = wm>>B,wm&(BASE-1)
    correction = np.minimum(wm,0).sum(axis=0)>>(2*B)
    assert len(keys)*(d+2)*(BASE+1)**2 < 2**63
    assert (d+1)*2*(BASE+1)**2 < 2**63

    co = np.empty((n,len(keys),d+1),dtype=np.int64)
    size = ((d+1)*W)//8
    for a in range(0,len(keys),24):
        b = min(a+24,len(keys))
        data = b"".join(t.to_bytes(size,"little") for row in exactrows[a:b] for t in row)
        bits = np.frombuffer(data,dtype="<u8").reshape(b-a,n,d+1,W//64)
        for i,ei in enumerate(e):
            w,shift = divmod(ei,64)
            v = bits[:,:,i,w] >> shift
            if shift and w+1 < W//64:
                v = v | (bits[:,:,i,w+1] << (64-shift))
            assert v.max() < (1<<(2*B))
            co[:,a:b,i] = v.T
    hgrid,kgrid = np.triu_indices(s,1)
    J = len(weights)
    raw = coarse = failed = 0
    first = None
    for u,C in enumerate(co):
        ah,al = C>>B,C&(BASE-1)
        V = ah@wh + ((al@wh+ah@wl)>>B) + correction
        raw += int(np.count_nonzero(V<=0))
        triple = np.cumsum(V[diag][order][::-1],axis=0)[::-1]
        box = np.zeros((s,s,J),dtype=np.int64)
        box[h[~diag],k[~diag]] = V[~diag]
        box = np.cumsum(np.cumsum(box[::-1,::-1],axis=0),axis=1)[::-1,::-1]
        misses = [(True,int(a)+1,int(a)+1,int(j)) for a,j in np.argwhere(triple<=0)]
        misses += [(False,int(hgrid[g])+1,int(kgrid[g])+1,int(j))
                   for g,j in np.argwhere(box[hgrid,kgrid]<=0)]
        coarse += len(misses)
        for single,a,b,j in misses:
            val = sum(row[u] for (x,y),row in zip(keys,exactrows)
                      if (x==y)==single and x>=a and y>=b)
            cs = [(val>>(i*W))&MASK for i in range(d+1)]
            if sum(v*w for v,w in zip(cs,weights[j]))<=0:
                failed += 1
                if first is None:
                    first = (single,a,b,u,j+1)
    return raw,coarse,failed,first

start = monotonic()
layer = {():((1,),(0,))}
last = 37
for s in range(1,R):
    layer = advance(layer,s)
    r = s+1
    if r in (11,37) or r>=38:
        t = monotonic()
        result = check(layer,r)
        print("r, raw noncertified, coarse suffix misses, full suffix misses, first;"
              " check time, elapsed:",r,*result,round(monotonic()-t,2),
              round(monotonic()-start,2),flush=True)
        if result[2]:
            break
        last = max(last,r)
        if r>=38 and monotonic()-start+1.4*(monotonic()-t)>245:
            break
print("cumulative last/types/mixed/prefixes/implied signs:",
      last,*map(sum,zip(*(stats(r) for r in range(5,last+1)))),flush=True)
```
