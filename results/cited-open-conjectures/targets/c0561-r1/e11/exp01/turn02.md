```python
from time import monotonic
from collections import Counter
import numpy as np

def affine_orbits(m):
    pw = [1]
    for _ in range(15):
        u = 2*pw[-1]
        pw.append(u ^ (19 if u & 16 else 0))
    assert pw[-1] == 1 and len(set(pw[:-1])) == 15
    lg = {a:i for i,a in enumerate(pw[:-1])}
    perms = np.array([[b if x == 0 else b ^ pw[(lg[x]+e)%15]
                       for x in range(16)] for b in range(16)
                      for e in range(0,15,15//m)], dtype=np.int32)
    tabs = []
    for off in (0,8):
        tab = np.zeros((256,len(perms)),dtype=np.uint16)
        for t in range(1,256):
            tab[t] = tab[t&(t-1)] | (1 << perms[:,off+(t&-t).bit_length()-1])
        tabs.append(tab)
    oid = np.full(65536,-1,dtype=np.int32)
    reps, sizes = [], []
    for t in range(65536):
        if oid[t] < 0:
            o = np.unique(tabs[0][t&255]|tabs[1][t>>8])
            oid[o] = len(reps)
            reps.append(t); sizes.append(len(o))
    return oid,reps,sizes

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def sub(s):
    t=s
    while True:
        yield t
        if not t: break
        t=(t-1)&s

def run():
    oid,reps,w=affine_orbits(15)
    n=len(w); allv=(1<<n)-1
    rk=[s.bit_count() for s in reps]
    ranks=[sum(1<<i for i in range(n) if rk[i]==k) for k in range(17)]
    comp=[1<<i for i in range(n)]
    for i,s in enumerate(reps):
        for j in set(int(oid[t]) for t in sub(s)):
            comp[i]|=1<<j
            comp[j]|=1<<i
    adj=[allv^c for c in comp]
    wc=Counter(w)
    classes=[(k,sum(1<<i for i in range(n) if w[i]==k)) for k in wc]
    def weight(mask):
        return sum(k*(mask&g).bit_count() for k,g in classes)
    # Enumerate maximal antichains by weighted Bron--Kerbosch. Every
    # positive-Delta family extends to one of size strictly above 8008.
    # No shattering constraint is imposed on the extension.
    hist=Counter(); largest={}; leaves=nodes=0
    start=monotonic()
    def leaf(R,wr):
        nonlocal leaves
        if wr<=8008: return
        leaves+=1
        inner=tuple(k for k in (7,8,9) if R&ranks[k])
        hist[inner]+=1
        if wr>largest.get(inner,(0,None))[0]:
            largest[inner]=(wr,tuple(bits(R)))
    def search(R,P,X,wr):
        nonlocal nodes
        nodes+=1
        if nodes%16384==0 and monotonic()-start>110:
            raise TimeoutError
        if wr+weight(P)<=8008: return
        if not P:
            if not X: leaf(R,wr)
            return
        # A pivot in X compatible with all candidates precludes maximality.
        best=None; bestn=n+1
        for i in bits(X|P):
            a=P&comp[i]
            na=a.bit_count()
            if na<bestn:
                if not na: return
                best,bestn=a,na
        for i in bits(best):
            b=1<<i
            search(R|b,P&adj[i],X&adj[i],wr+w[i])
            P^=b; X|=b
    complete=True
    try:
        search(0,allv,0,0)
    except TimeoutError:
        complete=False
    print('envelope enumeration complete:',complete,'nodes',nodes,'leaves above 8008',leaves,
          'seconds',round(monotonic()-start,2),flush=True)
    for k in sorted(hist):
        print('occupied interior ranks',k,'count',hist[k],'largest size',largest[k][0])

    # Exact trace union on each largest envelope; no inference from
    # the envelope's VC-dimension to that of a subfamily.
    faceidx=[i for i in range(n) if rk[i] in (7,8)]
    def providers(s):
        a=np.array(list(sub(s)),dtype=np.int32)
        b=np.array(list(sub(65535^s)),dtype=np.int32)
        ids=oid[a[:,None]|b]
        hits=np.zeros((len(a),n),dtype=np.bool_)
        hits[np.arange(len(a))[:,None],ids]=True
        return [int.from_bytes(row.tobytes(),'little')
                for row in np.packbits(hits,axis=1,bitorder='little')]
    P={i:providers(reps[i]) for i in faceidx}
    for k,(size,inds) in sorted(largest.items()):
        mask=sum(1<<i for i in inds)
        h=[sum(w[i] for i in faceidx if rk[i]==j and all(mask&t for t in P[i]))
           for j in (7,8)]
        print('envelope',k,'size,h7,h8,delta',size,*h,10*(size-8008)-3*h[0],flush=True)

    # Exact certificate available for an entire envelope at once:
    # downshift its indicator along every coordinate. Downshifts are
    # monotone in the input, preserve size, and never create shattering.
    # For any subfamily G of VC<=7, its shifted image lies in this
    # shifted envelope and in Sh(G), and has no ranks above seven.
    # Average orders obtained by the full affine group. At rank seven
    # the coefficient on orbit i is the fraction of it in the shift.
    # If costs there exceed 3/10, charge the excess to the constant.
    def shift(sel,order):
        a=sel.reshape(-1).copy()
        for b in order:
            z=a.reshape(-1,2,1<<b)
            lo=z[:,0,:].copy()
            z[:,0,:]|=z[:,1,:]
            z[:,1,:]&=lo
        return a
    rng=np.random.default_rng(42)
    pop=np.array([i.bit_count() for i in range(65536)],dtype=np.uint8)
    seven=np.array([i for i in faceidx if rk[i]==7])
    for k,(size,inds) in sorted(largest.items()):
        sel=np.isin(oid,inds)
        low=0; cnt=np.zeros(n,dtype=np.int64)
        T=48
        for r in range(T):
            z=shift(sel,rng.permutation(16).tolist())
            assert z.sum()==size
            low+=np.count_nonzero(z & (pop<=6))
            cnt+=np.bincount(oid[z & (pop==7)],minlength=n)
        # Numerator over T; no floating-point bound.
        ub=10*low-80080*T+sum(max(0,10*int(cnt[i])-3*T*w[i]) for i in seven)
        print('envelope',k,'all VC<=7 subfamilies: delta upper numerator/denom',ub,T,flush=True)
run()
```
