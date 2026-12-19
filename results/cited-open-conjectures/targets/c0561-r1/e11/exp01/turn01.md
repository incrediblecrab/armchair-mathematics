```python
import numpy as np
from collections import Counter
from math import comb
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from time import monotonic

# Polynomial basis 1,z,z^2,z^3, with z^4=z+1.
powers = [1]
for _ in range(15):
    x = powers[-1] << 1
    powers.append(x ^ (19 if x & 16 else 0))
assert powers[-1] == 1 and len(set(powers[:-1])) == 15
log = {x:i for i,x in enumerate(powers[:-1])}
def group_orbits(m):
    perms = []
    for e in range(0,15,15//m):
        for b in range(16):
            p = [b] + [powers[(log[x]+e)%15]^b for x in range(1,16)]
            perms.append(p)
    tabs = []
    for offset in (0,8):
        tab = np.zeros((256,len(perms)),dtype=np.uint16)
        images = np.array([[1<<p[offset+j] for p in perms] for j in range(8)],
                          dtype=np.uint16)
        for t in range(1,256):
            tab[t] = tab[t & (t-1)] | images[(t & -t).bit_length()-1]
        tabs.append(tab)
    oid = np.full(65536,-1,dtype=np.int32)
    reps, sizes = [], []
    for t in range(65536):
        if oid[t] < 0:
            orb = np.unique(tabs[0][t&255] | tabs[1][t>>8])
            assert t == int(orb[0])
            oid[orb] = len(reps)
            reps.append(t); sizes.append(len(orb))
    return oid,reps,sizes

def subsets(s):
    v=[0]
    while s:
        b=s&-s; s-=b
        v += [t|b for t in v]
    return np.array(v,dtype=np.int32)

def providers(s,oid,N):
    a,b=subsets(s),subsets(65535^s)
    ids=oid[a[:,None]|b]
    hits=np.zeros((len(a),N),dtype=np.bool_)
    hits[np.arange(len(a))[:,None],ids]=True
    return [int.from_bytes(r.tobytes(),'little') for r in
            np.packbits(hits,axis=1,bitorder='little')]

def bits(a):
    while a:
        b=a&-a
        yield b.bit_length()-1
        a-=b

def main():
    start=monotonic()
    for m in (15,5,3,1):
        oid,reps,sz=group_orbits(m)
        ranks=[x.bit_count() for x in reps]
        N=len(reps)
        print('multiplier order',m,'orbit counts by rank',
              [ranks.count(i) for i in range(17)],flush=True)
        if m==15:
            full=(oid,reps,sz,ranks)
    oid,reps,sz,ranks=full
    N=len(reps)
    rankmask=[sum(1<<j for j,k in enumerate(ranks) if k==i) for i in range(17)]
    # For every representative face and trace, P is exactly the set of
    # member-orbits that supply that trace. OR across selected orbits
    # gives a full trace mask iff every P meets the selection.
    faces={k:[(s,providers(s,oid,N)) for s in reps if s.bit_count()==k]
           for k in (7,8)}
    for k in (6,7,8,9,10):
        counts=[sum(sz[int(oid[s])] for s,P in faces[j]
                    if all(p&rankmask[k] for p in P)) for j in (7,8)]
        print('full layer',k,'size',comb(16,k),'h7,h8',counts,
              'delta',10*(comb(16,k)-8008)-3*counts[0],flush=True)

    # Exact width after forbidding a trace: integral weighted Dilworth
    # matching on the orbit poset. A zero-capacity orbit can still relay
    # a path witnessing strict inclusion between retained orbits.
    L=[]; R=[]; cap=[]
    def edge(a,b,c):
        L.append(a); R.append(b); cap.append(c)
    for i,w in enumerate(sz): edge(2*N,i,w)
    for i,w in enumerate(sz): edge(N+i,2*N+1,w)
    for i,s in enumerate(reps):
        edge(N+i,i,65537)
        for j in {int(oid[s|(1<<b)]) for b in range(16) if not s>>b&1}:
            edge(i,N+j,65537)
    row=np.array(L); col=np.array(R); cap=np.array(cap,dtype=np.int32)
    def width(forbidden):
        cc=cap.copy()
        idx=np.fromiter(bits(forbidden),dtype=np.int32)
        cc[idx]=0; cc[N+idx]=0
        graph=csr_matrix((cc,(row,col)),shape=(2*N+2,2*N+2))
        return int(cc[:N].sum())-int(maximum_flow(graph,2*N,2*N+1).flow_value)
    assert width(0)==12870
    # The affine hyperplane and one maximum-orbit face of each size
    # probe the cheapest ways to avoid shattering. Complementing the
    # member family pairs traces T and S\T without changing width.
    for j in (8,7):
        fs=faces[j]
        probes=[min(fs,key=lambda f:sz[int(oid[f[0]])]),
                max(fs,key=lambda f:sz[int(oid[f[0]])])]
        for s,P in probes:
            widths={}
            for t in range(1<<(j-1)):
                if P[t] not in widths: widths[P[t]]=width(P[t])
            hist={}
            for t in range(1<<(j-1)):
                k=min(t.bit_count(),j-t.bit_count())
                hist.setdefault(k,[]).append(widths[P[t]])
            print('face',hex(s),'size',j,'orbit',sz[int(oid[s])],
                  'trace weight -> (min width,max width,#width>8008,out of)',
                  {k:(min(v),max(v),sum(x>8008 for x in v),len(v))
                   for k,v in sorted(hist.items())},flush=True)
    print('seconds',round(monotonic()-start,2))
main()
```
