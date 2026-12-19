```python
from pathlib import Path
import sys
root = Path("/tmp/wheel_sectors_5w1qxrwl")
sys.path.insert(0, str(root))
(root / "tables.py").write_text(r'''
from sectors import *
import numpy as np

def normalize(cs):
    m={0:0}
    return tuple(m.setdefault(c,len(m)) for c in cs)

@lru_cache(None)
def patterns(P):
    return tuple(sorted({normalize(tuple(c[sorted(set(P)).index(u)] for u in P))
                         for c in product(range(4),repeat=len(set(P)))}))

@lru_cache(None)
def private_digits(k):
    x=np.arange(4**k,dtype=np.uint32)
    return [((x>>(2*i))&3).astype(np.uint8)[None,:] for i in range(k)]

pop=np.array([i.bit_count() for i in range(16)],dtype=np.uint8)

def enumerate_sector(s):
    P,E=s
    pats=patterns(P)
    public={0,*P}
    private=sorted({x for e in E for x in e}-public)
    N={x:set() for x in public|set(private)}
    for u,v in E:
        N[u].add(v); N[v].add(u)
    bits={0:np.uint8(1)}
    for j,u in enumerate(P):
        bits[u]=(1<<np.array([p[j] for p in pats],dtype=np.uint8))[:,None]
    for u,x in zip(private,private_digits(len(private))):
        bits[u]=np.uint8(1)<<x
    def mask(u):
        m=np.uint8(0)
        for v in N[u]: m=m|bits[v]
        return m
    ok=np.ones((len(pats),4**len(private)),dtype=bool)
    for u in private:
        ok &= pop[mask(u)]>=min(3,len(N[u]))
    # One row means simultaneous attainability by ONE private assignment.
    # Low to high nibbles: left inner, left outer, right inner, right outer, hub.
    rows=np.broadcast_to(np.arange(len(pats),dtype=np.uint32)[:,None]<<20,ok.shape).copy()
    for j,u in enumerate((*P,0)):
        rows |= np.asarray(mask(u),dtype=np.uint32)<<(4*j)
    return np.unique(rows[ok])

def literal_rows(s,table,cs):
    """Expand only the requested actual port coloring, keeping the hub fixed at 0."""
    P,E=s
    p=normalize(cs)
    j=patterns(P).index(p)
    raw=table[np.searchsorted(table,j<<20):np.searchsorted(table,(j+1)<<20)]
    # For absent port colors, any bijective completion works: all private
    # assignments, including permutations of unused colors, were enumerated.
    m=dict(zip((0,*p),(0,*cs)))
    m.update(zip(sorted(set(range(4))-m.keys()),sorted(set(range(4))-set(m.values()))))
    lut=np.array([sum(1<<m[c] for c in range(4) if x>>c&1) for x in range(16)],dtype=np.uint8)
    return tuple(lut[(raw>>(4*k))&15] for k in range(5))
''')
from tables import *
A=alphabet()
S=list(A)
T=[enumerate_sector(s) for s in S]
lengths=np.array([len(t) for t in T])
offset=np.r_[0,np.cumsum(lengths)]
np.savez(root/"rows.npz",offset=offset,data=np.concatenate(T))

# With cyclic inner colors 1,2,3 and every inner edge present, each inner
# vertex already sees 0 and the other two inner colors. Only split outer
# ports still need seam checks. Determine how many exact projected letter
# types remain for this particularly useful mixed-word test.
def projected(s,t):
    (a,A,b,B),E=s
    if edge(a,b) not in E: return None
    d=tuple(min(2,sum(v in e for e in E)-1) if split else -1
            for v,split in [(A,A!=a),(B,B!=b)])
    ent=[]
    for x,y in product(range(4) if A!=a else (1,),range(4) if B!=b else (2,)):
        _,l,_,r,_=literal_rows(s,t,(1,x,2,y))
        # >=3 colors is an already satisfied outer vertex; retain joint masks.
        l=np.where(pop[l]>=3,15,l) if A!=a else np.zeros_like(l)
        r=np.where(pop[r]>=3,15,r) if B!=b else np.zeros_like(r)
        ent.append(tuple(np.unique((l.astype(np.uint16)<<4)|r).tolist()))
    return (d,tuple(ent))
proj=[projected(s,t) for s,t in zip(S,T)]
import pickle
with (root/"proj.pkl").open("wb") as f: pickle.dump((S,proj),f)
print("exact simultaneous rows",int(lengths.sum()),"per-sector min/max",int(lengths.min()),int(lengths.max()))
for P in sorted({p for p,e in S}):
    ids=[i for i,(p,e) in enumerate(S) if p==P]
    h=Counter(proj[i] for i in ids if proj[i] is not None)
    supported=Counter(sum(bool(rows) for rows in sig[1]) for sig in h for _ in range(h[sig]))
    print("ports",P,"normal sectors",sum(h.values()),"distinct projected types",len(h),
          "number of supported outer-color tuples -> sectors",sorted(supported.items()))
missing=[(A[s],s) for i,s in enumerate(S) if proj[i] is None]
print("sectors missing their inner edge:",missing[:8],"total",len(missing))
```
