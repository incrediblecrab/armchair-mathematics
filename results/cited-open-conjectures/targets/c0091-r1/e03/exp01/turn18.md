```python
import itertools as I, time
from collections import Counter
import numpy as np

# Replace each of the five final spokes independently by a two-pole, then
# close with the prescribed pentagon. A nonbare network is part of the new
# cap; its far port becomes the corresponding one of the five terminals.
# Test whether one rung induction can handle *every* such final decoration.
t0=time.monotonic()
K=range(4)
S=list(I.permutations(K,2))
idx={p:i for i,p in enumerate(S)}
def norm(t):
    m={c:i for i,c in enumerate(dict.fromkeys(t))}
    return tuple(m[c] for c in t)
U=sorted({norm(s+t) for s,t in I.product(S,repeat=2)})
assert len(U)==7
# Bits are indexed by U, on (left exterior,left port,right port,right exterior).
# From the physical two-pole closure in turn 13 every feasible nonbare
# network contains 12,51,99,or 114. Both 51 and 99 contain the wire mask 1.
atoms=(1,12,114)
assert all(any(h&m==h for h in atoms) for m in (1,12,51,99,114))
pairs=list(I.combinations(range(5),2))
O=[(0,)+s for s in I.permutations(range(1,5)) if s[0]<s[-1]]
pw=np.array([12**j for j in range(5)],dtype=np.int32)
raw=np.arange(12**5,dtype=np.int32)
D0=(raw[:,None]//pw%12).astype(np.int8)
canon=raw.copy()
for f in I.permutations(K):
    r=np.array([idx[f[a],f[b]] for a,b in S],dtype=np.int32)
    canon=np.minimum(canon,r[D0]@pw)
rep,lookup=np.unique(canon,return_inverse=True)
N=len(rep); D=D0[rep]
own,forbid=np.array(S,dtype=np.int8)[D].transpose(2,0,1)
ids=np.array([[idx.get((a,b),-1) for b in K] for a in K],dtype=np.int32)
allow=np.array([[c for c in K if c not in t] for t in S],dtype=np.int32)
def missing(a,b,c): return b if b==c else 6-a-b-c
def pack(a): return int.from_bytes(np.packbits(a,bitorder="little").tobytes(),"little")
def unpack(m):
    return np.append(np.unpackbits(np.frombuffer(m.to_bytes((N+7)//8,"little"),dtype=np.uint8),
                                    bitorder="little",count=N).astype(bool),False)
P=[p for p in I.product(K,repeat=5) if all(p[i]!=p[i-1] for i in range(5))]
assert len(P)==240
boot=np.zeros((12,N+1),dtype=bool)
for p in P:
    f=tuple(missing(p[i],p[i-1],p[(i+1)%5]) for i in range(5))
    for j,o in enumerate(O):
        boot[j,lookup[sum(12**v*idx[p[i],f[i]] for i,v in enumerate(o))]]=True
assert all(boot.sum(axis=1)==10)

compat={}
for h in atoms:
    table=np.zeros((12,12),dtype=bool)
    for i,(x,f) in enumerate(S):
        for j,(e,g) in enumerate(S):
            table[i,j]=any(h>>U.index(norm((x,l,r,e)))&1
                           for l in K if l not in (x,f) for r in K if r not in (e,g))
            if h==1: assert table[i,j]==(x!=e and e!=f and x!=g)
    compat[h]=table
    print('network mask',h,'list-to-list compatible pairs of 144',int(table.sum()),flush=True)
B={(i,h,t):pack(compat[h][D[:,i],t]) for i in range(5) for h in atoms for t in range(12)}
def topchoice(hs):
    m=0
    for p in P:
        x=(1<<N)-1
        for i,h in enumerate(hs):
            f=missing(p[i],p[i-1],p[(i+1)%5])
            x&=B[i,h,idx[p[i],f]]
        m|=x
    return m

ts={hs:topchoice(hs) for hs in I.product(atoms,repeat=5)}
wire=(1,)*5
assert ts[wire].bit_count()==5880
common=(1<<N)-1
for v in ts.values(): common&=v
mins=[]
for a in sorted(set(ts.values()),key=lambda z:(z.bit_count(),z)):
    if not any((a&b)==b for b in mins): mins.append(a)
print('243 decorated closures; distinct targets',len(set(ts.values())),
      'inclusion-minimal targets',len(mins),'min/max target size',
      min(v.bit_count() for v in ts.values()),max(v.bit_count() for v in ts.values()),
      'size of common target',common.bit_count(),flush=True)

moves=[]
for i,j in pairs:
    base=rep-D[:,i].astype(np.int32)*pw[i]-D[:,j].astype(np.int32)*pw[j]
    J=np.full((4,N+1),N,dtype=np.int16)
    for h,(r,s) in enumerate(I.product(range(2),repeat=2)):
        a=allow[D[:,i],r]; b=allow[D[:,j],s]
        g=a!=b
        x=own[g,i]; y=own[g,j]; a=a[g]; b=b[g]
        fa=np.where(x==b,x,6-a-x-b); fb=np.where(y==a,y,6-b-y-a)
        J[h,np.flatnonzero(g)]=lookup[base[g]+pw[i]*ids[a,fa]+pw[j]*ids[b,fb]]
    moves.append(J)
def pre(v,m): return v[m[0]]|v[m[1]]|v[m[2]]|v[m[3]]
def fixed(top):
    B1=np.array([pre(top,j) for j in moves])
    W=np.array([[pre(b,j) for b in B1] for j in moves]); base=W.copy()
    for it in range(1,21):
        new=W.copy()
        for a,b in I.product(range(10),repeat=2):
            for d in range(10): new[a,b]&=pre(W[b,d],moves[a])
        if np.array_equal(new,W): break
        W=new
        if not W.any(): break
    assert not (W&~base).any()
    assert all(not (W[a,b]&~pre(W[b,c],moves[a])).any() for a,b,c in I.product(range(10),repeat=3))
    return [top[None,:],B1,W.reshape(100,N+1)],it
def margins(tabs):
    return tuple(min(int(np.count_nonzero(boot&v,axis=1).min()) for v in vs) for vs in tabs)
def orbit(h):
    return {q[j:]+q[:j] for q in (h,h[::-1]) for j in range(5)}
def key(h): return min(orbit(h))

tabs,it=fixed(unpack(common))
margin=margins(tabs)
print('common induction passes',it,'minimum winning states',int(tabs[2].sum(axis=1).min()),
      'minimum pentagonal seed intersections (zero,one,at least two rungs)',margin,
      'elapsed',round(time.monotonic()-t0,1),flush=True)
if min(margin)>0:
    print('ALL LENGTHS: all 243 terminal network choices certified simultaneously for the pentagonal seed.',flush=True)
else:
    # The final decoration is known before choosing the cap colouring,
    # so partitioning target sets is legitimate. In each group only use
    # their intersection, and split if this sufficient certificate fails.
    atoms_min=set(mins)
    hslist=sorted({key(h) for h,m in ts.items() if m in atoms_min})
    assert all(any(ts[h]==v for H in hslist for h in orbit(H)) for v in mins)
    groups=[]; failed=[]
    def visit(hs):
        v=(1<<N)-1
        for h in hs: v&=ts[h]
        t,it=fixed(unpack(v))
        mg=margins(t)
        if min(mg)>0:
            groups.append((len(hs),mg,int(t[2].sum(axis=1).min())))
        elif len(hs)==1:
            failed.append((hs[0],mg))
        else:
            q=len(hs)//2
            visit(hs[:q]); visit(hs[q:])
    visit(hslist)
    print('minimal target dihedral representatives',len(hslist),'certified groups',groups,
          'unresolved individual representatives',failed,'elapsed',round(time.monotonic()-t0,1),flush=True)
    if not failed: print('ALL LENGTHS: every final decoration certified for the pentagonal seed.',flush=True)
```
