```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
import numpy as np

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def matching_cliques():
    return [(63 ^ (1 << i)) | (1 << (6+i)) for i in range(6)] + [
        ((63 ^ (1 << i)) << 6) | (1 << i) for i in range(6)]

def add(g,m):
    return [s | (((m >> i) & 1) << len(g)) for i,s in enumerate(g)] + [m]

def graphcheck(g):
    n=len(g)
    assert all(not (s>>i&1) and s>>n==0 and
               all(g[j]>>i&1 for j in bits(s)) for i,s in enumerate(g))
    assert all(g[i]&63 for i in range(6,n))
    def grow(u,av,depth):
        if depth==6: return 1
        nxt=av & ~(g[u] | (1<<u))
        return sum(grow(v,nxt,depth+1) for v in bits(g[u]&av))
    return sum(grow(i,((1<<n)-1)^(1<<i),1) for i in range(n))//2

# Rebuild the actual 55-vertex representative model printed in turn 12.
rows=[34900698088858063,36028522141045235,36028796884726265,36028797018927610,33776997205209596,36028797018567669,36028719642047478,36028797015291371,36028797015291373,24769797946865134,36028796947658459,36028791641864029,36028796935075742,31525197358036951,34339946801919975,36028796616292827,36028649983441373,36028796213656030,36028787346897643,36028786281544557,36028784125672366,3201761485257687,7841699749428199,36028762659224949,36028728299224502,7283027314998727,35955404617801231,35744298385276439,36025498484080167,36007081664310835,36024381792583262,35984816553852526,35973821437574774,35967061159050876,35535940931813021,34973257266364077,35535666053906101,35324972071124668,34902733836250872,33776997203115803,31525188768104235,27021434553368377,18014235300724538]
g0=matching_cliques()
for s in rows: g0=add(g0,s&((1<<len(g0))-1))
assert g0[12:]==rows

# A smaller reproducible stress test. U is a clique, with u(j,t) seeing
# exactly q_(j+t mod 6) in Q and exactly P minus p_j in the second clique.
# Against two Q cops and p_j, three choices t=0,1,2 always leave a safe
# U vertex. This reply persists across moves, not just for one departure.
g1=matching_cliques()
for j in range(6):
    for t in range(3):
        g1=add(g1,(1<<((j+t)%6))|((63^(1<<j))<<6)|
               (((1<<len(g1))-1)^4095))

def game(g,k,pieces,cap):
    # Cops move on the indicated induced vertex set. Robber uses all vertices.
    # cap limits simultaneous cops outside Q, not how often cops may depart.
    n=len(g); d=len(pieces); full=(1<<n)-1
    assert n<64
    closed=[s|1<<i for i,s in enumerate(g)]
    v=np.array([closed[i] for i in pieces],dtype=np.uint64)
    e=np.array([int(i>=6) for i in pieces],dtype=np.int8)
    shape=(d,)*k
    occupied=np.zeros(shape,dtype=np.uint64)
    outside=np.zeros(shape,dtype=np.int8)
    for ax in range(k):
        ix=(1,)*ax+(d,)+(1,)*(k-ax-1)
        occupied |= v.reshape(ix)
        outside += e.reshape(ix)
    legal=outside<=cap
    t=np.uint64(full)^occupied
    t[~legal]=0
    ix=tuple(np.array(list(combinations_with_replacement(range(d),k))).T)
    valid=legal[ix]
    opens=int(np.count_nonzero(valid))
    moves=[[j for j,u in enumerate(pieces) if closed[s]>>u&1] for s in pieces]
    tabs=[]
    for off in range(0,n,8):
        tab=[0]
        for h in closed[off:off+8]: tab += [x|h for x in tab]
        tabs.append(np.array(tab,dtype=np.uint64))
    trace=[]; firstempty=None
    while True:
        stats=t[ix][valid]
        trace.append((sum(int(z).bit_count() for z in stats),int(np.count_nonzero(stats))))
        if firstempty is None and trace[-1][1]<opens:
            c=next(c for c in combinations_with_replacement(range(d),k) if legal[c] and not t[c])
            firstempty=(len(trace)-1,tuple(pieces[i] for i in c))
        h=np.zeros_like(t)
        for j,tab in enumerate(tabs): h |= tab[(t>>(8*j))&255]
        h[~legal]=np.uint64(full)
        for ax in range(k):
            z=np.moveaxis(h,ax,0); out=np.empty_like(z)
            for i,ds in enumerate(moves): out[i]=np.bitwise_and.reduce(z[ds],axis=0)
            h=np.moveaxis(out,0,ax)
        u=t&h
        if np.array_equal(u,t): break
        t=u
    return t,trace,firstempty,opens

A=(0,1,2); B=(3,4,5)
for name,g in (("turn-12 model",g0),("cyclic U",g1)):
    print(name,"vertices",len(g),"edges",sum(s.bit_count() for s in g)//2,
          "induced P6s",graphcheck(g),flush=True)
    unrestricted=[]
    for label,k,d,cap in [
        ("Q only",3,6,0),("at most one P, others Q",3,12,1),
        ("Q and P unrestricted",3,12,3),("at most one arbitrary outside",3,len(g),1),
        ("unrestricted one",1,len(g),1),("unrestricted two",2,len(g),2),
        ("unrestricted three",3,len(g),3)]:
        t,tr,empty,opens=game(g,k,list(range(d)),cap)
        print(label,"openings",opens,"(states,nonempty openings)",tr,
              "first empty",empty,"fixed A and B sizes",
              (int(t[A]).bit_count(),int(t[B]).bit_count()) if k==3 else "-",flush=True)
        if label.startswith("unrestricted") and empty is not None: unrestricted.append(k)
        if name=="cyclic U" and label=="at most one P, others Q":
            assert tr[-1][1]==opens and (int(t[A])>>21&1) and (int(t[B])>>6&1)
            print("winning A robber u(3,0)=21, B switch to p0=6;",
                  "fixed replies from 21 after departure to p0 + opposite pair",
                  [(p,list(bits(int(t[tuple(sorted((6,)+p))])&(g[21]|1<<21))))
                   for p in combinations(B,2)])
    print("exact cop number",min(unrestricted) if unrestricted else ">3",flush=True)
    if not unrestricted:
        print("candidate full adjacency",g,flush=True)
```
