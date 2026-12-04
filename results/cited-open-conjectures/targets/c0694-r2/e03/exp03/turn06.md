```python
from itertools import permutations, combinations
from collections import Counter
from math import factorial
from pathlib import Path
import numpy as np

# Seek a smaller independently checkable mod-25 certificate for the SAME
# cover. First restrict a putative K-invariant solution to its C5 symmetry.
# The matching stabilizer contains C5: pair its two 5-cycles equivariantly.
def dual25(A,q):
    n=len(q)
    B=A.copy()%25
    b=q.copy()%25
    U=np.eye(n,dtype=np.int64)
    r=0
    ranks=[]
    for mod in (25,5):
        while r<n:
            nz=np.flatnonzero(B[r:,r:]%5)
            if not len(nz): break
            i,j=divmod(int(nz[0]),n-r); i+=r; j+=r
            B[[r,i]]=B[[i,r]]; B[:,[r,j]]=B[:,[j,r]]
            b[[r,i]]=b[[i,r]]; U[[r,i]]=U[[i,r]]
            f=B[r+1:,r].copy()*pow(int(B[r,r]),-1,mod)%mod
            B[r+1:,r:]=(B[r+1:,r:]-f[:,None]*B[r,r:])%mod
            b[r+1:]=(b[r+1:]-f*b[r])%mod
            U[r+1:]=(U[r+1:]-f[:,None]*U[r])%25
            r+=1
        ranks.append(r)
        bad=np.flatnonzero(b[r:]%5)
        if len(bad):
            d=125//mod
            w=U[r+int(bad[0])]%d
            assert np.all(w@A%d==0) and int(w@q)%d
            return ranks,(d,int(w@q)%d,w.tolist())
        B[r:,r:]//=5; b[r:]//=5
    return ranks,None

H=np.empty((322560,16),np.uint8)
z=0
for a,b,c,d in permutations(range(1,16),4):
    if c==a^b or d in (a^b,a^c,b^c,a^b^c): continue
    L=[0]
    for v in (a,b,c,d): L += [x^v for x in L]
    H[z:z+16]=np.arange(16,dtype=np.uint8)[:,None]^np.array(L,np.uint8)
    z+=16
assert z==len(H)
T=list(combinations(range(16),2))
Pswap=np.tile(np.arange(16,dtype=np.uint8),(120,1))
for j,(a,b) in enumerate(T): Pswap[j,a],Pswap[j,b]=b,a
pc=np.array([[16*min(i,j)+max(i,j) for j in range(16)] for i in range(16)],np.uint8)
def enc(paircodes):
    e=np.sort(paircodes,axis=-1)
    w=np.zeros(e.shape[:-1],dtype=np.uint64)
    for i in range(e.shape[-1]): w=(w<<np.uint64(8))|e[...,i]
    return w
def dec(w,m):
    return [((w>>(8*i+4))&15,(w>>(8*i))&15) for i in range(m)]

def match_projection(m):
    base=[(pow(3,i,11),2*pow(3,i,11)%11) for i in range(5)]
    base+=list(zip([0,12,14],[11,13,15]))[:m-5]
    keys=[int(enc(np.array([pc[a,b] for a,b in base])))]
    orbs=[]; adj=[]
    while len(orbs)<len(keys):
        u,v=np.array(dec(keys[-1],m)).T
        orbs.append(np.unique(enc(pc[H[:,u],H[:,v]])))
        adj.append(enc(pc[Pswap[:,u],Pswap[:,v]]))
        missing=np.unique(np.concatenate(adj))
        for orb in orbs:
            idx=np.minimum(np.searchsorted(orb,missing),len(orb)-1)
            missing=missing[orb[idx]!=missing]
            if not len(missing): break
        if len(missing): keys.append(int(missing[0]))
    total=factorial(16)//(factorial(16-2*m)*2**m*factorial(m))
    assert sum(map(len,orbs))==total
    adj=np.array(adj)
    n=len(keys)
    A=np.empty((n,n),np.int64); q=[]
    stab=factorial(16)//total
    for i,orb in enumerate(orbs):
        idx=np.minimum(np.searchsorted(orb,adj),len(orb)-1)
        A[i]=(orb[idx]==adj).sum(axis=1)
        qi,rem=divmod(len(orb)*stab,2*5*len(H))
        assert not rem
        q.append(qi)
    q=np.array(q)
    assert np.all(A.sum(axis=0)==120) and np.array_equal(A@q,120*q)
    assert q.sum()==6486480
    return A,q,keys

cache=Path("square55_matching_8.npz")
if cache.exists():
    with np.load(cache) as f: A,q,keys=f["A"],f["q"],list(map(int,f["keys"]))
else:
    A,q,keys=match_projection(8)
ranks,cert=dual25(A,q)
print("8-edge projection:",len(q),"pivot counts",ranks,"dual",cert,flush=True)
if cert:
    print("Matching representatives as hex strings of sorted edge bytes:",
          [f"{i:016x}" for i in keys],"q:",q.tolist(),flush=True)
else:
    # Larger overgroup J=M12 x S4 contains K and has a much smaller
    # projection than M11 x S4. Construct M12 from the Witt design.
    def perm(cycles):
        w=list(range(11))
        for c in cycles:
            for i,j in zip(c,c[1:]+c[:1]): w[i]=j
        return tuple(w)
    gens=[perm([list(range(11))]),perm([[2,6,10,7],[3,9,4,5]])]
    W=[tuple(range(11))]; seen=set(W)
    for w in W:
        for s in gens:
            v=tuple(s[i] for i in w)
            if v not in seen: seen.add(v); W.append(v)
    assert all(tuple((a*x+b)%11 for x in range(11)) in seen
               for a in (1,3,4,5,9) for b in range(11))
    norm={tuple(w.index(i) for i in range(4)):w+(11,) for w in W}
    assert len(norm)==len(W)==7920
    pent=set()
    used=set()
    for c in combinations(range(11),5):
        if c in used: continue
        O={tuple(sorted(w[i] for i in c)) for w in W}
        used.update(O)
        if len(O)==66: pent=O; break
    assert len(pent)==66
    hexads={tuple(sorted(c+(11,))) for c in pent}
    hexads|={tuple(i for i in range(12) if i not in c) for c in hexads}
    assert len(hexads)==132
    for tail in permutations(range(4,11)):
        ext=(11,1,2,3)+tail+(0,)
        if all(tuple(sorted(ext[i] for i in c)) in hexads for c in hexads): break
    else: raise AssertionError("no Witt design automorphism")
    # right-transports taking an arbitrary label to 11
    R=[tuple(ext[(i-x)%11] if i<11 else ext[11] for i in range(12))
       for x in range(11)]+[tuple(range(12))]
    G={tuple(w[r[i]] if r[i]!=11 else 11 for i in range(12)) for r in R for w in W}
    assert len(G)==95040
    for s in [g+(11,) for g in gens]+[ext]:
        assert all(tuple(s[i] for i in g) in G for g in G)
    del G
    def normalize(v):
        r=R[v[0]]
        v=tuple(r[i] for i in v)
        w=norm[v[1:5]]
        return tuple(w[i] for i in v)
    P=[(11,0,1,2,3)+p for p in permutations(range(4,11))]
    ix={p:i for i,p in enumerate(P)}
    transport={}; ids=[]; reps=[]; sizes=[]
    for j,S in enumerate(((0,1,2,3),(0,1,2,4))):
        C=tuple(i for i in range(16) if i not in S)
        mask=(1<<H[:,S].astype(np.int32)).sum(axis=1)
        masks,first=np.unique(mask,return_index=True)
        for mask0,f in zip(masks,first):
            assert int(mask0) not in transport
            transport[int(mask0)]=(j,tuple(map(int,H[f,list(C)])))
        acts=[tuple(C.index(int(h[i])) for i in C) for h in H[mask==sum(1<<i for i in S)]]
        ID=[-1]*len(P)
        for start,p in enumerate(P):
            if ID[start]>=0: continue
            orbit={ix[normalize(tuple(p[i] for i in ac))] for ac in acts}
            for u in orbit:
                assert ID[u]==-1
                ID[u]=len(reps)
            inv=[None]*16
            for i,v in zip(C,p): inv[i]=v
            for i,v in zip(S,range(12,16)): inv[i]=v
            reps.append(inv)
            qi,rem=divmod(len(orbit)*len(masks)*95040*24,2*55*len(H))
            assert not rem
            sizes.append(qi)
        ids.append(ID)
    assert len(transport)==1820 and sum(sizes)==589680
    def ident(g):
        j,C=transport[sum(1<<i for i,v in enumerate(g) if v>=12)]
        return ids[j][ix[normalize(tuple(g[i] for i in C))]]
    n=len(reps); A=np.zeros((n,n),np.int64); q=np.array(sizes)
    for j,g in enumerate(reps):
        assert ident(g)==j
        for u,v in T:
            h=g.copy(); h[u],h[v]=h[v],h[u]
            A[ident(h),j]+=1
    assert np.all(A.sum(axis=0)==120) and np.array_equal(A@q,120*q)
    ranks,cert=dual25(A,q)
    print("M12 x S4 projection:",n,"pivot counts",ranks,"dual",cert,flush=True)
    if cert:
        print("Representatives (hex inverse one-line):",
              ["".join(format(i,"x") for i in g) for g in reps],"q:",q.tolist(),flush=True)
    else:
        A,q,keys=match_projection(7)
        ranks,cert=dual25(A,q)
        print("7-edge projection:",len(q),"pivot counts",ranks,"dual",cert,flush=True)
        if cert:
            print("Matching representatives:",[f"{i:014x}" for i in keys],"q:",q.tolist(),flush=True)
```
