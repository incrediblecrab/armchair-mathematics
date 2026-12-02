```python
# The Golay coset graphs do not exhaust the sporadic graphs coming from
# Golay codes. Use the actual blocks of the Witt designs as vertices.
# First recognize DR parents on blocks by direct all-root neighbor counts;
# only then treat their graph distances as relations for the fusion test.
from collections import Counter, defaultdict
from itertools import combinations
import numpy as np
import sympy as sp

def golay_supports(q, generator, weights):
    n = 23 if q == 2 else 11
    H = np.zeros(((n+1)//2, n+1), dtype=np.int16)
    for i in range(len(H)):
        H[i, i:i+len(generator)] = generator
    H[:, -1] = -H[:, :-1].sum(axis=1) % q
    assert not np.any(H @ H.T % q)
    coeff = np.arange(q**len(H))[:, None] // (q**np.arange(len(H))) % q
    support = (coeff @ H % q) != 0
    masks = support @ (1 << np.arange(n+1))
    return {w: sorted(set(map(int, masks[support.sum(axis=1)==w]))) for w in weights}

binary = golay_supports(2, [1,1,0,0,0,1,1,1,0,1,0,1], [8,12])
ternary = golay_supports(3, [2,2,1,2,0,1], [6])
designs = [("Witt octads",24,8,binary[8]), ("Witt dodecads",24,12,binary[12]),
           ("small Witt hexads",12,6,ternary[6])]
assert [len(t[-1]) for t in designs] == [759,2576,132]

def bit_indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit

def root_array(adj, root):
    n = len(adj)
    layers = [1 << root]
    seen = layers[0]
    while True:
        targets = 0
        for v in bit_indices(layers[-1]):
            targets |= adj[v]
        new = targets & ~seen
        if not new: break
        layers.append(new)
        seen |= new
    if seen.bit_count()!=n: return "disconnected",None
    d = len(layers)-1
    if d<5: return "root eccentricity<5",None
    b,c = [],[]
    for h,L in enumerate(layers):
        prev = layers[h-1] if h else 0
        nxt = layers[h+1] if h<d else 0
        first = (L & -L).bit_length()-1
        counts = tuple((adj[first]&Z).bit_count() for Z in (prev,L,nxt))
        if any(tuple((adj[v]&Z).bit_count() for Z in (prev,L,nxt))!=counts
               for v in bit_indices(L)):
            return "unequal",None
        if h: c.append(counts[0])
        if h<d: b.append(counts[2])
    return "DR",(tuple(b),tuple(c))

def recognize_graph(adj):
    if any(v.bit_count()!=adj[0].bit_count() for v in adj):
        return "irregular",None
    status,ia = root_array(adj,0)
    if not ia: return status,None
    for root in range(1,len(adj)):
        if root_array(adj,root)!=("DR",ia):
            return "unequal",None
    return "DR",ia

def choices(items):
    for t in range(1,len(items)+1):
        yield from combinations(items,t)

parents = defaultdict(list)
for name,n,w,B in designs:
    tally = Counter()
    # Fix p coordinates in and t-p coordinates out. The specified actual
    # sets suffice; no coordinate-transitivity claim is used for the test.
    for t in range(6):
        for p in range(t+1):
            required,marked = (1<<p)-1,(1<<t)-1
            V = [v for v in B if v&marked==required]
            if len(V)<6: continue
            # A finer version also distinguishes the two residual classes
            # in which an octad/dodecad/hexad meets a separately marked
            # block in exactly h points. Use a fixed block not chosen from V.
            systems = [("all",V)]
            if t<=2:
                for h in sorted({(v&B[0]).bit_count() for v in V}):
                    Y = [v for v in V if (v&B[0]).bit_count()==h]
                    if 6<=len(Y)<len(V):
                        systems.append((("intersection",h,"with",hex(B[0])),Y))
            for tag,Y in systems:
                N = len(Y)
                F = ((np.asarray(Y,dtype=np.int32)[:,None]>>np.arange(n))&1).astype(np.int8)
                overlap = F @ F.T
                sizes = tuple(int(z) for z in np.unique(overlap) if z<w)
                # Build a symmetric loop-free adjacency list for each
                # intersection size, packed into Python integer bitsets.
                rel = {}
                for s in sizes:
                    rows = np.packbits(overlap==s,axis=1,bitorder="little")
                    rel[s] = [int.from_bytes(row.tobytes(),"little") for row in rows]
                for S in choices(sizes):
                    adj = rel[S[0]].copy()
                    for s in S[1:]:
                        adj = [a|b for a,b in zip(adj,rel[s])]
                    status,ia = recognize_graph(adj)
                    tally[status] += 1
                    if ia:
                        parent=(name,t,p,tag,N,S)
                        parents[ia].append(parent)
                        print("VERIFIED WITT PARENT",parent,ia)
    print("WITT SCREEN",name,dict(tally),"total",sum(tally.values()))

def fusions(ia):
    bb,cc=ia; d=len(bb); b=bb+(0,); c=(0,)+cc
    a=[b[0]-b[j]-c[j] for j in range(d+1)]
    T=np.diag(a).astype(object)+np.diag(bb,1)+np.diag(cc,-1)
    M=[np.eye(d+1,dtype=object),T]
    for j in range(1,d):
        Z=T@M[j]-a[j]*M[j]-b[j-1]*M[j-1]
        assert not np.any(Z%c[j+1])
        M.append(Z//c[j+1])
    assert np.all(T@M[-1]==a[-1]*M[-1]+b[-2]*M[-2])
    assert all(np.all(Z>=0) for Z in M) and np.all(sum(M)==sum(M)[0,:])
    for r in range(1,(d if d<=12 else 2)+1):
        for S in combinations(range(1,d+1),r):
            B=sum(M[j] for j in S)
            L=[[0]]; unseen=set(range(1,d+1))
            while True:
                w=B[:,L[-1]].sum(axis=1)
                new=sorted(t for t in unseen if w[t])
                if not new: break
                L.append(new); unseen.difference_update(new)
            if unseen: yield S,"disconnected",None; continue
            if len(L)<6: yield S,"small",None; continue
            C=np.stack([B[:,v].sum(axis=1) for v in L],axis=1)
            if any(np.any(C[v]!=C[v[0]]) for v in L):
                yield S,"unequal",None; continue
            Q=C[[v[0] for v in L]]
            new=tuple(map(int,np.diag(Q,1))),tuple(map(int,np.diag(Q,-1)))
            if S==(1,): assert new==ia
            yield S,"DR",new

out=defaultdict(list); tally=Counter()
for ia,orig in parents.items():
    for S,status,new in fusions(ia):
        tally[status]+=1
        if new: out[new].append((orig[0],S))
print("WITT FUSIONS",len(parents),"distinct parent arrays",dict(tally),
      "distinct output arrays",len(out))

x=sp.Symbol("x")
for (bb,cc),orig in out.items():
    d=len(bb); k=bb[0]; b=bb+(0,); c=(0,)+cc
    a=[k-b[t]-c[t] for t in range(d+1)]
    p,Q=1,x-a[0]
    for j in range(1,d+1): p,Q=Q,sp.expand((x-a[j])*Q-b[j-1]*c[j]*p)
    roots=sorted((I,f) for f,e in sp.factor_list(Q)[1]
                 for I,m in sp.Poly(f,x).intervals(eps=sp.Rational(1,10**40)))
    assert len(roots)==d+1 and roots[-1][0]==(k,k)
    assert all(roots[j][0][1]<roots[j+1][0][0] for j in range(d))
    (l,r),f=roots[-2]
    def rem(z): return sp.rem(z,f,x,domain=sp.QQ)
    u=[sp.Integer(1),rem(x/k)]
    for j in range(1,d): u.append(rem(((x-a[j])*u[-1]-c[j]*u[-2])/b[j]))
    assert rem((x-a[d])*u[-1]-c[d]*u[-2])==0
    def D(i,j): return rem(i*i*(1-u[j])-j*j*(1-u[i]))
    def sign(z):
        if z==0:return 0
        lo=hi=0
        for coef in sp.Poly(z,x).all_coeffs():
            vals=(l*lo,l*hi,r*lo,r*hi)
            lo=min(vals)+coef; hi=max(vals)+coef
        assert lo>0 or hi<0
        return 1 if lo>0 else -1
    print("SCORED WITT",orig,(bb,cc),"theta1",f,(l,r),"cosines",u)
    for i in range(d//2+1,d-1):
        g,h=D(i,d-1),D(i,d)
        m=g if sign(g-h)<=0 else h
        print("  i,D1,D2,signs,comparison of min(D1,D2) to -1352/253:",
              i,g,h,sign(g),sign(h),sign(m+sp.Rational(1352,253)))
    print("  endpoint sign",sign(D(d-1,d)))
```
