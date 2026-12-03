```python
from collections import Counter, defaultdict
from itertools import combinations
from threading import Timer
import networkx as nx
import numpy as np
from pysat.formula import IDPool
from pysat.solvers import Glucose4

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def transpose(F, n):
    return tuple(sum(1 << i for i,v in enumerate(F) if v >> j & 1)
                 for j in range(n))

# Regenerate in this run. No cutoff on component order other than h+1.
parts = [(1,0,(0,)), (0,1,())]
for n in range(2,14):
    for G in nx.nonisomorphic_trees(n):
        co = nx.bipartite.color(G)
        def signature(i,p):
            return tuple(sorted(signature(j,i) for j in G[i] if j != p))
        roots = [(signature(i,None),co[i]) for i in nx.center(G)]
        seen = set()
        for flip in range(2):
            key = min((z,c^flip) for z,c in roots)
            if key in seen:
                continue
            seen.add(key)
            A = [i for i in G if co[i] == flip]
            B = [i for i in G if co[i] != flip]
            parts.append((len(A),len(B),tuple(
                sum(1 << j for j,v in enumerate(B) if v in G[i]) for i in A)))
parts.sort(key=lambda t:(t[0]+t[1],t))

def forests(a,b,k,i=0,F=(),offset=0):
    if k==0:
        if a==b==0:
            yield F
        return
    for j in range(i,len(parts)):
        x,y,H = parts[j]
        if (x+y)*k > a+b:
            break
        if x<=a and y<=b:
            yield from forests(a-x,b-y,k-1,j,F+tuple(v<<offset for v in H),offset+y)

subs = {n: np.array([[(I>>i)&1 for i in range(n)] for I in range(1<<n)],
                    dtype=np.int16) for n in range(6,10)}
sizes = {n: A.sum(axis=1) for n,A in subs.items()}

def shores(F,s):
    r = len(F)
    A = subs[r]
    t = sizes[r]
    H = np.array([[(v>>j)&1 for j in range(s)] for v in F],dtype=np.int16)
    counts = A @ H
    j = (counts!=0).sum(axis=1)
    l = t+3-j                      # number of adjacent low columns
    q = r-l                        # missed low columns
    df = t-j
    mx = df.copy()
    mx[0] = -100
    for i in range(r):
        Z = mx.reshape(-1,2,1<<i)
        np.maximum(Z[:,1,:],Z[:,0,:],out=Z[:,1,:])
    need = np.maximum(5-H.sum(axis=1),0)
    valid = ((t>0) & (l>=t) & (q>=0) & (mx==df)
             & np.all((A==0)|(l[:,None]>=need),axis=1)
             & ((q==0)|(r-t>=np.where(q<=3,3,4)))
             & ((4*q-np.minimum(q,3)+A@need)<=4*r-3))
    out = defaultdict(list)
    for I in np.flatnonzero(valid).tolist():
        singles = {y for y in range(s) if counts[I,y]==1}
        if not singles:
            continue
        outside = sum(1 << y for y in range(s) if counts[I,y]==0)
        for x in bits(I):
            for y in bits(F[x]):
                if y in singles:
                    out[x,y].append((I,outside|(1<<y),0,int(q[I])))
    return out

def joint(F,s,E,opts):
    r = len(F)
    T = transpose(F,s)
    pool = IDPool()
    C = []
    def exact(X,k,g=0):
        p = [-g] if g else []
        C.extend(p+[-v for v in z] for z in combinations(X,k+1))
        C.extend(p+list(z) for z in combinations(X,len(X)-k+1))
    blocks,match = [],[]
    for H in (F,T):
        n = len(H)
        A = [[pool.id() for j in range(n)] for i in range(n)]
        P = [[pool.id() for j in range(n)] for i in range(n)]
        for j in range(n):
            exact([a[j] for a in A],4-(j<3))
            exact([a[j] for a in P],1)
        for i in range(n):
            k = 5-H[i].bit_count()
            if k>0:
                C.extend(list(z) for z in combinations(A[i],n-k+1))
            exact(P[i],1)
            C.extend([-p,a] for p,a in zip(P[i],A[i]))
        blocks.append(A)
        match.append(P)
    A,B = blocks
    rows = [[] for _ in range(15)]
    for x,y in E:
        rows[x].append((y,0))
    for x in range(r):
        rows[x].extend((s+j,a) for j,a in enumerate(A[x]))
    for i in range(s):
        rows[r+i].extend((j,B[j][i]) for j in range(s))
        if i<3:
            rows[r+i].append((s+i,0))
    cols = [[] for _ in range(15)]
    for i,row in enumerate(rows):
        for j,v in row:
            cols[j].append((i,v))

    US,WS,ds = {},{},{}
    for e in E:
        x,y = e
        U = US[e] = [pool.id() for i in range(15)]
        W = WS[e] = [pool.id() for i in range(15)]
        C.extend([[U[x]],[W[y]]])
        for i,row in enumerate(rows):
            for j,v in row:
                if (i,j)!=e:
                    C.append([-U[i],-W[j]]+([-v] if v else []))
        # Augmenting a tight shore by one outside copy must add a neighbor.
        for mat,side,other,skip in ((rows,U,W,y),(cols,W,U,x)):
            for i,adj in enumerate(mat):
                clause = [side[i]]
                for j,v in adj:
                    if j==skip:
                        continue
                    if v:
                        z=pool.id()
                        C.extend([[-z,v],[-z,other[j]]])
                        clause.append(z)
                    else:
                        clause.append(other[j])
                C.append(clause)
        choices,groups,dvars = [],{},{}
        for I,J,a,b in sorted(opts[e]):
            assert I.bit_count()+J.bit_count()+a+b==13
            z=pool.id()
            choices.append(z)
            C.extend([-z,U[i] if I>>i&1 else -U[i]] for i in range(r))
            C.extend([-z,W[j] if J>>j&1 else -W[j]] for j in range(s))
            if (a,b) not in groups:
                g=groups[a,b]=pool.id()
                exact(U[r:],a,g)
                exact(W[s:],b,g)
            C.append([-z,groups[a,b]])
            d=J.bit_count()+b-1
            if d not in dvars:
                dvars[d]=pool.id()
            C.append([-z,dvars[d]])
        ds[e]=dvars
        C.append(choices)

    for idx,V,n in ((0,WS,r),(1,US,s)):
        for v in range(n):
            inc=[e for e in E if e[idx]==v]
            for e,f in combinations(inc,2):
                C.extend([-a,-b] for a,b in zip(V[e],V[f]))
            costs=[[(d if not idx else 11-d,z) for d,z in ds[e].items()] for e in inc]
            mins=[min(d for d,z in L) for L in costs]
            def budget(i,total,lits):
                if total+sum(mins[i:])>10:
                    C.append([-v for v in lits])
                elif i<len(costs):
                    for d,z in costs[i]:
                        budget(i+1,total+d,lits+[z])
            budget(0,0,[])

    with Glucose4(bootstrap_with=C) as S:
        clock=Timer(1.7,S.interrupt)
        clock.start()
        try:
            ok=S.solve_limited(expect_interrupt=True)
        finally:
            clock.cancel()
            clock.join()
        if ok is not True:
            return ("UNSAT" if ok is False else "UNKNOWN"),None
        sol=set(S.get_model())
        P=match
        perm=[None]*15
        for i in range(r):
            perm[i]=s+next(j for j in range(r) if P[0][i][j] in sol)
        for j in range(s):
            perm[r+next(i for i in range(s) if P[1][j][i] in sol)]=j
        assert sorted(perm)==list(range(15))
        M=[sum(1<<j for j,v in row if not v or v in sol) for row in rows]
        D=[sum(1<<j for j,c in enumerate(perm) if j!=i and M[i]>>c&1)
           for i in range(15)]
        return "SAT",D

for r,s,h,expected in [(7,8,11,(2760,29)),(7,8,12,(4385,8)),(6,9,12,(2962,32))]:
    n=0
    keep=[]
    for F in forests(r,s,15-h):
        n+=1
        E=[(x,y) for x,row in enumerate(F) for y in bits(row)]
        O=shores(F,s)
        for (y,x),ls in shores(transpose(F,s),r).items():
            O[x,y].extend((I,J,a,b) for J,I,b,a in ls)
        if all(O[e] for e in E):
            keep.append((F,E,O))
    print("regenerated",r,s,h,n,len(keep),flush=True)
    assert (n,len(keep))==expected
    result=Counter()
    for F,E,O in keep:
        status,D=joint(F,s,E,O)
        result[status]+=1
        if status!="UNSAT":
            print(status,"F",list(F),"D",D,flush=True)
    print("JOINT",r,s,h,dict(result),flush=True)
```
