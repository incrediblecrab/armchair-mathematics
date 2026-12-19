```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
import networkx as nx
import random, time

V=tuple(range(16))
edges=list(combinations(V,2))
tri=[a for s in combinations(V,3) for a in (s,(s[0],s[2],s[1]))]
def perm(*cs):
    x=list(V)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]): x[i]=j
    return bytes(x)
I=perm()
def mul(x,y): return bytes(y[i] for i in x)
def inv(x): return bytes(x.index(i) for i in V)
def ball(x):
    z=bytearray(x)
    for i,j in edges:
        z[i],z[j]=z[j],z[i]
        yield bytes(z)
        z[i],z[j]=z[j],z[i]
def cycles(x):
    vis=0; C=[]
    for i in V:
        if vis>>i&1: continue
        a=[]
        while not vis>>i&1:
            vis|=1<<i
            a.append(i); i=x[i]
        if len(a)>1: C.append(tuple(a))
    return tuple(sorted(C,key=lambda a:(-len(a),a)))
def typ(x): return tuple(map(len,cycles(x)))
def facts(D):
    a,b,c,d=D
    return [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))],[(a,c,b,d),(a,b,c,d),(a,b,d,c)]
def patch(B,pi,bits):
    ma,oa=facts((0,1,2,3)); mb,ob=facts(B); S=set()
    for j,i in enumerate(pi):
        for k in (0,1):
            S.add(perm(oa[i][::(-1 if ((bits>>j&1)^k) else 1)],mb[j][k]))
            S.add(perm(ma[i][k],ob[j][::(-1 if ((bits>>(3+i)&1)^k) else 1)]))
    return S
def pack(x): return sum(j<<(4*i) for i,j in enumerate(x))
K=np.uint64
ID=pack(I); LO=K(0x1111111111111111)
D=[pack(perm(e))^ID for e in edges]
akey=[pack(perm(a)) for a in tri]
# Candidate pairs in each of the 1,120 full oriented layers.
L=[]
for a in tri:
    E=[i for i,e in enumerate(edges) if set(e).isdisjoint(a)]
    P=[(i,j) for i,j in combinations(range(78),2) if set(edges[E[i]]).isdisjoint(edges[E[j]])]
    L.append((E,np.array(P,np.int16)))
edgemask=np.array(D,dtype=K)
ixtri={a:i for i,a in enumerate(tri)}
shell={(5,),(4,2),(3,3),(3,2,2),(2,2,2,2)}
pairbase=3*1820
def run(b,q):
    rng=random.Random(16600+b)
    roots=(I,q); inverses=(I,inv(q)); C={I,q}
    if b==0:
        u=q
        for _ in range(3):
            u=mul(u,q); C.add(u)
    else:
        C|=patch((4,5,6,7),(1,0,2),46)|{mul(y,q) for y in patch((4,5,8,9),(1,2,0),55)}
    H={s for x in C for s in ball(x)}
    assert len(H)==120*len(C)
    def rowdata(r):
        Z=[mul(x,inverses[r]) for x in C]
        single=[cycles(s) for z in Z if typ(z) in {(5,),(4,2),(3,3)}
                for s in ball(z) if typ(s)==(3,2)]
        faces=[cycles(s) for z in Z if typ(z)==(4,2) for s in ball(z) if typ(s)==(2,2,2)]
        return single,faces
    def add33(r,ab):
        X=[mul(perm(a,b),roots[r]) for a,b in ab]
        if len(set(X))!=len(X) or any(x in C or typ(mul(x,inverses[1-r])) in shell for x in X):
            return False
        F={s for x in X for s in ball(x)}
        if len(F)!=120*len(X) or not F.isdisjoint(H): return False
        C.update(X); H.update(F)
        return True
    for r in range(2):
        single,faces=rowdata(r)
        odd=[a for a,n in Counter(m[0] for m in single).items() if n%2]
        print("branch",b,"root",r,"initial odd layers",len(odd),flush=True)
        while odd:
            a=odd.pop()
            d=odd.pop(rng.randrange(len(odd)))
            for _ in range(20000):
                # A path of length three in the disjoint-oriented-triangle
                # graph toggles exactly its two ends.
                u,v=rng.sample(tri,2)
                ab=[(a,u),(u,v),(v,d)]
                if all(set(i).isdisjoint(j) for i,j in ab) and add33(r,ab): break
            else: raise RuntimeError("parity repair exhausted")
        single,faces=rowdata(r)
        residual=120120-len(faces)-3*((87360-len(single))//2)
        for k in range(4):
            if (residual+27*k)%4==0: break
        for _ in range(k):
            for attempt in range(20000):
                a,u,v=rng.sample(tri,3); ab=[(a,u),(u,v),(v,a)]
                if all(set(i).isdisjoint(j) for i,j in ab) and add33(r,ab): break
            else: raise RuntimeError("mod-four repair exhausted")
    print("verified seed",len(C),"centers",len(H),"distinct transposition products",flush=True)
    for r in range(2):
        single,faces=rowdata(r)
        Z=[mul(x,inverses[r]) for x in C]
        assert not any(typ(z)==(3,2,2) for z in Z)
        used={a:set() for a in tri}
        for a,e in single: used[a].add(edges.index(e))
        assert len(single)==sum(map(len,used.values()))
        rem=np.array([78-len(used[a]) for a in tri])
        assert np.all(rem%2==0)
        # Exact projections BEFORE choosing any perfect matching. A pair
        # contributes three faces; at an edge of its triangle exactly one,
        # at either of its two outside edges exactly three (zero mod 3).
        h1=Counter(e for m in faces for e in m)
        for a,n in zip(tri,rem):
            for e in combinations(sorted(a),2): h1[e]+=int(n)//2
        residual=120120-len(faces)-3*int(rem.sum()//2)
        assert residual%4==0 and all((3003-h1[e])%3==0 for e in edges)
        print("root",r,"singleton hits",len(single),"pairs required",int(rem.sum()//2),
              "j=0 residual",residual,"j=1 bad cuts",0,flush=True)
        # j=2: each pair contributes 3 (odd) at its own outside pair.
        # All six mixed contributions are fixed by which individual
        # (a,e) rows remain, independently of their partners.
        target=Counter(tuple(sorted((edges.index(i),edges.index(j))))
                       for m in faces for i,j in combinations(m,2))
        for a,(E,P) in zip(tri,L):
            internal=[edges.index(e) for e in combinations(sorted(a),2)]
            for f in E:
                if f not in used[a]:
                    for e in internal: target[tuple(sorted((e,f)))]+=1
        wanted={p for p,n in target.items() if n%2}
        print("j=2 prescribed odd aggregate pair counts",len(wanted),"of",pairbase,flush=True)
        # Test all layers with the full eligible pairing domain, removing
        # every center at Hamming distance <5 from a chosen actual center.
        # A family of individual perfect matchings is NOT a joint packing.
        selected=np.array([pack(z) for z in Z],dtype=K)
        actual=Counter(); minslack=1000; total_allowed=0; fails=0
        for ai,(a,(E,P)) in enumerate(zip(tri,L)):
            G=nx.Graph()
            vertices=[j for j,e in enumerate(E) if e not in used[a]]
            G.add_nodes_from(vertices)
            active=np.array([e not in used[a] for e in E])
            keep=active[P[:,0]]&active[P[:,1]]
            P=P[keep]
            EE=np.array(E)
            x=K(akey[ai])^edgemask[EE[P[:,0]]]^edgemask[EE[P[:,1]]]
            ok=np.ones(len(x),dtype=bool)
            for z in selected:
                u=x^z
                v=(u|(u>>K(1))|(u>>K(2))|(u>>K(3)))&LO
                for _ in range(4): v&=v-K(1)
                ok&=v!=0
            P=P[ok]
            G.add_edges_from(P.tolist())
            total_allowed+=len(P)
            if vertices: minslack=min(minslack,min(dict(G.degree()).values())-len(vertices)//2)
            # Fast constructive pairing first; blossom is the exact fallback.
            unmatched=set(vertices)
            M=[]
            while unmatched:
                v=min(unmatched)
                partners=sorted(unmatched.intersection(G[v]))
                if not partners: break
                w=partners[rng.randrange(len(partners))]
                M.append((v,w)); unmatched.difference_update((v,w))
            if unmatched: M=nx.max_weight_matching(G,maxcardinality=True)
            if len(M)*2!=len(vertices): fails+=1; continue
            for v,w in M: actual[tuple(sorted((E[v],E[w])))]+=1
        odd={p for p,n in actual.items() if n%2}
        print("all layers: allowed pair incidences",total_allowed,"unmatchable",fails,
              "min(degree-order/2)",minslack,"independent witness j=2 violations",
              len(odd^wanted),flush=True)
for b,q in enumerate((perm((0,1,2,3,4)),perm((0,1,2,3),(4,5)))):
    run(b,q)
```
