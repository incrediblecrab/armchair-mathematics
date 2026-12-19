```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import networkx as nx

# Close the embedding gap in the 4-face square-disk test. Suppress every
# degree-two vertex in the disk INCLUDING on its boundary. The loopless
# 2-connected plane multicore then has t vertices, t+3 edges, 2<=t<=6,
# and degrees between 3 and 5 (a face visits a vertex at most once).
# Enumerate the actual rotation systems, not just bundled simple supports.
def cores(t):
    pairs=list(combinations(range(t),2))
    for ds in combinations_with_replacement(range(3,6),t):
        if sum(ds)!=2*t+6: continue
        perms=[p for p in permutations(range(t)) if all(ds[i]==ds[p[i]] for i in range(t))]
        trans=[[pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs] for p in perms]
        seen=set()
        rem=list(ds)
        vals=[0]*len(pairs)
        def gen(e):
            if e==len(pairs):
                if any(rem) or tuple(vals) in seen: return
                for tr in trans: seen.add(tuple(vals[j] for j in tr))
                edges=[pair for pair,z in zip(pairs,vals) for _ in range(z)]
                g=nx.Graph()
                g.add_nodes_from(range(t))
                g.add_edges_from(edges)
                if not nx.is_biconnected(g): return
                yield edges
                return
            u,w=pairs[e]
            lo=max(rem[u] if w==t-1 else 0,rem[w] if u==t-2 else 0)
            for z in range(lo,min(rem[u],rem[w])+1):
                vals[e]=z
                rem[u]-=z;rem[w]-=z
                yield from gen(e+1)
                rem[u]+=z;rem[w]+=z
        yield from gen(0)

def rotations(t,E):
    at=[[] for _ in range(t)]
    for j,(u,w) in enumerate(E):
        at[u].append(2*j)
        at[w].append(2*j+1)
    for o in product(*[[(ds[0],)+p for p in permutations(ds[1:])] for ds in at]):
        rot=[0]*(2*len(E))
        for ring in o:
            for a,b in zip(ring,ring[1:]+ring[:1]): rot[a]=b
        fid=[-1]*len(rot)
        faces=[]
        for d in range(len(rot)):
            if fid[d]>=0: continue
            walk=[]
            q=d
            while fid[q]<0:
                fid[q]=len(faces)
                walk.append(q)
                q=rot[q^1]
            assert q==d
            faces.append(walk)
        if len(faces)==5: yield rot,fid,faces

def code(rot,rootwalk):
    # Oriented outer-face-rooted map canonicalization.
    codes=[]
    for d in rootwalk:
        order=[d];ids={d:0};s=[]
        for q in order:
            for p in (q^1,rot[q]):
                if p not in ids: ids[p]=len(order);order.append(p)
                s.append(ids[p])
        assert len(order)==len(rot)
        codes.append(tuple(s))
    return min(codes)

K=[i for i in range(128) if i.bit_count()==3]
ALL=(1<<35)-1
C=[[sum(1<<j for j,y in enumerate(K)
        if ((x&y).bit_count()<=l//2 if l%2 else 3-(x&y).bit_count()<=l//2))
    for x in K] for l in range(10)]
# Independently verify the endpoint criterion by taking exact walk powers.
power=[1<<i for i in range(35)]
for l in range(10):
    assert power==C[l]
    power=[sum(1<<j for j in range(35) if m&C[1][j]) for m in power]
states=[tuple(K.index(x) for x in seq) for seq in
        ((7,56,7,56),(7,56,70,56),(7,56,7,112))]

def ext(E,L,dom):
    while True:
        old=dom[:]
        for (u,w),l in zip(E,L):
            for i,j in ((u,w),(w,u)):
                a=dom[i];b=dom[j]
                while a:
                    z=a&-a;a-=z
                    if not C[l][z.bit_length()-1]&b: dom[i]^=z
                if not dom[i]: return False
        if dom==old: break
    choices=[(x.bit_count(),i) for i,x in enumerate(dom) if x&(x-1)]
    if not choices: return True
    i=min(choices)[1]
    a=dom[i]
    while a:
        z=a&-a;a-=z
        d=dom[:];d[i]=z
        if ext(E,L,d): return True
    return False

def lengths(E,fid,root,faces,t):
    # Reorder dual columns for tight residual-degree bounds.
    dual=[tuple(sorted(fid[2*j:2*j+2])) for j in range(len(E))]
    assert all(x!=y for x,y in dual)
    order=sorted(range(len(E)),key=lambda j:(root not in dual[j],dual[j]))
    left=[len(f) for f in faces]
    rem=[4 if i==root else 9 for i in range(5)]
    L=[0]*len(E)
    cuts=[]
    inner=[i for i in range(5) if i!=root]
    for T in combinations(inner,3):
        cuts.append([j for j,(x,y) in enumerate(dual) if (x in T)!=(y in T)])
    def rec(k):
        if k==len(order):
            assert not any(rem)
            if any(sum(L[j] for j in cut)<9 for cut in cuts): return
            walk=faces[root]
            pos=0;boundary=[]
            for d in walk:
                j,b=divmod(d,2)
                boundary.append((E[j][b],pos))
                pos+=L[j]
            assert pos==4
            sig=0
            for z,state in enumerate(states):
                dom=[ALL]*t
                for i,p in boundary: dom[i]&=1<<state[p]
                if all(dom) and ext(E,L,dom): sig|=1<<z
            yield sig
            if sig!=7: print("incomplete",E,faces,root,L,sig,flush=True)
            return
        j=order[k];x,y=dual[j]
        left[x]-=1;left[y]-=1
        lo=max(1,rem[x] if not left[x] else 0,rem[y] if not left[y] else 0)
        hi=min(rem[x]-left[x],rem[y]-left[y])
        for z in range(lo,hi+1):
            L[j]=z;rem[x]-=z;rem[y]-=z
            yield from rec(k+1)
            rem[x]+=z;rem[y]+=z
        left[x]+=1;left[y]+=1
    yield from rec(0)

total=Counter()
for t in range(2,7):
    ncore=0;seen=set();hist=Counter()
    for E in cores(t):
        ncore+=1
        for rot,fid,faces in rotations(t,E):
            for root,f in enumerate(faces):
                if len(f)>4: continue
                key=code(rot,f)
                if key in seen: continue
                seen.add(key)
                hist.update(lengths(E,fid,root,faces,t))
    total+=hist
    print("suppressed vertices, abstract cores, oriented disk maps, signatures",
          t,ncore,len(seen),dict(hist),flush=True)
print("all embedded disk signatures:",dict(total),flush=True)
```
