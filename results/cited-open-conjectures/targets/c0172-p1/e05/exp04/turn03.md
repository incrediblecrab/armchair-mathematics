```python
from collections import Counter, defaultdict
from itertools import permutations
import json, time

# Self-contained: regenerate the sphere maps rather than relying on files from another run.
seed = [(0,2,3),(1,3,2),(0,3,1,4),(0,4,5),(1,5,4),(0,5,1,2)]

def rotation(fs):
    R = [{} for _ in range(1+max(map(max,fs)))]
    for f in fs:
        for i,v in enumerate(f):
            a,b = f[i-1],f[(i+1)%len(f)]
            assert a not in R[v]
            R[v][a] = b
    for d in R:
        s = next(iter(d))
        x = d[s]
        k = 1
        while x != s:
            x = d[x]
            k += 1
        assert k == len(d)
    assert len(R)-sum(map(len,R))//2+len(fs)==2
    return R

def canonical(fs):
    R = rotation(fs)
    deg = list(map(len,R))
    types = defaultdict(list)
    for v,d in enumerate(R):
        for u in d:
            types[deg[v],deg[u]].append((v,u))
    roots = types[min(types,key=lambda k:(len(types[k]),k))]
    best = None
    for rot in (R,[{b:a for a,b in d.items()} for d in R]):
        for v,u in roots:
            q = [(v,u)]
            ids = {v:0}
            word = bytearray()
            for a,s in q:
                b = s
                word.append(deg[a])
                for _ in range(deg[a]):
                    if b not in ids:
                        ids[b] = len(ids)
                        q.append((b,a))
                    word.append(ids[b])
                    b = rot[a][b]
            assert len(ids)==len(R)
            w = bytes(word)
            if best is None or w<best:
                best = w
    return best

maps = [(seed,[0]*6,[])]
for step in (1,2,3):
    new = {}
    for fs,owner,hist in maps:
        n = 1+max(map(max,fs))
        for i,f in enumerate(fs):
            if len(f)!=3:
                continue
            for k in range(3):
                a,b,c = (f[(k-j)%3] for j in range(3))
                m = [a,n,b,c,n+1,n+2]
                gs = fs[:i]+fs[i+1:]+[tuple(m[u] for u in t) for t in seed[1:]]
                key = canonical(gs)
                if key not in new:
                    new[key] = (gs,owner[:i]+owner[i+1:]+[step]*5,
                                hist+[(owner[i],(a,b,c))])
    maps = list(new.values())
    print("copies",step+1,"distinct maps",len(maps),flush=True)
assert len(maps)==86

templates = [[(0,1)],[(0,1),(1,2),(2,0)],
             [(0,1),(0,2),(1,2),(0,3),(1,3)]]
ntest = 0
for es in templates:
    n = 1+max(map(max,es))
    for root in range(n):
        U = [u for u in range(n) if u!=root]
        nbr = {u for e in es if root in e for u in e if u!=root}
        for mask in range(8):
            A = {j+1 for j in range(3) if mask>>j&1}
            assert any(len(A|{c for u,c in zip(U,p) if u in nbr})
                       == min(3,len(A)+len(nbr))
                       for p in permutations((1,2,3),n-1))
            ntest += 1
print("rooted block / incoming palette checks",ntest,flush=True)

def tree_count(L):
    A = [r[:-1] for r in L[:-1]]
    last = 1
    for k in range(len(A)-1):
        row = A[k]
        pivot = row[k]
        assert pivot>0
        for i in range(k+1,len(A)):
            s = A[i]
            a = s[k]
            if not a and pivot==last:
                continue
            for j in range(k+1,len(A)):
                s[j] = (s[j]*pivot-a*row[j])//last
        last = pivot
    return A[-1][-1]

def cyc(w):
    return min(tuple(w[i:]+w[:i]) for i in range(len(w)))

def edge(u,v):
    return (u,v) if u<v else (v,u)

def setup(fs):
    R = rotation(fs)
    inc = defaultdict(list)
    for i,f in enumerate(fs):
        for j,v in enumerate(f):
            inc[edge(f[j-1],v)].append(i)
    E = sorted(inc)
    assert len(E)==31 and all(len(inc[e])==2 for e in E)
    D = [[] for _ in fs]
    for h,e in enumerate(E):
        i,j = inc[e]
        assert i!=j
        D[i].append((j,h))
        D[j].append((i,h))
    T = [i for i,f in enumerate(fs) if len(f)==3]
    Q = [i for i,f in enumerate(fs) if len(f)==4]
    assert (len(T),len(Q))==(10,8)
    pairs = [(i,j) for i in T for j,h in D[i] if j in T and i<j]
    assert len({v for pair in pairs for v in pair})==2*len(pairs)
    assert set().union(*(set(fs[i]) for i in Q))==set(range(15))
    return E,R,D,T,Q,pairs

def direct(fs,E,R,cut,K,pairs):
    live = [e for h,e in enumerate(E) if h not in cut]
    N = [set() for _ in R]
    for u,v in live:
        N[u].add(v)
        N[v].add(u)
    assert all(N)
    darts = {(u,v) for u,ns in enumerate(N) for v in ns}
    walks = []
    while darts:
        a,b = next(iter(darts))
        u,v = a,b
        w = []
        while True:
            darts.remove((u,v))
            w.append(u)
            x = R[v][u]
            while x not in N[v]:
                x = R[v][x]
            u,v = v,x
            if (u,v)==(a,b):
                break
        walks.append(w)
    outer, = [w for w in walks if len(w)!=3]
    assert set(outer)==set(range(15)) and len(outer)>15
    assert {cyc(w) for w in walks if len(w)==3}=={cyc(fs[i]) for i in K}

    def tes(i):
        w = fs[i]
        return {edge(w[j-1],w[j]) for j in range(3)}
    pieces = []
    paired = set()
    for i,j in pairs:
        if i in K and j in K:
            es = tes(i)|tes(j)
            assert len(es)==5 and len(set(fs[i])|set(fs[j]))==4
            pieces.append(es)
            paired.update((i,j))
    pieces.extend(tes(i) for i in sorted(K-paired))
    used = set().union(*pieces)
    assert used<=set(live)
    pieces.extend([{e} for e in live if e not in used])
    assert sum(map(len,pieces))==len(live)

    at = [[] for _ in N]
    for i,es in enumerate(pieces):
        for v in {u for e in es for u in e}:
            at[v].append(i)
    assert sum(map(len,at))==15+len(pieces)-1
    c = [-1]*15
    c[0] = 0
    q = [0]
    done = set()
    seen = [set() for _ in N]
    for v in q:
        for i in at[v]:
            if i in done:
                continue
            done.add(i)
            vs = {u for e in pieces[i] for u in e}-{v}
            assert all(c[u]<0 for u in vs)
            nbr = sorted(u for u in vs if edge(u,v) in pieces[i])
            order = nbr+sorted(vs-set(nbr))
            colors = sorted(set(range(4))-{c[v]},key=lambda x:(x in seen[v],x))
            for u,x in zip(order,colors):
                c[u] = x
                q.append(u)
            for a,b in pieces[i]:
                seen[a].add(c[b])
                seen[b].add(c[a])
    assert len(done)==len(pieces) and len(q)==15
    deg = [len(ns) for ns in N]
    actual = [len({c[u] for u in ns}) for ns in N]
    assert all(c[u]!=c[v] for u,v in live)
    assert actual==[min(3,d) for d in deg]
    return live,list(cyc(outer)),c,deg,actual

totals,samples,shapes,profiles,pairhist = (Counter() for _ in range(5))
ranges = defaultdict(list)
best = None
start = time.monotonic()
for ix,(fs,_,hist) in enumerate(maps):
    tree_deg = Counter()
    for j,(parent,_) in enumerate(hist,1):
        tree_deg[parent]+=1
        tree_deg[j]+=1
    shape = "claw" if max(tree_deg.values())==3 else "path"
    shapes[shape]+=1
    E,R,D,T,Q,pairs = setup(fs)
    pairhist[shape,len(pairs)]+=1
    here = 0
    for mask in range(1024):
        S = Q+[v for j,v in enumerate(T) if mask>>j&1]
        idx = {v:i for i,v in enumerate(S)}
        reached = {S[0]}
        queue = [S[0]]
        cut = set()
        for v in queue:
            for u,h in D[v]:
                if u in idx and u not in reached:
                    reached.add(u)
                    queue.append(u)
                    cut.add(h)
        if len(queue)!=len(S):
            continue
        L = [[0]*len(S) for _ in S]
        for i,v in enumerate(S):
            for u,h in D[v]:
                if u in idx:
                    L[i][i]+=1
                    L[i][idx[u]]-=1
        mult = tree_count(L)
        assert mult>0
        K = set(T)-reached
        a = sum(i in K and j in K for i,j in pairs)
        b = len(K)-2*a
        bridges = 14-2*b-3*a
        assert bridges>=0
        profiles[bridges,b,a]+=mult
        here+=mult
        live,walk,c,deg,actual = direct(fs,E,R,cut,K,pairs)
        samples[shape]+=1
        score = (len(K),a,-deg.count(1),-max(deg))
        if best is None or score>best[0]:
            best = (score,dict(assembly=ix,shape=shape,history=hist,
                               cut=sorted(E[h] for h in cut),
                               final_edges=live,outer=walk,colors=c,
                               degrees=deg,neighbor_counts=actual))
    totals[shape]+=here
    ranges[shape].append(here)
    if (ix+1)%20==0:
        print("completed",ix+1,"elapsed seconds",round(time.monotonic()-start,1),flush=True)
print("maps by shape",dict(shapes),"triangle adjacency matching sizes",sorted(pairhist.items()))
print("all dual trees by shape",dict(totals),"total",sum(totals.values()))
print("directly traced and colored by shape",dict(samples),"total",sum(samples.values()))
print("trees per assembly ranges",{s:(min(a),max(a)) for s,a in ranges.items()})
print("counts by (#bridge,#triangle block,#diamond block)",sorted(profiles.items()))
print("example",json.dumps(best[1],separators=(",",":")))
```
