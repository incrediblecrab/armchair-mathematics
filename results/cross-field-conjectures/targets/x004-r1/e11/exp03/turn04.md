```python
from collections import Counter, deque
from functools import cache
from itertools import combinations, product
from math import lcm
from random import Random
from sympy import Matrix

def swap(p,j):
    return p[:j]+p[j:j+2][::-1]+p[j+2:]

def utilities(a):
    return tuple(a[0]+x for x in a)+(a[0],)+tuple(a[0]-x for x in reversed(a))

def cells(axes,m):
    # Enumerate every sign cell of the tied-bundle comparisons, including faces.
    if not axes:
        return [(0,0,0,(0,)*m)]
    A = Matrix(axes)
    piv = A.rref()[1]
    M = A[:,list(piv)]
    r = len(piv)
    result = {}
    for I in combinations(range(len(axes)),r):
        B = M[list(I),:]
        if not B.det():
            continue
        inv = B.inv()
        for s in product((-1,0,1),repeat=r):
            x = inv*Matrix(s)
            y = M*x
            signs = tuple(int(v>0) if isinstance(v,int) else (1 if v>0 else -1 if v<0 else 0) for v in y)
            if signs in result:
                continue
            zero = [j for j,v in enumerate(signs) if not v]
            codim = M[zero,:].rank() if zero else 0
            pos = sum(1<<j for j,v in enumerate(signs) if v>=0)
            neg = sum(1<<j for j,v in enumerate(signs) if v<=0)
            den = lcm(*(int(v.q) for v in x))
            w = [0]*m
            for j,v in zip(piv,x):
                w[j] = int(den*v)
            result[signs] = (codim,pos,neg,tuple(w))
    # Completeness: constrain nonzero signed evaluations to >=1, zeros to =0.
    # In the r pivot coordinates the feasible polyhedron has no line, so has
    # a vertex with r independent tight rows whose evaluations are 0 or +/-1.
    return sorted(result.values())

def experiment(truth,U,track=None):
    m = len(truth[0])
    full = (1<<m)-1
    bits = tuple(1<<x for x in range(m))
    @cache
    def alloc(p,q):
        x=y=used=b=0
        for _ in range(m//2):
            while used&bits[p[x]]:
                x+=1
            used |= bits[p[x]]
            x+=1
            while used&bits[q[y]]:
                y+=1
            z=bits[q[y]]
            y+=1
            used |= z
            b |= z
        return b
    @cache
    def score(i,b):
        return sum(v for x,v in zip(truth[i],U[i]) if bits[x]&b)
    @cache
    def cuts(p):
        return tuple(swap(p,j) for j in range(m-1))
    axes = [{},{}]
    states = [truth]
    ids = {truth:0}
    graph = []
    edges = 0
    for r in states:
        es = []
        z = alloc(*r)
        for i in (0,1):
            stay = score(i,z if i else full^z)
            menu = []
            for c,p in enumerate(cuts(r[i]),1):
                s = (r[0],p) if i else (p,r[1])
                b = alloc(*s) if i else full^alloc(*s)
                menu.append((score(i,b),s,c,b))
            high = max(t[0] for t in menu)
            if high<=stay:
                continue
            best = [t for t in menu if t[0]==high]
            distinct = {t[3] for t in best}
            for _,s,c,b in best:
                pos=neg=0
                for other in distinct-{b}:
                    d = tuple(int(bool(b&bits[x]))-int(bool(other&bits[x])) for x in truth[i])
                    opposite = tuple(-x for x in d)
                    key = max(d,opposite)
                    j = axes[i].setdefault(key,len(axes[i]))
                    if d==key:
                        pos |= 1<<j
                    else:
                        neg |= 1<<j
                if s not in ids:
                    ids[s]=len(states)
                    states.append(s)
                es.append((ids[s],i,c,pos,neg,edges))
                edges+=1
        graph.append(es)
    n = len(states)
    indeg=[0]*n
    for es in graph:
        for v,*_ in es:
            indeg[v]+=1
    queue=deque(j for j in range(n) if indeg[j]==0)
    order=[]
    while queue:
        u=queue.popleft()
        order.append(u)
        for v,*_ in graph[u]:
            indeg[v]-=1
            if indeg[v]==0:
                queue.append(v)
    assert len(order)==n, "unexpected cycle: retain instance for certificate"
    target = None
    if track:
        r=truth
        for a,c in track:
            i=a-1
            p=swap(r[i],c-1)
            r=(r[0],p) if i else (p,r[1])
        target=ids[r]
    cm = [cells(tuple(axes[i]),m) for i in (0,1)]
    vc=[m+1]*n
    ec=[m+1]*edges
    targetcert=None
    for a,b in product(*cm):
        pair=(a,b)
        cost=max(a[0],b[0])
        reach={0:None}
        vc[0]=0
        for u in order:
            if u not in reach:
                continue
            for v,i,c,pos,neg,edge in graph[u]:
                _,p,k,_ = pair[i]
                if (pos&~p) or (neg&~k):
                    continue
                if v not in reach:
                    reach[v]=(u,i,c)
                ec[edge]=min(ec[edge],cost)
                vc[v]=min(vc[v],cost)
        if target is not None and target in reach and cost==0 and targetcert is None:
            moves=[]
            u=target
            while u:
                u,i,c=reach[u]
                moves.append((i,c))
            moves.reverse()
            # Replace the infinitesimal perturbation by explicit integer values.
            # Low binary digits give unequal scores to every two distinct bundles.
            vals=[]
            for i,cell in enumerate(pair):
                w=cell[3]
                w=[x-min(w) for x in w]
                K=1+m*max(w)
                vals.append(tuple((K*v+y)*(1<<m)+(1<<(m-1-j))
                                  for j,(v,y) in enumerate(zip(U[i],w))))
            r=truth
            rows=[]
            for i,c in moves:
                scores=[]
                bundles=[]
                for p in (r[i],)+cuts(r[i]):
                    s=(r[0],p) if i else (p,r[1])
                    left=set(range(m))
                    own=set()
                    for t in range(m):
                        x=next(x for x in s[t%2] if x in left)
                        left.remove(x)
                        if t%2==i:
                            own.add(x)
                    scores.append(sum(val for x,val in zip(truth[i],vals[i]) if x in own))
                    bundles.append(own)
                assert scores[c]==max(scores)>scores[0]
                assert all(bs==bundles[c] for bs,z in zip(bundles,scores) if z==scores[c])
                p=swap(r[i],c-1)
                r=(r[0],p) if i else (p,r[1])
                rows.append((i+1,c,scores[0],scores[c]))
            assert r==states[target]
            targetcert=dict(values_by_rank=vals,rows_agent_cut_stay_max=rows)
    assert max(vc)<m+1 and all(x<m+1 for x in ec)
    counts=Counter(instances=1,profiles=n,edges=edges,sinks=sum(not es for es in graph))
    for label,seq in [('profile',vc),('edge',ec),('sink',[vc[j] for j,es in enumerate(graph) if not es])]:
        for cost,num in Counter(seq).items():
            counts[label+'_min_maxcodim_'+str(cost)]+=num
        counts['truths_with_'+label+'_requiring_tie']=int(any(seq))
    if track:
        print("WITNESS_ENDPOINT",m,list(truth[1]),"axes_by_agent",list(map(len,axes)),
              "endpoint_min_maxcodim",vc[target],"graph",dict(counts),
              "generic_alternative",targetcert,flush=True)
    return counts

p=bytes(range(13))
q=bytes((12,2,10,3,4,1,11,5,8,0,7,9,6))
U=((34,32,31,26,21,19,17,15,13,8,3,2,0),(36,34,32,29,26,24,18,12,10,7,4,2,0))
experiment((p,q),U,[(1,7),(2,7),(1,8),(2,8),(1,2),(1,3),(2,1),(1,1),(2,3),(1,7)])
q=swap(q,9)
v=utilities([3**j for j in reversed(range(6))])
experiment((p,q),(v,v),[(1,2),(1,7),(2,7),(1,3),(2,1),(1,1),(2,3),(1,8),(1,2),
                         (2,8),(2,2),(2,4),(1,7),(2,9),(1,4),(2,3),(1,7)])

for m in (13,15):
    p=bytes(range(m))
    k=m//2
    prng,urng=Random(315000+m),Random(315100+m)
    control=utilities([3**j for j in reversed(range(k))])
    totals=[Counter(),Counter()]
    hardest=[None,None]
    seen=set()
    for trial in range(1024):
        while True:
            q=bytes(prng.sample(range(m),m))
            if q not in seen:
                seen.add(q)
                break
        sampled=tuple(utilities(sorted(urng.sample(range(1,3*k+1),k),reverse=True)) for _ in range(2))
        for kind,U in enumerate((sampled,(control,control))):
            counts=experiment((p,q),U)
            totals[kind].update(counts)
            key=tuple(counts['profile_min_maxcodim_'+str(c)] for c in (3,2,1))
            if any(key) and (hardest[kind] is None or key>hardest[kind][0]):
                hardest[kind]=(key,trial,list(q),U)
    for kind,label in enumerate(("sampled","control")):
        print("CONTINUATIONS_OF_BASELINE_STRICT_EDGES",m,label,dict(sorted(totals[kind].items())),
              "hardest_endpoint_case",hardest[kind],flush=True)
```
