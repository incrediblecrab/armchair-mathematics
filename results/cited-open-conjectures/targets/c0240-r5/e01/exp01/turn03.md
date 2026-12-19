```python
from itertools import combinations, combinations_with_replacement
from collections import Counter, defaultdict
from math import gcd
from time import monotonic

start = monotonic()

def sub(x, y): return tuple(a-b for a,b in zip(x,y))
def add(x, y): return tuple(a+b for a,b in zip(x,y))
def dot(x, y): return sum(a*b for a,b in zip(x,y))
def cross(x,y):
    a,b,c=x; d,e,f=y
    return (b*f-c*e, c*d-a*f, a*e-b*d)
def orient(x): return max(x,tuple(-v for v in x))
def prim(x): return tuple(v//gcd(*x) for v in x)
def indices(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

def run(h):
    P=([(i,0,0) for i in range(5)]+[(0,1,0)] if h==6 else
       [(i,0,0) for i in range(3)]+[(i,1,0) for i in range(2)]
                                   +[(i,0,1) for i in range(2)])
    triples={add(add(x,y),z) for x,y,z in combinations_with_replacement(P,3)}
    E=sorted({orient(sub(x,y)) for x,y in combinations(triples,2)})
    bit={e:1<<i for i,e in enumerate(E)}
    forbidden=0
    for x,y in combinations(P,2): forbidden |= bit[orient(sub(x,y))]
    pairs=[(x,y,cross(x,y)) for x,y in combinations(E,2)]
    normals={orient(v) for _,_,v in pairs if any(v)}
    M=max(max(abs(t) for e in E for t in e),
          max(abs(t) for v in normals for t in v),
          max(abs(dot(e,v)) for e in E for v in normals))

    large={0}
    rays=defaultdict(list)
    for e in E:
        if any(e[1:]): rays[prim(e)].append(e)
    for ray in rays.values():
        for k in range(1,1+max(gcd(*e) for e in ray)):
            t=sum(bit[e] for e in ray if gcd(*e)%k==0)
            if not t&forbidden: large.add(t)
    planes=defaultdict(list)
    for x,y,v in pairs:
        if v[0]: planes[prim(orient(v))].append((x,y,v[0]))
    for normal,rows in planes.items():
        inside=[e for e in E if dot(e,normal)==0]
        for x,y,f in rows:
            data=[(e[1]*y[2]-e[2]*y[1],x[1]*e[2]-x[2]*e[1],bit[e]) for e in inside]
            mult={i%abs(f) for i in range(-2,3)}
            for m in mult:
                for l in mult:
                    t=sum(b for A,B,b in data if (A*m+B*l)%f==0)
                    if not t&forbidden: large.add(t)

    finite=set()
    reps={}
    projection=defaultdict(list)
    for (p,q,r),u in bit.items(): projection[q,r].append((p,u))
    for n in range(h+1,max(60,M+12)+1):
        lookup=[]
        for (q,r),items in projection.items():
            tab=[0]*n
            for p,u in items: tab[-p%n] |= u
            lookup.append((q,r,tab))
        for a in range(5 if h==6 else 3,n if h==6 else n-1):
            for b in ([0] if h==6 else range(3,n-1)):
                if h==7 and abs(a-b)<2: continue
                t=0
                for q,r,tab in lookup: t |= tab[(q*a+r*b)%n]
                if n<=M: finite.add(t)
                else: assert t in large
                reps.setdefault(t,(n,a,b))
    types=finite|large
    assert len(types)=={6:274,7:26174}[h]

    # D is unchanged up to translation/reflection and exchanging the two pairs.
    def reflect(e):
        x,y,z=e
        return (x+(4*y if h==6 else y+z),-y,-z)
    perms=[[bit[orient(reflect(e))] for e in E]]
    if h==7:
        perms.extend([[bit[orient((x,z,y))] for x,y,z in E],
                      [bit[orient(reflect((x,z,y)))] for x,y,z in E]])
    covered=set()
    tasks=[]
    for t in sorted(types,key=lambda t:(t not in reps,t)):
        if t in covered: continue
        ii=list(indices(t))
        orbit=({t}|{sum(perm[i] for i in ii) for perm in perms}) & types
        assert not orbit&covered
        covered.update(orbit)
        tasks.append((t,len(orbit)))
    assert covered==types

    # L contains all possible translate labels touching a nonempty anchored
    # omission. It also contains every possible point, since 0 belongs to P.
    Q={sub(p,d) for p in P for d in P}
    L=sorted({sub(q,d) for q in Q for d in P})
    pos={q:i for i,q in enumerate(L)}
    collisions=[[] for _ in E]
    for j in range(len(L)):
        for i in range(j):
            k=bit[orient(sub(L[i],L[j]))].bit_length()-1
            collisions[k].append((j,i))
    point_data=[(pos[q],[pos[sub(q,d)] for d in P]) for q in sorted(Q)]
    anchors=[[pos[sub(p,d)] for p in P] for d in P]
    cap=1<<h
    counts=Counter()
    nodes_total=0
    worst=(0,None)
    unresolved=[]
    def test(t):
        # The class name is the smallest index equal to this label.
        rid=list(range(len(L)))
        for k in indices(t):
            for j,i in collisions[k]:
                if i<rid[j]: rid[j]=i
        if t in reps:
            n,a,b=reps[t]
            vals=[(x+y*a+z*b)%n for x,y,z in L]
            first={}
            assert [first.setdefault(v,i) for i,v in enumerate(vals)]==rid
        allsig=sum(1<<j for j in set(rid))
        point_sig={}
        for q,labels in point_data:
            s=sum(1<<j for j in {rid[i] for i in labels})
            assert s.bit_count()==h and point_sig.setdefault(rid[q],s)==s
        candidates={}
        for anchor in anchors:
            assert len({rid[i] for i in anchor})==h
            parts=[(0,allsig)]
            for i in anchor:
                j=rid[i]; u=1<<j; s=point_sig[j]
                parts += [(x|u,v&s) for x,v in parts]
            candidates.update(parts)
        groups=Counter(candidates.values())
        assert 0 not in groups
        stars=Counter()
        for s,w in groups.items():
            for j in indices(s): stars[j]+=w
        assert max(stars.values())==cap
        # A clique using a one-label signature is bounded by that star.
        sigs=sorted((s for s in groups if s.bit_count()>1),
                    key=lambda s:(-groups[s],-s.bit_count(),s))
        W=[groups[s] for s in sigs]
        if sum(W)<=cap: return "total_weight",0
        by_label=defaultdict(int)
        for i,s in enumerate(sigs):
            for j in indices(s): by_label[j] |= 1<<i
        adj=[]
        for i,s in enumerate(sigs):
            m=0
            for j in indices(s): m |= by_label[j]
            adj.append(m^(1<<i))

        nodes=0
        def search(A,need):
            nonlocal nodes
            nodes+=1
            if need<=0: return ()
            if A.bit_count()==0: return None
            if nodes%2048==0 and (nodes>=120000 or monotonic()-start>265):
                raise TimeoutError
            left=A; bound=0; order=[]
            while left:
                avail=left; largest=0
                while avail:
                    u=avail&-avail; i=u.bit_length()-1
                    largest=max(largest,W[i])
                    order.append((u,i,bound+largest))
                    left^=u; avail=(avail^u)&~adj[i]
                bound+=largest
            for u,i,prefix in reversed(order):
                if prefix<need: break
                sol=search(A&adj[i],need-W[i])
                if sol is not None: return (i,)+sol
                A^=u
            return None
        try:
            sol=search((1<<len(W))-1,cap+1)
        except TimeoutError:
            return "unfinished",nodes
        if sol is None: return ("root_coloring" if nodes==1 else "branching"),nodes
        if t not in reps:
            print("FORMAL POSITIVE, needs realization",h,t,flush=True)
            return "formal_positive",nodes
        chosen={sigs[i] for i in sol}
        xs=[sum(1<<vals[j] for j in indices(x))
            for x,s in candidates.items() if s in chosen]
        D=[dot(p,(1,a,b))%n for p in P]
        blocks=[sum(1<<((d+k)%n) for d in D) for k in range(n)]
        maximal=sorted(x for x in xs if not any(x!=y and x&~y==0 for y in xs))
        assert len(set(xs))==len(xs)>cap
        assert all(any((x|y)&~d==0 for d in blocks) for i,x in enumerate(xs) for y in xs[:i+1])
        print("COUNTEREXAMPLE n D",n,D,"maximal omission masks",maximal,
              "verified clique size",len(xs),"pairs",len(xs)*(len(xs)+1)//2,flush=True)
        raise SystemExit

    print("BEGIN",h,"M",M,"types",len(types),"orbits",len(tasks),
          "orbits_without_cyclic_witness",sum(t not in reps for t,_ in tasks),flush=True)
    for idx,(t,multiplicity) in enumerate(tasks):
        if monotonic()-start>265:
            print("GLOBAL TIME LIMIT",h,idx,len(tasks),flush=True)
            break
        status,nodes=test(t)
        counts[status]+=multiplicity
        nodes_total+=nodes
        if nodes>worst[0]: worst=(nodes,reps.get(t,("formal",t)))
        if status in ("unfinished","formal_positive"): unresolved.append((status,t,reps.get(t)))
    print("RESULT",h,"counts_by_type",dict(counts),"search_nodes_over_orbits",nodes_total,
          "worst_nodes_and_representative",worst,"unresolved",unresolved[:12],
          "elapsed",round(monotonic()-start,2),flush=True)

for h in (6,7): run(h)
```
