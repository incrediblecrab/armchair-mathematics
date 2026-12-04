```python
from itertools import permutations, combinations
from collections import defaultdict, Counter
from time import monotonic

def prod(p,q):
    return tuple(q[i] for i in p)
def inv(p):
    return tuple(p.index(i) for i in range(len(p)))
def closure(n, gens, cap=None):
    e=tuple(range(n))
    seq,seen=[e],{e}
    for p in seq:
        for q in gens:
            r=prod(p,q)
            if r not in seen:
                seen.add(r)
                seq.append(r)
                if cap is not None and len(seq)>cap:
                    return []
    return seq
def even(p):
    return not (sum(x>y for x,y in combinations(p,2))&1)
def mul(a,b):
    v=0
    while b:
        if b&1: v^=a
        a=(a<<1)^(11 if a&4 else 0)
        b>>=1
    return v

H=closure(9,[tuple(x^1 for x in range(8))+(8,),
             tuple(mul(2,x) for x in range(8))+(8,),
             (8,)+tuple(next(y for y in range(1,8) if mul(x,y)==1) for x in range(1,8))+(0,),
             tuple(mul(x,x) for x in range(8))+(8,)])
by3=defaultdict(list)
for h in H: by3[h[:3]].append(h)
assert len(H)==1512 and all(map(even,H))
assert min(sum(x!=i for i,x in enumerate(h)) for h in H[1:])==6

# Construct the transitive 12-point representation of Mathieu M11
# from right cosets of a subgroup of order 660 in its 11-point action.
J=tuple(range(11))
a=J[1:]+J[:1]
b=list(J)
for cyc in ((2,6,10,7),(3,9,4,5)):
    for i,x in enumerate(cyc): b[x]=cyc[(i+1)%4]
b=tuple(b)
M=closure(11,[a,b],7920)
assert len(M)==7920
for s in M:
    if s!=J and prod(s,s)==J:
        L=closure(11,[a,s],660)
        if len(L)==660: break
assert len(L)==660
coset,cr={},[]
for p in M:
    if p not in coset:
        j=len(cr)
        cr.append(p)
        for l in L: coset[prod(l,p)]=j
assert len(cr)==12
def act(p):
    return tuple(coset[prod(q,p)] for q in cr)
G=[act(p) for p in M]
assert len(set(G))==7920 and all(map(even,G))

I=tuple(range(12))
prefixes=list(permutations(I,3))
small={u:tuple(v for v in I if v not in u)[:3] for u in prefixes}
def hcanon(p):
    base,tail=p[:3],p[3:]
    key=tuple(tail.index(x) for x in small[base])
    return base+min(tuple(tail[i] for i in h) for h in by3[key])
def allchoices(base):
    head=base+small[base]
    return sorted({hcanon(head+t) for t in permutations([x for x in I if x not in head])
                   if even(head+t)})

bad=[]
for a,b,c in combinations(I,3):
    if a>=3: continue
    for v,w in [(b,c),(c,b)]:
        r=list(I)
        r[a],r[v],r[w]=v,w,a
        bad.append(tuple(r))
for a,b,c,d in combinations(I,4):
    if a>=3: continue
    for u,v,w in [(b,c,d),(c,b,d),(d,b,c)]:
        r=list(I)
        r[a],r[u],r[v],r[w]=u,a,w,v
        bad.append(tuple(r))
assert len(bad)==1379

def experiment(K,name,budget=24):
    started=monotonic()
    inverse={k:inv(k) for k in K}
    normal,bases,parts={},{},[]
    for base in prefixes:
        if base in normal: continue
        j=len(parts)
        bases[j]=base
        stab=[]
        for k in K:
            u=tuple(k[x] for x in base)
            normal.setdefault(u,(j,inverse[k]))
            if u==base: stab.append(k)
        vs=[p for p in allchoices(base) if all(hcanon(prod(p,k))==p for k in stab)]
        parts.append(vs)
    print(name,"|K|",len(K),"prefix orbit sizes",sorted(Counter(j for j,k in normal.values()).values()),
          "stabilizer-compatible choices",list(map(len,parts)),flush=True)
    if not all(parts): return False
    verts=sum(parts,[])
    index={p:i for i,p in enumerate(verts)}
    masks=[sum(1<<index[p] for p in ps) for ps in parts]
    adj,valid=[],0
    full=(1<<len(verts))-1
    for i,p in enumerate(verts):
        hit=set()
        for r in bad:
            q=prod(r,p)
            j,k=normal[q[:3]]
            v=index.get(hcanon(prod(q,k)))
            if v is not None: hit.add(v)
        if i not in hit: valid|=1<<i
        adj.append(full & ~masks[normal[p[:3]][0]] & ~sum(1<<v for v in hit))
    allowed=[v&valid for v in masks]
    edges=Counter(sum((adj[index[p]]&allowed[j]).bit_count() for p in parts[i] if valid>>index[p]&1)
                  for i in range(len(parts)) for j in range(i))
    print(" self-compatible",[v.bit_count() for v in allowed],"interpart edge histogram",sorted(edges.items()),flush=True)
    nodes=0
    deadline=monotonic()+budget
    def dfs(left,avail,sel):
        nonlocal nodes
        nodes+=1
        if nodes%4096==0 and monotonic()>deadline: raise TimeoutError
        if not left: return sel
        j=min(left,key=lambda j:(allowed[j]&avail).bit_count())
        opts=allowed[j]&avail
        rest=[k for k in left if k!=j]
        while opts:
            bit=opts&-opts
            v=bit.bit_length()-1
            sol=dfs(rest,avail&adj[v],sel+[v])
            if sol is not None: return sol
            opts^=bit
        return None
    try: sol=dfs(list(bases),valid,[])
    except TimeoutError:
        print(" incomplete DFS",nodes,flush=True)
        return False
    if sol is None:
        print(" no clique; exhaustive nodes",nodes,flush=True)
        return False
    reps=[verts[i] for i in sol]
    packets=sorted({hcanon(prod(p,k)) for p in reps for k in K})
    assert len(packets)==1320 and len({p[:3] for p in packets})==1320 and all(map(even,packets))
    # Count H-orbits of odd products. As t ranges over internal swaps,
    # T H p = H T p, so each distinct odd orbit contributes exactly 1512.
    odd=set()
    for p in packets:
        for i,j in combinations(I,2):
            q=list(p)
            q[i],q[j]=q[j],q[i]
            odd.add(hcanon(tuple(q)))
    centers=len(packets)*1512
    assert len(odd)==len(packets)*66
    print(" CLIQUE seeds",reps,"nodes",nodes,"centers",centers,"odd internal products",len(odd)*1512,
          "odd S16 products",centers*120,"seconds",round(monotonic()-started,2),flush=True)
    return True

Ks=[
    ("transitive M11",G),
    ("M10 on twelve",[q for p,q in zip(M,G) if p[0]==0]),
    ("12-point unordered pair stabilizer",[q for q in G if {q[0],q[1]}=={0,1}]),
    ("11-point unordered pair stabilizer",[q for p,q in zip(M,G) if {p[0],p[1]}=={0,1}]),
    ("11-point ordered pair stabilizer",[q for p,q in zip(M,G) if p[:2]==(0,1)]),
    ("12-point ordered pair stabilizer",[q for q in G if q[:2]==(0,1)]),
]
for name,K in Ks:
    if experiment(K,name): break
```
