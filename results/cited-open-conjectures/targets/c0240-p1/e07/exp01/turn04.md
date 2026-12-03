```python
from pathlib import Path
import pickle
from collections import Counter

exec(Path("nine_torus.py").read_text(), globals())
exec(Path("nine_anchor3.py").read_text(), globals())

solver = r'''
from collections import Counter

def placement_pools(n,D):
    # Normalize a nonempty minimizing anchor so it contains zero.
    blocks=[tuple((a-b)%n for a in D) for b in D]
    shifts=[1<<((-b)%n) for b in D]
    central=sum(shifts)
    sites=sorted(set().union(*blocks))
    sitebit={x:1<<i for i,x in enumerate(sites)}
    places={x:sum(1<<((x-a)%n) for a in D) for x in sites}
    full=(1<<n)-1
    holes={}
    for b in blocks:
        table=[(0,full)]
        for x in b:
            bit,p=sitebit[x],places[x]
            table += [(h|bit,q&p) for h,q in table]
        holes.update(table)
    w=Counter(holes.values())
    anchors={p for h,p in holes.items() if h&sitebit[0] and h.bit_count()>=2
             and p.bit_count()>=2}
    assert all(not(p&~central) for p in anchors)
    # Represent each mask of weight w with w consecutive bits, so a
    # bit_count on a neighborhood is an exact weighted sum.
    items=[]
    byshift={}
    offset=0
    for p,v in w.items():
        bits=((1<<v)-1)<<offset
        offset+=v
        items.append((p,p.bit_count(),bits))
        s=p
        while s:
            b=s&-s; s-=b
            byshift[b]=byshift.get(b,0)|bits
    def neighbors(p):
        s=p; v=0
        while s:
            b=s&-s; s-=b
            v |= byshift[b]
        return v
    elig={k:0 for k in {p.bit_count() for p in anchors}}
    for k in elig:
        for p,c,bits in items:
            if c>=k: elig[k]|=bits
    pools={}
    for a in anchors:
        pool=elig[a.bit_count()]&neighbors(a)
        if pool.bit_count()>=513: pools[pool]=a
    if not pools: return 0,[]
    graph=[(p,bits,neighbors(p)) for p,c,bits in items if c>=2]
    hard=[]
    for pool,a in pools.items():
        while pool.bit_count()>=513:
            new=0
            for p,bits,adj in graph:
                if pool&bits and (pool&adj).bit_count()>=513:
                    new|=bits
            if new==pool:
                hard.append((a,pool.bit_count(),
                             tuple((p,w[p]) for p,bits,adj in graph if pool&bits)))
                break
            pool=new
    return len(pools),hard
'''
Path("nine_pools.py").write_text(solver)
exec(solver,globals())

with open("nine_seven3.pkl","rb") as f:
    lines,points=pickle.load(f)

def twosig(m,X):
    v={}
    out=[]
    for i in range(9):
        for j in range(i,9):
            a,b=X[i],X[j]
            s=tuple(x+y for x,y in zip(a[:-1],b[:-1]))+((a[-1]+b[-1])%m,)
            out.append(v.setdefault(s,len(v)))
    return tuple(out)

def twopoint(n,Y):
    v={}
    return tuple(v.setdefault((Y[i]+Y[j])%n,len(v))
                 for i in range(9) for j in range(i,9))

def line_models(m,X):
    assert all(len(row)==2 for row in X)
    from itertools import combinations_with_replacement
    sums={(sum(X[i][0] for i in I),sum(X[i][1] for i in I)%m)
          for I in combinations_with_replacement(range(9),3)}
    equations={(u-a,(v-b)%m) for a,b in sums for u,v in sums if u>a}
    fractions=set()
    for a,b in equations:
        for j in range(a):
            N=m*a; z=(j*m-b)%N
            g=gcd(z,N)
            fractions.add((z//g,N//g))
    # A parameter with denominator m*K cannot lie on a nonconstant
    # three-sum wall if K exceeds every difference of slopes.
    K=1+max((a for a,b in equations),default=1)
    generic=(1,m*K)
    assert generic not in fractions
    sig=twosig(m,X)
    for z,q in [generic]+sorted(fractions):
        N=m*q//gcd(m,q)
        Y=tuple((a*z*(N//q)+b*(N//m))%N for a,b in X)
        # A two-sum specialization was separately visited in the
        # two-sum arrangement; here refine only its open stratum.
        if len(set(Y))!=9 or twopoint(N,Y)!=sig: continue
        g=gcd(N,*Y)
        yield (N//g,tuple(sorted(v//g for v in Y))), (z,q)==generic

raw=set(points)
gen=set()
num=Counter()
for tag,(m,X) in lines:
    for obj,generic in line_models(m,X):
        raw.add(obj)
        if generic: gen.add(obj)
        num["generic" if generic else "special"]+=1

# Test each affine orbit once. Translation lets us normalize at any
# of the nine points, not necessarily at residue 0 in sorted order.
models={}
for n,D in sorted(raw):
    obj=(n,affine(n,D))
    models[obj]=models.get(obj,False) or ((n,D) in gen)

with open("nine_models7.pkl","wb") as f:
    pickle.dump(models,f)
print("seven-edge line refinements:",dict(num),"raw models:",len(raw),
      "affine models including original points:",len(models),flush=True)

hard7={}
stats=Counter()
for (n,D),isgeneric in models.items():
    c,h=placement_pools(n,D)
    stats["models"]+=1
    stats["tested anchor pools"]+=c
    stats["surviving pools"]+=len(h)
    if h:
        hard7[n,D]=h
        stats["hard generic" if isgeneric else "hard nongeneric"]+=1
with open("nine_hard7.pkl","wb") as f:
    pickle.dump(hard7,f)
print("exact weight pruning:",dict(stats))
print("unresolved (not witnesses):",
      [(obj,len(h),max(r[1] for r in h)) for obj,h in hard7.items()])
```
