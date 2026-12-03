```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm, prod
from random import Random
from sympy.combinatorics import Permutation, PermutationGroup

a=[28,33,23,78,71,90,57,84,26,20,61,35,6,43,14,65,12,45,50,15,29,8,0,16,58,86,53,17,96,94,92,55,88,54,21,4,48,47,77,75,74,79,2,3,64,68,81,62,44,52,46,9,66,10,51,11,80,89,95,63,85,69,5,67,70,18,1,82,91,83,97,22,30,7,13,24,34,19,37,38,39,41,25,98,42,56,27,31,60,73,40,59,36,72,49,32,87,99,76,93]
b=[37,16,38,54,52,22,7,55,62,24,13,17,93,34,88,19,85,69,3,30,63,44,56,72,67,45,83,64,21,0,43,12,5,66,92,60,11,84,77,51,15,47,58,70,82,59,50,91,28,41,87,36,33,97,90,99,25,98,49,20,9,73,75,65,18,80,48,53,6,96,46,1,27,39,95,81,35,32,10,61,8,94,29,4,74,42,71,86,76,2,79,40,68,26,89,31,57,14,23,78]
G=PermutationGroup(Permutation(a),Permutation(b))
S=G.order()
assert S==44352000
rng=Random(22412)
n=100
I=bytes(range(n))
def tab(x):
    return x.ljust(256,b'\0')
def inv(x):
    y=bytearray(n)
    for i,j in enumerate(x):
        y[j]=i
    return bytes(y)
def cycles(x):
    seen=set()
    out=[]
    for i in range(n):
        if i not in seen:
            j,c=i,[]
            while j not in seen:
                seen.add(j)
                c.append(j)
                j=x[j]
            out.append(c)
    return sorted(out,key=lambda c:-len(c))
def shape(x):
    return tuple(sorted(Counter(map(len,cycles(x))).items()))
def power(x,k):
    r=I
    while k:
        if k&1:
            r=r.translate(tab(x))
        x=x.translate(tab(x))
        k//=2
    return r
def units(m):
    return [k for k in range(1,m+1) if gcd(k,m)==1]

rows=[
    (1,44352000,((1,100),)),(6,72,((2,5),(6,15))),
    (3,720,((1,10),(3,30))),(2,2880,((2,50),)),
    (8,64,((1,2),(2,3),(4,3),(8,10))),(4,512,((1,8),(2,6),(4,20))),
    (2,7680,((1,20),(2,40))),(20,80,((10,2),(20,4))),
    (10,80,((5,4),(10,8))),(5,2000,((5,20),)),(4,7680,((2,10),(4,20))),
    (7,42,((1,2),(7,14))),(8,64,((2,2),(4,4),(8,10))),
    (4,128,((1,4),(2,8),(4,20))),(10,80,((10,10),)),
    (5,1200,((5,20),)),(8,64,((2,2),(4,4),(8,10))),
    (5,100,((1,5),(5,19))),(15,120,((5,2),(15,6))),
    (11,55,((1,1),(11,9))),(12,48,((2,1),(4,2),(6,3),(12,6))),
    (6,48,((1,2),(2,4),(3,6),(6,12)))]
weights=[S//N*len(units(m)) for m,N,_ in rows]
assert sum(weights)==S
byshape={}
for i,(_,_,sh) in enumerate(rows):
    byshape.setdefault(sh,[]).append(i)

# The two fixed-point-free cyclic 8-classes have equal normalizers.
# Certify distinctness by an exhaustive conjugacy test in HS.
def transporter(x,y):
    cs=cycles(x)
    base,sg=G.schreier_sims_incremental(base=cs[0][:7])
    gens=[bytes(g.array_form) for g in sg]
    prev={v:c[j-1] for c in cs for j,v in enumerate(c)}
    lens={v:len(c) for c in cs for v in c}
    ly={v:len(c) for c in cycles(y) for v in c}
    fixed,layers=set(),[]
    for v in base:
        tr,queue={v:I},[v]
        for u in queue:
            for g in gens:
                z=g[u]
                if z not in tr:
                    tr[z]=tr[u].translate(tab(g))
                    queue.append(z)
        layers.append((prev[v] if prev[v] in fixed else None,lens[v],tr))
        fixed.add(v)
        gens=[g for g in gens if g[v]==v]
    assert prod(len(tr) for _,_,tr in layers)==S
    for k in units(8):
        Y=power(y,k)
        def walk(i,R):
            if i==len(layers):
                return x.translate(tab(R))==R.translate(tab(Y))
            v,length,tr=layers[i]
            return any(walk(i+1,t.translate(tab(R))) for z,t in tr.items()
                       if (R[z]==Y[R[v]] if v is not None else ly[R[z]]==length))
        if walk(0,I):
            return True
    return False

reps={0:I}
words={0:(0,0)}
for step in range(6000):
    rank=rng.randrange(S)
    x=bytes(G.coset_unrank(rank).array_form)
    m=lcm(*(len(c) for c in cycles(x)))
    for k in range(1,m):
        if m%k:
            continue
        y=power(x,k)
        ids=byshape[shape(y)]
        if all(i in reps for i in ids):
            continue
        if len(ids)==1:
            i=ids[0]
        elif m//k==5:
            if m not in (15,20):
                continue
            # The 15-power centralizer contains a 3; the 20-power
            # class was identified by its normalizer in turn 3.
            i=15 if m==15 else 9
        else:
            if any(transporter(reps[j],y) for j in ids if j in reps):
                continue
            i=next(j for j in ids if j not in reps)
        if i not in reps:
            reps[i],words[i]=y,(rank,k)
    if len(reps)==len(rows):
        break
assert len(reps)==len(rows)
print("HS cyclic class IDs (1-based), order,N,Schreier rank,power:",
      [(i+1,*rows[i][:2],*words[i]) for i in range(len(rows))],flush=True)

def result(label,degree,fix):
    assert len(fix)==len(rows) and fix[0]==degree
    assert sum(w*f for w,f in zip(weights,fix))==S
    omitted=[i for i,f in enumerate(fix) if not f]
    D=sum(weights[i] for i in omitted)
    print(label,"index",degree,"H order",S//degree,"omitted class IDs",
          [i+1 for i in omitted],"D",D,"delta",Fraction(D,S),
          "325D-89|HS|",325*D-89*S,flush=True)

edges={(0,99)}
queue=[(0,99)]
for i,j in queue:
    for g in (a,b):
        e=tuple(sorted((g[i],g[j])))
        if e not in edges:
            edges.add(e)
            queue.append(e)
assert len(edges)==1100
nonedges=set(combinations(range(n),2))-edges
for name,pairs in [("HS/edge stabilizer",edges),("HS/nonedge stabilizer",nonedges)]:
    fix=[sum((x[i]==i and x[j]==j) or (x[i]==j and x[j]==i) for i,j in pairs)
         for x in (reps[h] for h in range(len(rows)))]
    result(name,len(pairs),fix)

# Equality of cyclic subgroups is equality of their sets of generators.
# Orbit the actual cyclic subgroup, then count its conjugates fixed by
# each parent representative; no subgroup-table fusion is assumed.
gs=[(inv(bytes(g)),tab(bytes(g))) for g in (a,b)]
for j in [6,3,10,2,9,15]:
    m,N,_=rows[j]
    def canonical(x):
        return min(power(x,k) for k in units(m))
    root=canonical(reps[j])
    orb=[root]
    seen={root}
    for v in orb:
        t=tab(v)
        for gi,g in gs:
            z=canonical(gi.translate(t).translate(g))
            if z not in seen:
                seen.add(z)
                orb.append(z)
    assert len(orb)==S//N
    conjugators=[(inv(reps[h]),tab(reps[h])) for h in range(len(rows))]
    fix=[0]*len(rows)
    for v in orb:
        generators={power(v,k) for k in units(m)}
        t=tab(v)
        for i,(xi,x) in enumerate(conjugators):
            fix[i]+=(xi.translate(t).translate(x) in generators)
    result("HS/N(cyclic class %d, order %d)"%(j+1,m),len(orb),fix)
```
