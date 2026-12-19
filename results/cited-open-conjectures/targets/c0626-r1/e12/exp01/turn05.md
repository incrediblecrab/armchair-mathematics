```python
from itertools import permutations, combinations, product
from functools import reduce
from operator import xor
from collections import Counter
from sympy import Matrix

V=range(25)
def xy(i,j): return 5*(i%5)+j%5
plus=[[xy(a//5+b//5,a%5+b%5) for b in V] for a in V]
neg=[xy(-(a//5),-(a%5)) for a in V]
sub=[[plus[a][neg[b]] for b in V] for a in V]
assert all(plus[b][neg[b]]==0 for b in V)  # turn 4 used (-a)//5 instead
def det(a,b): return ((a//5)*(b%5)-(a%5)*(b//5))%5
full=(1<<125)-1
def rot(k,d):
    lo=sum(1<<j for j in range(125) if (j//k)%5<5-d)
    return lo,k*d,full^lo,k*(5-d)
moves=[[rot(k,d) for k,d in ((25,1),(5,b//5),(1,b%5)) if d] for b in V]
def extend(r,b,prune):
    if prune and (r>>(100+neg[b]))&1: return 0
    z=r
    for lm,k,hm,l in moves[b]: z=((z&lm)<<k)|((z&hm)>>l)
    return r|z
def reach(B):
    r=1
    for b in B: r=extend(r,b,False)
    return r
def holes(r): return tuple(q for q in V if not (r>>(75+neg[q]))&1)
def canon(B):
    best=None
    for o,i,j in permutations(sorted(set(B)),3):
        v,w=sub[i][o],sub[j][o]
        d=det(v,w)
        if not d: continue
        di=pow(d,-1,5)
        C=tuple(sorted(xy(di*det(sub[b][o],w),di*det(v,sub[b][o])) for b in B))
        if best is None or C<best: best=C
    return best
P=[b for b in V if b not in (0,5,1)]
orbits=Counter()
counts=Counter()
def search(B,r,start,k,caps):
    if not k:
        h=holes(r)
        counts[len(h)]+=1
        if h: orbits[canon(B)]+=1
        return
    for j in range(start,len(P)):
        z=r
        for n in range(1,min(k,caps[j])+1):
            z=extend(z,P[j],True)
            if not z: break
            search(B+(P[j],)*n,z,j+1,k-n,caps)
for a in range(1,5):
    for b in range(1,a+1):
        for c in range(1,b+1):
            B=(0,)*a+(5,)*b+(1,)*c
            if len(B)<=11:
                search(B,reach(B),0,11-len(B),[c if p%5 else b for p in P])
assert counts=={0:140,1:13,2:24,5:11}
print("corrected base census, normalized counts",sorted(counts.items()),"hard affine orbits",len(orbits))

J=tuple(range(1,8))
quads=[u for u in combinations(J,4) if reduce(xor,u)==0]
I=Matrix([[int(j in q) for j in J] for q in quads]).inv_mod(5)
I=[[int(I[i,j]) for j in range(7)] for i in range(7)]
acts=set()
for a,b,c in permutations(J,3):
    if a^b==c: continue
    f=[(a if j&1 else 0)^(b if j&2 else 0)^(c if j&4 else 0) for j in range(8)]
    acts.add(tuple(quads.index(tuple(sorted(f[j] for j in q))) for q in quads))
odd=[(u,reduce(xor,u),(-((len(u)+1)//2))%5)
     for n in (1,3,5,7) for u in combinations(J,n)]
def ssum(s,u): return xy(sum(s[j-1]//5 for j in u),sum(s[j-1]%5 for j in u))
rep_cache={}
def reps(h):
    if h not in rep_cache:
        seen=set()
        rep_cache[h]=[]
        for q in product(h,repeat=7):
            if q in seen: continue
            orb={tuple(q[j] for j in g) for g in acts}
            seen.update(orb)
            s=tuple(xy(sum(t*(b//5) for t,b in zip(row,q)),
                       sum(t*(b%5) for t,b in zip(row,q))) for row in I)
            assert tuple(ssum(s,u) for u in quads)==q
            rep_cache[h].append((s,len(orb)))
        assert len(seen)==len(h)**7
    return rep_cache[h]
for B,mult in sorted(orbits.items()):
    h=holes(reach(B))
    assert all(not det(sub[x][h[0]],sub[h[-1]][h[0]]) for x in h)
    # Independent indexed subset check, including exact rather than modular lengths.
    reached=set()
    for k in (3,5,8,10):
        for c in combinations(B,k):
            reached.add((k,xy(sum(b//5 for b in c),sum(b%5 for b in c))))
    assert not any((k,0) in reached for k in (5,10))
    assert h==tuple(q for q in V if all((k,neg[q]) not in reached for k in (3,8)))
    sites=sorted(set(B))
    shifts={}
    for b in sites:
        L=list(B); L.remove(b); R=reach(L)
        for t in range(5):
            zs=[z for z in V if (R>>(25*t+z))&1]
            for w in V: shifts[b,t,w]=sum(1<<neg[plus[z][w]] for z in zs)
    passes=Counter()
    first=None
    for s,weight in reps(h):
        layers=[(label,t,ssum(s,u)) for u,label,t in odd]
        choices=[]
        for b in sites:
            good=[0]*8
            for label,t,w in layers: good[label]|=shifts[b,t,w]
            options=[(r,x,sub[b][x]) for r in range(8) for x in V if x<=sub[b][x]
                     and not ((good[r]>>x | good[r]>>sub[b][x])&1)]
            if not options: break
            choices.append(options)
        if len(choices)==len(sites):
            passes["ordered"]+=weight
            passes["binary_orbits"]+=1
            if first is None: first=(s,[len(opts) for opts in choices])
    print("B",B,"norm",mult,"holes",h,"one-break survivors",dict(passes),"first",first)
```
