```python
from itertools import product, permutations, combinations
from collections import Counter, defaultdict
from functools import reduce
from operator import xor
from sympy import Matrix

V = range(25)
def xy(i,j): return 5*(i%5)+j%5
def add(a,b): return xy(a//5+b//5,a%5+b%5)
def neg(a): return xy(-a//5,-a%5)
def det(a,b): return (a//5*(b%5)-a%5*(b//5))%5
sub = [[add(a,neg(b)) for b in V] for a in V]
ALL = (1<<125)-1
def rot(step,d):
    lo = sum(1<<i for i in range(125) if (i//step)%5<5-d)
    return lo,step*d,ALL^lo,step*(5-d)
moves = [[rot(step,d) for step,d in ((25,1),(5,b//5),(1,b%5)) if d] for b in V]
def extend(r,b,prune=True):
    if prune and (r>>(100+neg(b)))&1: return 0
    z=r
    for lo,k,hi,l in moves[b]: z=((z&lo)<<k)|((z&hi)>>l)
    return r|z
def reach(B):
    r=1
    for b in B: r=extend(r,b,False)
    return r
def holes(r): return tuple(q for q in V if not (r>>(75+neg(q)))&1)
def canon(B):
    best=None
    for o,i,j in permutations(sorted(set(B)),3):
        v,w=sub[i][o],sub[j][o]
        d=det(v,w)
        if not d: continue
        t=pow(d,-1,5)
        C=tuple(sorted(xy(t*det(sub[b][o],w),t*det(v,sub[b][o])) for b in B))
        if best is None or C<best: best=C
    return best
orbits=Counter()
P=[i for i in V if i not in (0,5,1)]
def search(B,r,start,k,caps):
    if not k:
        if holes(r): orbits[canon(B)]+=1
        return
    for j in range(start,len(P)):
        z=r
        for n in range(1,min(k,caps[j])+1):
            z=extend(z,P[j])
            if not z: break
            search(B+(P[j],)*n,z,j+1,k-n,caps)
for a in range(1,5):
    for b in range(1,a+1):
        for c in range(1,b+1):
            B=(0,)*a+(5,)*b+(1,)*c
            if len(B)<=11:
                search(B,reach(B),0,11-len(B),[c if p%5 else b for p in P])

J=tuple(range(1,8))
quads=[t for t in combinations(J,4) if reduce(xor,t)==0]
I=Matrix([[int(j in q) for j in J] for q in quads]).inv_mod(5)
I=[[int(I[i,j]) for j in range(7)] for i in range(7)]
acts=set()
for a,b,c in permutations(J,3):
    if a^b==c: continue
    f=[(a if j&1 else 0)^(b if j&2 else 0)^(c if j&4 else 0) for j in range(8)]
    acts.add(tuple(quads.index(tuple(sorted(f[j] for j in q))) for q in quads))
assert len(acts)==168
odd=[(u,reduce(xor,u),(-(len(u)+1)//2)%5)
     for n in (1,3,5,7) for u in combinations(J,n)]
def ssum(s,u):
    return xy(sum(s[j-1]//5 for j in u),sum(s[j-1]%5 for j in u))
def reps(h):
    seen=set()
    for q in product(h,repeat=7):
        if q in seen: continue
        orb={tuple(q[j] for j in g) for g in acts}
        seen.update(orb)
        s=tuple(xy(sum(t*(b//5) for t,b in zip(row,q)),
                   sum(t*(b%5) for t,b in zip(row,q))) for row in I)
        assert tuple(ssum(s,u) for u in quads)==q
        yield s,len(orb)
    assert len(seen)==len(h)**7

print("hard pair histogram affine orbits",len(orbits))
for B,mult in sorted(orbits.items()):
    h=holes(reach(B))
    sites=sorted(set(B))
    shifts={}
    for b in sites:
        L=list(B); L.remove(b); R=reach(L)
        for t in range(5):
            zs=[z for z in V if (R>>(25*t+z))&1]
            for w in V:
                shifts[b,t,w]=sum(1<<neg(add(z,w)) for z in zs)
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
    print("B",B,"normalized count",mult,"holes",h,
          "passing all one-broken-pair site tests",dict(passes),"first",first)
```
