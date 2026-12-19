```python
from itertools import permutations, product, combinations_with_replacement
from functools import lru_cache
from collections import Counter
import numpy as np

I = tuple(range(7))
J = tuple(range(1,8))
wt = lambda h: sum(x*x for x in h)
par = lambda h: tuple(x & 1 for x in h)
shapes = [h for h in combinations_with_replacement(range(7),7) if sum(h)==14 and wt(h)==40]
rows = sorted({p for h in shapes for p in permutations(h)})
supports = [tuple((r & j).bit_count()%2 for j in J) for r in J]
groups = [[h for h in rows if par(h)==s] for s in supports]

def mask(x):
    return int.from_bytes(np.packbits(x,bitorder="little").tobytes(),"little")

def complete(gs, target, gauge=False):
    arr = [np.array(g,dtype=np.int16) for g in gs]
    adj = {(i,j):[mask(x) for x in (arr[i] @ arr[j].T == target)]
           for i in I for j in range(i+1,7)}
    @lru_cache(None)
    def canon(i,seen):
        out = 0
        for t,a in enumerate(gs[i]):
            old = [j for j in I if (seen>>j)&1 and a[j]]
            if old and a[old[0]] < 0: continue
            if any(a[j]<0 and not (seen>>j)&1 for j in I): continue
            out |= 1<<t
        return out
    def rec(i,path,ds,seen):
        if i==7:
            yield path
            return
        opts=ds[0] & (canon(i,seen) if gauge else -1)
        while opts:
            b=opts&-opts
            opts-=b
            t=b.bit_length()-1
            rest=[ds[j-i]&adj[i,j][t] for j in range(i+1,7)]
            if all(rest):
                a=gs[i][t]
                yield from rec(i+1,path+(a,),rest,seen|sum(1<<j for j in I if a[j]))
    yield from rec(0,(),[(1<<len(g))-1 for g in gs],0)

def normalize(A):
    A=[list(a) for a in A]
    seen=set()
    for a in A:
        old=[j for j in I if j in seen and a[j]]
        if old and a[old[0]]<0:
            a[:]=[-x for x in a]
        for j in I:
            if a[j] and j not in seen:
                if a[j]<0:
                    for b in A: b[j]=-b[j]
                seen.add(j)
    return tuple(map(tuple,A))

perms=list(permutations(I))
autos=[]
for p in perms:
    sp=[tuple(s[j] for j in p) for s in supports]
    if set(sp)==set(supports):
        autos.append((tuple(sp.index(s) for s in supports),p))
def action(M,r,p):
    return tuple(tuple(M[i][j] for j in p) for i in r)

remaining=set(complete(groups,26))
reps=[]
while remaining:
    H=min(remaining)
    orb={action(H,r,p) for r,p in autos}
    remaining-=orb
    stab=[(r,p) for r,p in autos if action(H,r,p)==H]
    opts=[[a for a in product(*(range(-x,x+1,2) for x in h)) if wt(a)==16] for h in H]
    aa=set(complete(opts,0,True))
    while aa:
        A=min(aa)
        ao={normalize(action(A,r,p)) for r,p in stab}
        assert ao <= aa
        aa-=ao
        reps.append((H,A,len(orb),len(ao)))

# In a (d,j) cell let X and Y be the low endpoints of the +j and -j
# arcs, respectively: x->x+j or y+j->y. Comparing the seed with
# translated inverses forces the |X|*|Y| cross differences, up to sign,
# to be distinct and to avoid d. They also avoid j: a difference of ±j
# would repeat a head or tail. Thus a cell with six cross differences
# (all but one of the seven distances) must have d=j.
# Label columns by signed distances. Row labels and signs are forced by
# A times the signed label vector, modulo 15.
v=np.array([tuple(x*s for x,s in zip(p,(1,)+sg))
            for p in permutations(J) for sg in product((1,-1),repeat=6)],dtype=np.int16)
def enc(M,offset):
    return '/'.join(''.join(str(x+offset) for x in r) for r in M)
print("H and A+4 encodings; H orbit size, A orbit in H stabilizer, labels before/after six-cross test")
for H,A,oh,oa in reps:
    h=np.array(H); a=np.array(A)
    m=(-v @ a.T)%15
    d=np.minimum(m,15-m)
    ok=np.all(np.sort(d,axis=1)==J,axis=1)
    before=int(ok.sum())
    mixed=(h*h-a*a)//4
    for i,j in zip(*np.where(mixed==6)):
        ok &= (d[:,i]==np.abs(v[:,j]))
    print(enc(H,0),enc(A,4),oh,oa,before,int(ok.sum()))
```
