```python
from itertools import combinations, permutations, product
from functools import reduce, cache
from operator import xor
from collections import Counter

# Complete the 29-term CRT remainder test through one broken pair.
# Site i = (i//5,i%5); singleton binary labels are 1,...,7.
P = range(25)
A = [[5*((i//5+j//5)%5)+(i%5+j%5)%5 for j in P] for i in P]
N = [5*((-(i//5))%5)+(-(i%5))%5 for i in P]
def sm(xs): return reduce(lambda a,b:A[a][b],xs,0)
aff = [tuple(5*((a*(i//5)+b*(i%5)+u)%5)+(c*(i//5)+d*(i%5)+v)%5 for i in P)
       for a,b,c,d in product(range(5),repeat=4) if (a*d-b*c)%5
       for u,v in product(range(5),repeat=2)]
def profiles(k,total):
    if k==0:
        if total==0: yield ()
        return
    for x in range(max(1,total-4*(k-1)),min(4,total-k+1)+1):
        for v in profiles(k-1,total-x): yield (x,)+v

exc=[]
bases=[()]
for k in range(1,7):
    nxt=[]; seen=set()
    for b in bases:
        blocked=set(b)|{N[sm(q)] for q in combinations(b,4)}
        for x in P:
            if x in blocked: continue
            t=tuple(sorted(b+(x,)))
            mask=sum(1<<j for j in t)
            if mask in seen: continue
            seen.update(sum(1<<g[j] for j in t) for g in aff)
            nxt.append(t)
    bases=nxt
    if 4*k<11: continue
    for t in bases:
        perms={tuple(t.index(g[i]) for i in t) for g in aff if all(g[i] in t for i in t)}
        unseen=set(profiles(k,11))
        while unseen:
            r=min(unseen)
            unseen.difference_update(tuple(r[i] for i in pi) for pi in perms)
            seq=tuple(i for i,c in zip(t,r) for _ in range(c))
            T=sm(seq)
            if T in t or any(sm(q)==0 for q in combinations(seq,5)): continue
            tr={sm(q) for q in combinations(seq,3)}
            H=tuple(i for i in P if N[i] not in tr and A[T][i] not in tr)
            if H: exc.append((seq,H))
assert len(exc)==24

U=range(1,8)
quads=[q for q in combinations(U,4) if reduce(xor,q)==0]
group=[tuple(((a if i&1 else 0)^(b if i&2 else 0)^(c if i&4 else 0)) for i in U)
       for a,b,c in permutations(U,3) if a^b!=c]
qperms=[tuple(quads.index(tuple(sorted(p[i-1] for i in q))) for q in quads) for p in group]
@cache
def reps(k):
    seen=set(); out=[]
    for q in product(range(k),repeat=7):
        if q in seen: continue
        orb={tuple(q[i] for i in p) for p in qperms}
        seen.update(orb); out.append((q,len(orb)))
    assert len(seen)==k**7
    return out

# Inverse incidence matrix, evaluated on spatial sites in F5^2.
B=[[int(j in q) for j in U]+[int(i==j) for j in range(7)] for i,q in enumerate(quads)]
for i in range(7):
    j=next(j for j in range(i,7) if B[j][i]%5)
    B[i],B[j]=B[j],B[i]
    B[i]=[x*pow(B[i][i],-1,5)%5 for x in B[i]]
    for j in range(7):
        if j!=i:
            f=B[j][i]; B[j]=[(x-f*y)%5 for x,y in zip(B[j],B[i])]
inv=[v[7:] for v in B]
odd=[(q,reduce(xor,q),len(q)) for j in (1,3,5,7) for q in combinations(U,j)]
ALL=(1<<25)-1
summary=Counter(); examples={}
for seq,H in exc:
    sites=sorted(set(seq))
    forbid={}
    for s in sites:
        left=list(seq); left.remove(s)
        layers=[{0}]+[set() for _ in left]
        for x in left:
            for j in range(10,0,-1):
                layers[j].update(A[y][x] for y in layers[j-1])
        for j in (1,3,5,7):
            reachable=layers[(9-j)//2]|layers[(19-j)//2]
            for u in P:
                forbid[s,j,u]=sum(1<<N[A[u][v]] for v in reachable)
    def endpoint_possible(s,m):
        return any((m>>x)&(m>>A[s][N[x]])&1 for x in P)
    row=Counter()
    for qi,weight in reps(len(H)):
        qv=[H[i] for i in qi]
        single=tuple(5*(sum(b*(x//5) for b,x in zip(v,qv))%5)+
                     sum(b*(x%5) for b,x in zip(v,qv))%5 for v in inv)
        assert [sm(single[i-1] for i in q) for q in quads]==qv
        restrictions=[(z,j,sm(single[i-1] for i in q)) for q,z,j in odd]
        choices=[]
        for s in sites:
            allow=[ALL]*8
            for z,j,u in restrictions:
                allow[z]&=~forbid[s,j,u]
            labels=tuple(z for z,m in enumerate(allow) if endpoint_possible(s,m))
            if not labels: break
            choices.append(labels)
        survives=len(choices)==len(sites)
        row[survives]+=weight
        summary[len(H),survives,'orbits']+=1
        summary[len(H),survives,'assignments']+=weight
        if survives:
            examples.setdefault(len(H),(tuple(sorted(Counter(seq).items())),H,single,choices))
    print("profile",tuple(sorted(Counter(seq).items())),"holes",len(H),
          "of",len(H)**7,"singleton assignments surviving one broken pair",row[True],flush=True)
print("totals",sorted(summary.items()))
print("first survivors by hole count (pair profile, holes, singleton sites, allowed binary labels per site):",examples)
```
