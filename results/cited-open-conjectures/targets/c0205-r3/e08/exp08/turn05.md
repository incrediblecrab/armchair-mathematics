```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter
import numpy as np

V = range(18)
F = (1 << 18) - 1
A = 511
B = F ^ A
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

# Line vertex 3*i+t: top rim edge i--i+1, bottom rim edge, or rung i.
edge = []
for i in range(6):
    j = (i+1)%6
    edge.extend([{i,j}, {6+i,6+j}, {i,6+i}])
rows = tuple(sum(1<<j for j in V if i!=j and edge[i]&edge[j]) for i in V)
AB = [(u,v) for u in bits(A) for v in bits(rows[u]&B)]
BA = [(v,u) for u,v in AB]
assert len(AB)==8 and all(m.bit_count()==4 for m in rows)
bases = set()
gens = Counter()
for rem in combinations(AB,4):
    keep = set(AB)-set(rem)
    if len({u for u,v in keep})!=4 or len({v for u,v in keep})!=4:
        continue
    for rev in combinations(BA,4):
        for p in permutations(rev):
            gens["pairings"]+=1
            C=list(rows)
            for (a,b),(c,d) in zip(rem,p):
                if a==d or c==b or C[a]>>d&1 or C[c]>>b&1:
                    break
                C[a]^=(1<<b)|(1<<d)
                C[c]^=(1<<d)|(1<<b)
            else:
                gens["simple_pairings"]+=1
                bases.add(tuple(C))
print("AB arcs",AB,"generation",dict(gens),"distinct bases",len(bases),flush=True)

def transform(C,flip,dual):
    p=[(3*((v//3+3*dual)%6) +
        ((1-v%3) if flip and v%3<2 else v%3)) for v in V]
    R=[0]*18
    for u in V:
        for v in bits(C[u]):
            a,b=(p[v],p[u]) if dual else (p[u],p[v])
            R[a]|=1<<b
    return tuple(R)

def unions(rs):
    a=np.zeros(1<<len(rs),dtype=np.int32)
    for i,r in enumerate(rs):
        b=1<<i
        a[b:2*b]=a[:b]|r
    return a
def boundary(rs,u):
    return (unions(rs[:9])[u&A] | unions(rs[9:])[u>>9]) & ~u

def countpm(E):
    rs=sorted(E,key=int.bit_count)
    @lru_cache(None)
    def go(taken):
        i=taken.bit_count()
        if i==9: return 1
        return sum(go(taken|(1<<v)) for v in bits(rs[i]&~taken))
    return go(0)

pc=np.array([i.bit_count() for i in range(F+1)],dtype=np.uint8)
U=np.arange(F+1,dtype=np.int32)
fixed=tuple(r & (A if u<9 else B) for u,r in enumerate(rows))
U=U[(pc>=2)&(pc<=13)&(pc[boundary(fixed,U)]<=4)]
todo=set(bases)
st=Counter()
eh=Counter()
oh=Counter()
samples=[]
while todo:
    C=min(todo)
    orb={transform(C,f,d) for f in range(2) for d in range(2)}
    assert orb<=todo
    todo-=orb
    w=len(orb)
    st["orbits"]+=1
    st["bases"]+=w
    bd=boundary(C,U)
    ok=pc[bd]<=4
    us,bd=U[ok],bd[ok]
    small=pc[bd]<=3
    left,right=us[small],F^(bd[small]|us[small])
    E=[int(np.bitwise_or.reduce(right[((left>>u)&1)!=0],initial=0))&A for u in bits(B)]
    eh[sum(r.bit_count() for r in E)]+=w
    pm=countpm(E)
    if not pm: continue
    st["PM_bases"]+=w
    st["PM_orbits"]+=1
    st["eligible_matching_completions"]+=w*pm
    heavy=[(u,v) for u in bits(B) for v in bits(C[u]&A)]
    assert len(heavy)==4
    possible=0
    for x,y in heavy:
        incoming=sum(1<<i for i in V if C[i]>>y&1)
        if np.any(((bd>>y)&1!=0)&((us&incoming)==(1<<x))):
            possible+=1
    oh[possible]+=w
    if possible!=4: continue
    st["four_old_arcs_individually_possible_bases"]+=w
    st["matching_completions_after_old_screen"]+=w*pm
    Cmax=C[:9]+tuple(C[u]|E[u-9] for u in bits(B))
    if np.any(pc[boundary(Cmax,left)]<=3): continue
    st["strong_upper_hull_bases"]+=w
    st["strong_upper_hull_orbits"]+=1
    st["matching_completions_after_both_screens"]+=w*pm
    if len(samples)<3:
        samples.append((C,E,pm,w))
print("necessary screens",dict(st))
print("eligible B->A pair count : bases",sorted(eh.items()))
print("individually plausible original heavy arcs : PM bases",sorted(oh.items()))
print("sample survivors (rows, eligible masks ordered by tails 9..17, PM, orbit)",samples)
```
