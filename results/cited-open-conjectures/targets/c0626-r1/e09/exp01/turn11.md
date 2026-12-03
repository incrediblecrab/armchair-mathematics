```python
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np

# For each surviving joint profile, intersect the actual 13/28-pair
# completion holes with the two independent ordinary-block filters.
C = ((0,0),(0,1),(1,0),(1,1))
def sym(cap,p):
    x,y=cap[3]
    return [f for f in permutations(range(4)) if all(
        (cap[f[0]][i]+x*(cap[f[2]][i]-cap[f[0]][i])+
         y*(cap[f[1]][i]-cap[f[0]][i])-cap[f[3]][i])%p==0 for i in (0,1))]
def margins(edge,axis,p):
    co=[e[axis] for e in edge]
    pivot=[co.index(i) for i in range(4)]
    free=[j for j in range(len(co)) if j not in pivot]
    a=np.zeros((p**len(free),len(co)),dtype=np.int16)
    n=np.arange(len(a))
    for k,j in enumerate(free):
        a[:,j]=(n//p**k)%p
        a[:,pivot[co[j]]]-=a[:,j]
    return a,pivot
def lift(a,ii,target,p):
    b=a.copy(); b[:,ii]+=target
    return b%p
def crt(a,b):
    return ((10*a[:,None,:]+6*b[None,:,:])%15).reshape(-1,a.shape[1])
def rel(cap,p):
    x,y=cap[-1]
    return np.array([x+y-1,-y,-x,1],dtype=np.int16)%p
def survivors(D,acts):
    seen=set(); profiles={}
    for k in (5,6):
        for E in combinations(range(16),k):
            if E in seen: continue
            edge=tuple(divmod(x,4) for x in E)
            if any(len({q[i] for q in edge})<4 for i in (0,1)): continue
            seen.update(tuple(sorted(f[e] for e in E)) for f in acts)
            a,ii=margins(edge,0,3); b,jj=margins(edge,1,5)
            v=crt(lift(a,ii,-1,3),lift(b,jj,-1,5))
            v=v[(v.sum(axis=1)==41)&(v.min(axis=1)>0)]
            if not len(v): continue
            zero=[]
            for l,m in product(range(3),range(5)):
                z=crt(lift(a,ii,l*rel(C,3),3),lift(b,jj,m*rel(D,5),5))
                zero.append(z[np.isin(z.sum(axis=1),(15,30))])
            z=np.concatenate(zero)
            for x in v:
                if not (z<=x).all(axis=1).any():
                    orb={tuple(sorted(zip((f[e] for e in E),map(int,x)))) for f in acts}
                    profiles[min(orb)]=len(orb)
    return profiles

P=range(225)
def enc(x,y): return 15*(x%15)+y%15
def joint(u,v): return enc(10*u[0]+6*v[0],10*u[1]+6*v[1])
def add(g,h): return enc(g//15+h//15,g%15+h%15)
def mul(t,g): return enc(t*(g//15),t*(g%15))
def proj(g,p): return ((g//15)%p,(g%15)%p)
def ordinary_holes(cap,p):
    seq=[x for x in cap for _ in range(p-1)]
    return set(product(range(p),repeat=2))-{
        tuple(-sum(t[i] for t in q)%p for i in (0,1))
        for q in combinations(seq,p-2)}
def layers(sites):
    d=[{0}]+[set() for _ in range(28)]
    for s,c in sites:
        for i in range(c):
            for j in range(28,0,-1):
                d[j].update(add(h,s) for h in d[j-1])
    return d

# A singleton is (sum of four incident quad sums minus sum of three
# nonincident quad sums)/4, since the seven quad rows intersect in two.
def potential_singletons(H):
    d={0}
    for t in (1,1,1,1,-1,-1,-1):
        d={add(g,mul(t,h)) for g in d for h in H}
    return {mul(4,g) for g in d}  # 4 is its own inverse mod 15

for D in (C,C[:3]+((1,2),)):
    acts=[tuple(4*f[i]+g[j] for i,j in product(range(4),repeat=2))
          for f in sym(C,3) for g in sym(D,5)]
    prof=survivors(D,acts)
    assert sum(prof.values())==(1024 if D==C else 512)
    h3,h5=ordinary_holes(C,3),ordinary_holes(D,5)
    classes=Counter(); examples={}; detailed=[]
    for pr,w in sorted(prof.items()):
        sites=[(joint(C[e//4],D[e%4]),c) for e,c in pr]
        d=layers(sites)
        assert 0 not in d[15]
        raw={h for h in P if mul(-1,h) not in d[13]|d[28]}
        H={h for h in raw if proj(h,3) in h3 and proj(h,5) in h5}
        S=potential_singletons(H)
        # Absent doubled-singleton sites must be supplied by the even
        # label: at most one majority site plus one exceptional pair.
        missing=[(s,c) for s,c in sites if mul(8,s) not in S]
        viable=(len(missing)<=2 and sum(c>1 for s,c in missing)<=1)
        key=(len(pr),len(raw),len(H),len(S),viable)
        classes[key]+=w
        examples.setdefault(key,(pr,tuple(sorted(H))))
        if viable:
            detailed.append((pr,w,tuple(sorted(H))))
    print("mod5 cap",D,"profile orbits",len(prof),
          "rows (edges,raw holes,filtered holes,singleton domain,viable): count",sorted(classes.items()))
    print("viable representatives (edge/count,orbit size,quad holes encoded 15*x+y):",
          detailed,flush=True)
```
