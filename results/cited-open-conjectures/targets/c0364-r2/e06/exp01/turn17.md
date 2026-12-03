```python
from itertools import combinations, product, permutations
from collections import Counter, defaultdict
from functools import lru_cache
import random
import numpy as np

# Disjoint work batches; columns: dimension, patterns, simplices, residues,
# binary-seed translations, direct four-hive seeds, new-seed translations.
blocks = [
 (7,52,32118,32368,27982,1444,2942),
 (7,670,555915,557986,491559,21383,45044),
 (7,357,439273,440280,379305,16999,43976),
 (7,80,131387,131694,100810,5332,25552),
 (8,140,231497,233501,219209,6189,8103),
 (8,450,1126859,1132196,1074466,25489,32241),
 (8,184,355713,356766,339881,6395,10490),
 (8,84,299930,300798,280069,6182,14547),
 (8,15,75770,76068,61343,2260,12465),
 (9,242,1088593,1097945,1067487,15757,14701),
 (9,112,906123,912198,890125,12694,9379),
 (9,243,1441139,1447182,1416337,14531,16314),
 (9,11,113806,114282,108873,1442,3967),
 (9,2,27366,27561,26227,424,910),
 (10,73,945038,955329,943502,7091,4736),
 (10,154,1885806,1901196,1879591,13144,8461),
 (10,118,2151634,2164759,2143054,12365,9340),
 (11,25,908348,920909,915545,3589,1775),
 (11,126,4250496,4287925,4268173,13681,6071),
 (11,21,1067494,1075826,1070566,3231,2029),
 (12,45,4574464,4629692,4619808,7414,2470),
 (12,15,1215796,1221475,1220000,1107,368),
 (12,3,420696,424066,423242,561,263),
 (13,18,4716212,4769885,4766018,3073,794)]
groups=defaultdict(lambda:np.zeros(6,dtype=np.int64))
for d,*row in blocks:
    assert row[2]==sum(row[3:])
    groups[d]+=row
for d,row in sorted(groups.items()): print("fiber dimension",d,"totals",row.tolist())
print("GRAND TOTAL",sum(groups.values()).tolist(),flush=True)

def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    idx={p:h for h,p in enumerate(cells)}
    edges=[(idx.get((i-1,j),-1),idx.get((i,j+1),-1)) for i,j in cells]
    u=[0]*len(b); w=[-1]*(len(edges)+1)
    def dfs(h,lim):
        if h==len(edges): return 1
        up,rt=edges[h]; z=0
        for v in range(w[up]+1,w[rt]+1 if rt>=0 else len(b)):
            if u[v]==b[v] or (v and u[v]>=u[v-1]): continue
            u[v]+=1; w[h]=v; z+=dfs(h+1,lim-z); u[v]-=1
            if z==lim: break
        return z
    return dfs(0,cap)
def part(g): return tuple(sum(g[j:]) for j in range(7))
def bits(t): return tuple(m>>j&1 for m in t for j in range(6))
def abc(g):
    a,b,c=(part(g[i:i+6]) for i in (0,6,12))
    q,r=divmod(sum(a+b+c),7)
    return None if r else (a,b,tuple(q-x for x in c[::-1]))
A=[part(bits((i,))) for i in range(64)]
tot=list(map(sum,A))
seeds=[]; counts=Counter()
for i,j,h in product(range(64),repeat=3):
    q,r=divmod(tot[i]+tot[j]+tot[h],7)
    if r: continue
    n=lr(A[i],A[j],tuple(q-x for x in reversed(A[h])))
    counts[n]+=1
    if n==4: seeds.append((i,j,h))
print("ordered binary boundaries checked directly, LR counts capped at four:",sorted(counts.items()))
assert len(seeds)==9964
rs=lambda m:int(f"{m:06b}"[::-1],2)
S=set(seeds)
assert all(tuple(map(rs,t)) in S and all(p in S for p in permutations(t)) for t in S)

# Independently enumerate integral hive labels using only elementary rhombi.
sites=[(i,j) for i in range(8) for j in range(8-i)]
idx={p:h for h,p in enumerate(sites)}
inside=[idx[i,j] for i,j in sites if i*j and i+j<7]
R=[]
for (x,y),(z,w) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in sites:
        pts=((i+x,j+y),(i+z,j+w),(i,j),(i+x+z,j+y+w))
        if all(v in idx for v in pts): R.append(tuple(idx[v] for v in pts))
assert len(R)==63 and len(inside)==15
def hives(triple,cap):
    a,b,c=triple
    def sums(x):
        z=[0]
        for v in x: z.append(z[-1]+v)
        return z
    aa,bb,cc=map(sums,triple)
    L=[cc[j]+i*a[-1] for i,j in sites]
    U=[cc[j]+i*a[0] for i,j in sites]
    for k in range(8):
        for p,v in [((k,0),aa[k]),((0,k),cc[k]),((7-k,k),aa[-1]+bb[k])]:
            L[idx[p]]=U[idx[p]]=v
    out=[]
    def visit(l,u):
        while True:
            change=False
            for i,j,k,m in R:
                room=u[i]+u[j]-l[k]-l[m]
                if room<0: return
                for p in (i,j):
                    n=u[p]-room
                    if n>l[p]: l[p]=n; change=True
                for p in (k,m):
                    n=l[p]+room
                    if n<u[p]: u[p]=n; change=True
            if not change: break
        free=[p for p in inside if u[p]>l[p]]
        if not free:
            assert all(l[i]+l[j]>=l[k]+l[m] for i,j,k,m in R)
            out.append(tuple(l[i] for i in inside)); return
        p=min(free,key=lambda p:u[p]-l[p])
        for val in range(l[p],u[p]+1):
            ll=l.copy(); uu=u.copy(); ll[p]=uu[p]=val; visit(ll,uu)
            if len(out)==cap: break
    visit(L,U)
    return out
T=(10,19,52); s=abc(bits(T)); hs=hives(s,100)
print("four-hive seed",s,"exact coefficient",len(hs),"interior order",[sites[i] for i in inside])
print("integral interior labels",hs)
rng=random.Random(437)
for t in rng.sample(seeds,80):
    assert len(hives(abc(bits(t)),4))==4
print("independent rhombus check passed on 80 ordered binary seeds",flush=True)

H=[]
for r in range(1,7):
    sub=list(combinations(range(7),r))
    sh={u:tuple(v-i for i,v in reversed(list(enumerate(u)))) for u in sub}
    val={u:tuple(7*sum(v<j for v in u)-r*j for j in range(1,7)) for u in sub}
    H.extend(val[i]+val[j]+val[tuple(6-v for v in k[::-1])]
             for i in sub for j in sub for k in sub
             if sum(sh[k])==sum(sh[i])+sum(sh[j]) and lr(sh[i],sh[j],sh[k],2)==1)
H=np.asarray(H)
def dim(g):
    ans=15
    for i in (0,6,12):
        cuts=[0]+[j+1 for j in range(6) if g[i+j]]+[7]
        ans-=sum((y-x)*(y-x-1)//2 for x,y in zip(cuts,cuts[1:]))
    return ans
g=np.array(bits(T)); h=H@g
assert h.min()==0 and np.all(h%7==0)
found=False
for k in range(2,8):
    for sub in combinations(range(18),k):
        if sum(j%6+1 for j in sub)%7: continue
        v=np.zeros(18,dtype=np.int64); v[list(sub)]=1
        if not 7<=dim(g+v)<=13: continue
        delta=H[:,sub].sum(axis=1)
        if delta.min()<0 or (h+delta).min()<=0: continue
        r=abc(tuple(v.tolist())); hr=hives(r,1)
        assert hr and abc(tuple((g+v).tolist()))==tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(s,r))
        print("explicit dominated strict family s+N*r, N>=1: r=",r,"one integral hive",hr[0],
              "gaps supported at",sub,"fiber dimension",dim(g+v),
              "min genuine Horn slacks of (s,r,s+r)",(h.min()//7,delta.min()//7,(h+delta).min()//7),flush=True)
        found=True; break
    if found: break
assert found
```
