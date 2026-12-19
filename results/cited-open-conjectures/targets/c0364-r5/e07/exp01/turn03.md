```python
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
import ctypes.util, shutil, time
import numpy as np

start=time.monotonic()
print("local libraries", {s:ctypes.util.find_library(s) for s in ("isl","z3","normaliz","cddgmp","ppl")}, flush=True)

def lr(a,b,c,cap=4):
    if sum(a)+sum(b)!=sum(c) or any(x>y for x,y in zip(a,c)): return []
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    grid=[[0]*z for z in c]; used=[0]*len(b); out=[]
    def visit(k):
        if k==len(cells):
            out.append(tuple(tuple(row[l:]) for row,l in zip(grid,a))); return
        i,j=cells[k]
        lo=grid[i-1][j]+1 if i else 1
        hi=grid[i][j+1] if j+1<c[i] else len(b)
        for v in range(lo,min(hi,i+1)+1):
            t=v-1
            if used[t]>=b[t] or (t and used[t]>=used[t-1]): continue
            grid[i][j]=v; used[t]+=1
            visit(k+1)
            used[t]-=1
            if len(out)>=cap: return
    visit(0)
    return out

H=[]; needs=[]
for r in range(1,8):
    S=list(combinations(range(1,9),r))
    P={i:tuple(x-j for j,x in reversed(list(enumerate(i,1)))) for i in S}
    coeff={i:tuple(8*sum(k<=j for k in i)-r*j for j in range(1,8)) for i in S}
    need={i:sum(1<<(j-1) for j in range(1,8) if j not in i and j+1 in i) for i in S}
    sizes={}
    for i in S: sizes.setdefault(sum(P[i]),[]).append(i)
    for ix,i in enumerate(S):
        for j in S[ix:]:
            for k in sizes.get(sum(P[i])+sum(P[j]),()):
                if len(lr(P[i],P[j],P[k],2))!=1: continue
                l=tuple(9-x for x in k[::-1])
                for u,v in ([(i,j)] if i==j else [(i,j),(j,i)]):
                    H.append(coeff[u]+coeff[v]+coeff[l])
                    needs.append((need[u],need[v],need[l]))
H=np.array(H,dtype=np.int16); needs=np.array(needs)
assert H.shape==(8499,21)
D=np.array([[(m>>j)&1 for j in range(7)] for m in range(128)],dtype=np.int16)
P=[tuple((m>>j).bit_count() for j in range(8)) for m in range(128)]
cost=[sum(v*(v-1)//2 for v in Counter(a).values()) for a in P]
sz=[sum(a) for a in P]
rev=[int(f"{m:07b}"[::-1],2) for m in range(128)]
pop=np.array([m.bit_count() for m in range(128)])
def canon(p): return min(tuple(sorted(p)),tuple(sorted(rev[m] for m in p)))
def orbit(p): return set(permutations(p))|set(permutations(rev[m] for m in p))
def tr(p):
    a,b,c=(P[m] for m in p); z=sum(sz[m] for m in p)
    if z%8 or z//8<c[0]: return None
    return a,b,tuple(z//8-x for x in c[::-1])
side=[D@H[:,7*k:7*k+7].T for k in range(3)]
sub=[np.array([j for j in range(128) if j&m==j],dtype=np.int16) for m in range(128)]
def bits(arr): return int.from_bytes(np.packbits(arr,bitorder="little").tobytes(),"little")
nonpos=[[bits(~np.any(H[:,[7*k+j for j in range(7) if m>>j&1]]>0,axis=1))
         for m in range(128)] for k in range(3)]
seeds=np.zeros((128,128,128),dtype=bool)
counts=Counter(); pats=[]
for p in combinations_with_replacement(range(128),3):
    if p!=canon(p): continue
    a,b,c=p
    if sum(cost[m] for m in p)==13: pats.append(p)
    triple=tr(p)
    if triple is None or (side[0][a]+side[1][b]+side[2][c]).min()<0: continue
    n=len(lr(*triple))
    counts[n]+=1
    if n==4:
        for i,j,k in orbit(p): seeds[i,j,k]=True
print("regenerated orbits",len(pats),"binary seeds by capped LR count",sorted(counts.items()),
      "seconds",round(time.monotonic()-start,1),flush=True)

# Screen first. A nonpositive Horn normal proves strict infeasibility.
# A translation on R is provisional until the omitted inequalities are implied.
hist=Counter(); bad=[]; rowcounts=[]
for a,b,c in pats:
    p=(a,b,c)
    if nonpos[0][a]&nonpos[1][b]&nonpos[2][c]:
        hist["strict infeasible: nonpositive Horn normal"]+=1; continue
    R=np.flatnonzero(((needs[:,0]&~a)==0)&((needs[:,1]&~b)==0)&((needs[:,2]&~c)==0))
    rowcounts.append(len(R))
    A,B,C=(sub[m] for m in p)
    u,v,w=np.nonzero(seeds[np.ix_(A,B,C)])
    u,v,w=A[u],B[v],C[w]
    order=np.argsort(pop[u]+pop[v]+pop[w],kind="stable")
    for s in range(0,len(order),32):
        i=order[s:s+32]
        V=side[0][np.ix_(u[i],R)]+side[1][np.ix_(v[i],R)]+side[2][np.ix_(w[i],R)]
        if np.any(np.all(V<=8,axis=1)):
            hist["four-tableau translation on screened rows"]+=1; break
    else:
        hist["no such binary translation"]+=1
        bad.append(p)
print("screen",dict(hist),"row counts min/median/max",np.percentile(rowcounts,[0,50,100]).tolist())
print("untranslated by gap count",sorted(Counter(sum(m.bit_count() for m in p) for p in bad).items()))
print("untranslated >=12 gaps",[(p,len(orbit(p))) for p in bad if sum(m.bit_count() for m in p)>=12][:80])
print("elapsed",round(time.monotonic()-start,1))
```
