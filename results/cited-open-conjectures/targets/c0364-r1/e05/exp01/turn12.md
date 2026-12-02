```python
import itertools, math, time, hashlib
from collections import Counter
from functools import lru_cache
import numpy as np

start=time.monotonic()
def lr(a,b,c,cap=4,words=False):
    # Reverse-row reading; test the column above, row on the right,
    # and ballot prefix at every new cell.
    if min(c)<0 or any(x>y for x,y in zip(a,c)) or sum(a)+sum(b)!=sum(c):
        return [] if words else 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    ids={p:j for j,p in enumerate(cells)}
    top=[ids.get((i-1,j),-1) for i,j in cells]
    right=[ids.get((i,j+1),-1) for i,j in cells]
    val=[-1]*len(cells); used=[0]*len(b); result=[]
    def visit(h):
        if h==len(cells):
            result.append(tuple(v+1 for v in val) if words else 1)
            return
        i,j=cells[h]
        hi=min(i,len(b)-1,val[right[h]] if right[h]>=0 else i)
        for v in range(1+val[top[h]] if top[h]>=0 else 0,hi+1):
            if used[v]>=b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; val[h]=v
            visit(h+1)
            used[v]-=1
            if len(result)>=cap: return
    visit(0)
    return result if words else len(result)

part=[tuple(sum(m>>k&1 for k in range(i,7)) for i in range(8)) for m in range(128)]
area=np.array(list(map(sum,part)),dtype=int)
H=[]
for r in range(1,8):
    ss=list(itertools.combinations(range(8),r))
    sh=[tuple(x-i for i,x in reversed(list(enumerate(s)))) for s in ss]
    by={}
    for i,a in enumerate(sh): by.setdefault(sum(a),[]).append(i)
    for i,a in enumerate(sh):
        for j in range(i,len(ss)):
            for h in by.get(sum(a)+sum(sh[j]),()):
                if lr(a,sh[j],sh[h],2)!=1: continue
                u=tuple(7-z for z in reversed(ss[h]))
                H.append((r,ss[i],ss[j],u))
                if i!=j: H.append((r,ss[j],ss[i],u))
print("proper Horn inequalities",len(H),flush=True)

# Components are 8 times the centered Horn evaluations of a single
# gap mask. Keeping the positions, rather than only the maximum,
# will also give the list of thin Horn layers left by a seed.
cf=[]
for side in range(1,4):
    C=np.array([[8*sum(h<=k for h in t[side])-t[0]*(k+1) for k in range(7)]
                for t in H],dtype=np.int16)
    masks=np.array([[m>>k&1 for k in range(7)] for m in range(128)],dtype=np.int16)
    cf.append(masks@C.T)
rev=[int(f'{m:07b}'[::-1],2) for m in range(128)]
cost=[]
for m in range(128):
    p=[0]+[k+1 for k in range(7) if m>>k&1]+[8]
    cost.append(sum((b-a)*(b-a-1)//2 for a,b in zip(p,p[1:])))
def orbit(t):
    return set(itertools.permutations(t))|set(itertools.permutations(tuple(rev[m] for m in t)))
def parts(t):
    a,b,c=t
    h=(int(area[a]+area[b]+area[c]))//8
    return part[a],part[b],tuple(h-x for x in reversed(part[c]))

test=[]; eff=Counter()
for a in range(128):
    for b in range(a,128):
        ab=cf[0][a]+cf[1][b]
        for c in range(b,128):
            t=(a,b,c)
            if t>tuple(sorted(rev[z] for z in t)) or (area[a]+area[b]+area[c])%8: continue
            v=ab+cf[2][c]
            if minval:=int(v.min())<0: continue
            assert np.all(v%8==0)
            h=int(v.max())//8
            eff[h]+=1
            test.append((h,sum(z.bit_count() for z in t),t))
test.sort()
print("effective binary-gap seeds up to permutations and simultaneous duality",
      sorted(eff.items()),"seconds",round(time.monotonic()-start,1),flush=True)

# entry at bit mask w = best Horn-margin bound from a seed contained
# coordinatewise in w. Maintain a per-margin subset closure. A seed
# dominated in gaps at the same or a better margin need not be counted.
best=np.full(1<<21,127,dtype=np.uint8)
def address(t): return (t[0]<<14)|(t[1]<<7)|t[2]
def closure():
    for j in range(21):
        u=best.reshape(-1,2,1<<j)
        np.minimum(u[:,0],u[:,1],out=u[:,1])
winners=[]; queried=Counter(); layerstats=[]
for h,group in itertools.groupby(test,key=lambda u:u[0]):
    newly=0; lastsize=None
    for _,s,t in group:
        if s!=lastsize:
            closure(); lastsize=s
        if best[address(t)]<=h: continue
        # Order the tensor factors so the shortest word is enumerated.
        u=sorted(t,key=lambda z:(area[z],z))
        aa,bb,cc=parts((u[1],u[0],u[2]))
        cnt=lr(aa,bb,cc,4); queried[cnt]+=1
        if cnt<4: continue
        winners.append((h,t)); newly+=1
        for g in orbit(t): best[address(g)]=h
    closure()
    layerstats.append((h,newly,int(np.count_nonzero(best<=h))))
    if newly and h<=5:
        print("margin",h,"new minimal seed representatives",newly,
              "ordered masks covered",layerstats[-1][-1],flush=True)

S=np.array(cost,dtype=np.int16)
costs=(S[:,None,None]+S[None,:,None]+S[None,None,:]).ravel()
print("all layers (margin,new seed orbits,cumulative ordered masks)",layerstats)
print("exact capped LR calls",sorted(queried.items()))
print("least certified margin by wall cost; 127 means not covered by this bank")
for c in range(18):
    hist=Counter(map(int,best[costs==c]))
    print(c,sorted(hist.items()))
if winners:
    h,t=winners[0]
    aa,bb,cc=parts(t)
    v=(cf[0][t[0]]+cf[1][t[1]]+cf[2][t[2]])//8
    words=lr(aa,bb,cc,5000,True)
    print("first sharp-margin seed",t,"partitions",aa,bb,cc,
          "LR count (cap 5000)",len(words),"first four reverse-row words",
          [''.join(map(str,w)) for w in words[:4]],
          "Horn slack distribution",sorted(Counter(map(int,v)).items()))
print("ordered seed list SHA256",hashlib.sha256(repr(winners).encode()).hexdigest(),
      "seconds",round(time.monotonic()-start,1))
```
