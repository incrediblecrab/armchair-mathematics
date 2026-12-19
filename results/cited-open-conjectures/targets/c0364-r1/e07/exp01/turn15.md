```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
import hashlib, time
import numpy as np

start=time.monotonic()
# Double leading flat at the top Weyl facet. In the q chart delete row 1
# and the one remaining 1 in row q+1. The rank-seven tableau must now
# have at least one 1 strictly below row q: this is exactly the missing
# ballot condition when mu1=mu2. It also guarantees the reinserted 1
# comes before the last 2. Test this marked condition, not the unmarked
# rank-seven coefficient.
def grid(n):
    V=[(i,j) for j in range(n+1) for i in range(n+1-j)]
    ix={p:k for k,p in enumerate(V)}
    edges=defaultdict(list)
    def tri(a,b,c):
        for p,q,t in ((a,b,c),(b,c,a),(c,a,b)):
            edges[tuple(sorted((ix[p],ix[q])))].append(ix[t])
    for i,j in V:
        if i+j<n: tri((i,j),(i+1,j),(i,j+1))
        if i+j<n-1: tri((i+1,j),(i,j+1),(i+1,j+1))
    rh=[(*e,*t) for e,t in sorted(edges.items()) if len(t)==2]
    R=np.zeros((len(rh),len(V)),dtype=np.int16)
    for k,(a,b,c,d) in enumerate(rh): R[k,[a,b,c,d]]=[1,1,-1,-1]
    paths=[[ix[i,0] for i in range(n+1)],[ix[n-i,i] for i in range(n+1)],
           [ix[0,i] for i in range(n+1)]]
    D=np.zeros((3,n,len(V)),dtype=np.int16)
    for t,path in enumerate(paths):
        for i,(p,q) in enumerate(zip(path,path[1:])): D[t,i,[p,q]]=[-1,1]
    return V,ix,R,D
@lru_cache(None)
def lr2(a,b,c):
    if any(x>y for x,y in zip(a,c)): return 0
    cells=[(i,j) for i in range(len(c)) for j in range(c[i]-1,a[i]-1,-1)]
    tab={}; used=[0]*len(b)
    def go(t):
        if t==len(cells): return 1
        i,j=cells[t]; total=0
        for v in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(b)-1)+1):
            if used[v]==b[v] or (v and used[v]>=used[v-1]): continue
            used[v]+=1; tab[i,j]=v
            total+=go(t+1)
            used[v]-=1; del tab[i,j]
            if total>=2: return 2
        return total
    return go(0)
def facets(n):
    out=[]
    for r in range(1,n):
        ps={sum(1<<p for p in s):tuple(reversed([p-i for i,p in enumerate(s)]))
            for s in combinations(range(n),r)}
        groups=defaultdict(list)
        for k,a in ps.items(): groups[sum(a)].append(k)
        for i,a in ps.items():
            for j,b in ps.items():
                if i>j: continue
                for k in groups[sum(a)+sum(b)]:
                    if lr2(a,b,ps[k])==1:
                        out.append((i,j,k))
                        if i!=j: out.append((j,i,k))
    return sorted(out)
F=facets(7); E=facets(8); ei={f:i for i,f in enumerate(E)}
lift=np.array([ei[tuple(1+2*x for x in f)] for f in F])
rk=np.array([f[0].bit_count() for f in E])
mar=np.where((rk>=2)&(rk<=6),2,1)
V,ix,R,D=grid(7)
def bit(a): return sum(1<<int(i) for i in np.flatnonzero(a))
def horn(f):
    return sum((1 if s<2 else -1)*D[s,[i for i in range(7) if m>>i&1]].sum(axis=0)
               for s,m in enumerate(f))
H=np.array(list(map(horn,F)),dtype=np.int16)
x,y=np.array(V).T
hp=set()
for k in range(8):
    for v in (x,y,x+y): hp.add(tuple(np.minimum(0,v-k)))
for a,b in V:
    for s in (-1,1): hp.add(tuple(np.minimum(np.minimum(0,s*(x-a)),s*(b-y))))
el=[]
for h in sorted(hp):
    h=np.array(h,dtype=np.int16); z=R@h
    assert min(z)>=0
    if not any(z): continue
    a=D@h
    gaps=a[:,:-1]-a[:,1:]
    assert np.all((gaps==1)|(gaps==0))
    g=sum(bit(row)<<(6*j) for j,row in enumerate(gaps))
    el.append((g,h,z))
# Store distinct normalized hives at each displayed boundary. Translating
# by an affine function preserves all rhombi and the below-q mark.
group=defaultdict(dict)
for n in (1,2,3,4):
    for J in combinations(range(len(el)),n):
        g=0
        for i in J:
            if g&el[i][0]: break
            g|=el[i][0]
        else:
            h=sum(el[i][1] for i in J)
            z=sum(el[i][2] for i in J).tobytes()
            if z in group[g]: continue
            a=D@h
            lastmask=0
            for q in range(1,8):
                mark=int(a[1,0]-h[ix[q-1,1]]+h[ix[q,0]])
                assert mark>=0
                if mark: lastmask|=1<<(q-1)
            group[g][z]=(lastmask,h)
print("Rank-seven marked seed boundaries",len(group),"distinct hives",
      sum(map(len,group.values())),"Horn facets",len(F),flush=True)

# Gap masks are in physical (lambda,mu,nu) order, bit zero the FIRST gap.
cost=[sum(not(m&((1<<j)-(1<<i))) for i,j in combinations(range(8),2)) for m in range(128)]
cases=np.array([(l,m,n) for l in range(0,128,2) if cost[l]<=9
                for m in range(0,128,2) if cost[m]<=9 and cost[l]+cost[m]<=13
                for n in range(128) if cost[n]<=9 and cost[l]+cost[m]+cost[n]<=13],dtype=np.int32)
N=len(cases); allm=(1<<N)-1
def pack(v): return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
masks=cases[:,0]|(cases[:,1]<<7)|(cases[:,2]<<14)
P=[pack((masks>>i)&1) for i in range(21)]
swapindex={tuple(v):i for i,v in enumerate(cases.tolist())}
swap=np.array([swapindex[m,l,n] for l,m,n in cases.tolist()])
def reflect(w):
    a=np.unpackbits(np.frombuffer(w.to_bytes((N+7)//8,"little"),dtype=np.uint8),bitorder="little")[:N]
    return pack(a[swap])
@lru_cache(None)
def clear(g):
    if not g: return allm
    v=g&-g
    return clear(g^v)&~P[v.bit_length()-1]
@lru_cache(None)
def atleast(g,k):
    if k<=0: return allm
    if g.bit_count()<k: return 0
    v=g&-g
    return (P[v.bit_length()-1]&atleast(g^v,k-1))|atleast(g^v,k)
@lru_cache(None)
def comp(q,g):
    v=P[q-1]
    for s in range(3):
        for i in range(6):
            if not (g>>(6*s+i))&1: continue
            # A=lambda_tail+e_q. The predecessor gap can be zero even
            # when its old value is positive. No unknown magnitude is capped.
            if s==0 and i==q-2: return 0
            if s==0 and i==q-1: continue
            v &= P[7*s+i+1]
    return v

# Every rank-seven chart slack is slack(lift)-1+[q in I].
# Strengthen the lifted margins using other actual Horn inequalities.
# At f_top=1, the rank-r slack is r plus a known 21-gap linear form.
# Thus even DIFFERENT-RANK comparisons can certify a target lower bound.
def form(f):
    return [(-1 if s<2 else 1)*(m>>i).bit_count()
            for s,m in enumerate(f) for i in range(1,8)]
forms=np.array(list(map(form,E)),dtype=np.int8)
base=mar[lift]-1
membership=np.array([[(i>>(q-1))&1 for i,j,k in F] for q in range(1,8)],dtype=np.int8)
@lru_cache(None)
def improve(j,d):
    # Return masks certified to have slack(j)>=mar[j]+d.
    if d<=0: return allm
    diff=forms[j]-forms
    const=mar+rk[j]-rk-mar[j]
    # Only use sparse sufficient implications. Dropping others cannot
    # produce a false exclusion. Known absent first input gaps are free.
    diff[:,[0,7]]=0
    ix2=np.flatnonzero((np.count_nonzero(diff,axis=1)<=5)&
                       (np.maximum(diff,0).sum(axis=1)+const>=d))
    gains=set()
    for i in ix2:
        v=diff[i]; k=int(d-const[i])
        if k<=0: gains.add((bit(v<0),0,0)); continue
        if not np.any(v>0): continue
        # Treat coefficients >1 as one here: conservative lower bound.
        pos=bit(v>0)
        if pos.bit_count()>=k: gains.add((bit(v<0),pos,k))
    w=0
    for neg,pos,k in sorted(gains,key=lambda a:(a[0].bit_count(),a[2])):
        w |= clear(neg)&atleast(pos,k)
        if w==allm: break
    return w

levels=[[0]*5 for _ in range(7)]
proof=hashlib.sha256(); stats=Counter()
stages=sorted(group.items(),key=lambda z:(z[0].bit_count(),-len(z[1]),z[0]))
for g,ss in stages:
    if time.monotonic()-start>257: break
    stats["seed boundaries tried"]+=1
    marks=Counter(m for m,h in ss.values())
    sal=H@next(iter(ss.values()))[1]
    assert sal.min()>=0
    for q in range(2,7):
        k=min(4,sum(v for mask,v in marks.items() if mask>>(q-1)&1))
        if not k: continue
        w=comp(q,g)&~levels[q-1][k]
        if not w: continue
        deficits=sal-base-membership[q-1]
        ids=np.flatnonzero(deficits>0)
        for i in sorted(ids,key=lambda u:(-int(deficits[u]),u)):
            w &= improve(int(lift[i]),int(deficits[i]))
            if not w: break
        if not w: continue
        # An integral rank-seven remainder exists by saturation. Adding
        # that same remainder to k displayed marked hives keeps all marks
        # and produces distinct tableaux after reinserting the last 1.
        for t in range(1,k+1): levels[q-1][t]|=w
        proof.update(bytes((q,k))+g.to_bytes(3,"little"))
        proof.update(w.to_bytes((N+7)//8,"little"))
        stats["nonempty new marked projections"]+=1
A=[allm,0,0,0,0]
for row in levels:
    old=A[:]
    for k in range(1,5):
        for j in range(1,k+1): A[k]|=row[j]&old[k-j]
for k in range(1,5): A[k]|=reflect(A[k])
unord=pack(cases[:,0]<=cases[:,1])
print("Double-flat supports:",N,"ordered,",unord.bit_count(),"unordered; no size cutoff.")
print("Per-q number of ordered supports certified at thresholds 1..4:",
      {q:[x.bit_count() for x in levels[q-1][1:]] for q in range(2,7)})
print("Distinct-class convolution plus input exchange, unordered histogram:",
      [(unord&A[k]&~(A[k+1] if k<4 else 0)).bit_count() for k in range(5)])
v=unord&A[4]
if v:
    j=(v&-v).bit_length()-1
    print("Example four-hive support, positive-gap masks in physical order:",cases[j].tolist())
print("Statistics:",dict(stats),"unprocessed seeds",len(stages)-stats["seed boundaries tried"],
      "cached strengthened facet tests",improve.cache_info().currsize,
      "certificate replay SHA256",proof.hexdigest(),"seconds",round(time.monotonic()-start,1))
```
