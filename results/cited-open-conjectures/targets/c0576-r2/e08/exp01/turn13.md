```python
from itertools import combinations as cb, permutations, product
from collections import Counter, defaultdict
from time import monotonic
import numpy as np

E=255
def sub(x,y): return x&y==x
def mask(xs): return sum(1<<(i-1) for i in xs)
def lab(x): return ''.join(str(i+1) for i in range(8) if x>>i&1)
fano={mask((i,j,i^j)) for i,j in cb(range(1,8),2)}
rk=[s.bit_count()-3+(2 if (E^s) in fano else min(3,(E^s).bit_count())) for s in range(256)]
cl=[s|sum(1<<j for j in range(8) if not s>>j&1 and rk[s|1<<j]==rk[s]) for s in range(256)]
F=[s for s in range(256) if cl[s]==s]
L,R,H=([s for s in F if rk[s]==k] for k in (2,3,4))
grp=[]
for u,v,w in permutations(range(1,8),3):
    if w==u^v: continue
    p=[(u if i&1 else 0)^(v if i&2 else 0)^(w if i&4 else 0) for i in range(1,8)]+[8]
    grp.append([mask(p[j] for j in range(8) if s>>j&1) for s in range(256)])
left={t for t in cb(R,3) if all(rk[x|y]==5 for x,y in cb(t,2))}
reps=[]
while left:
    t=min(left); left-={tuple(sorted(g[x] for x in t)) for g in grp}
    an=[]
    for A in F:
        X=tuple(A&x for x in t); G=tuple(cl[A|x] for x in t)
        if max(map(rk.__getitem__,X))<=2 and all(g&h==A for g,h in cb(G,2)): an.append((A,X,G))
    if all(min(map(rk.__getitem__,X))==2 for A,X,G in an): reps.append((t,*an[0]))
xx,yy,ii,jj=np.array([(x,y,x&y,cl[x|y]) for x,y in cb(F,2) if not sub(x,y) and not sub(y,x)]).T
cx,cy=np.array([(x,y) for x in F for y in F if rk[y]==rk[x]+1 and sub(x,y)]).T
at=[(p,b,[s for s in F if sub(p,s) and sub(s,b) and rk[s]==rk[p]+1])
    for p in F for b in F if sub(p,b) and rk[b]>=rk[p]+2]
ap=np.array([p for p,b,ss in at]); ab=np.array([b for p,b,ss in at]); k=np.array([len(ss)-1 for p,b,ss in at])
ss=np.array(sum((s for _,__,s in at),[])); off=np.r_[0,np.cumsum(k[:-1]+1)]
basehi=np.array([0 if rk[s]<=1 or cl[s]!=s else 8 if s==E else 6 for s in range(256)])
def box(fixed,base=None):
    if base is None: lo=np.zeros(256,dtype=int); hi=basehi.copy()
    else: lo,hi=(a.copy() for a in base)
    for s,c in fixed.items():
        if not lo[s]<=c<=hi[s]: return
        lo[s]=hi[s]=c
    while True:
        before=(hi-lo).sum()
        # Copying the operand vectors makes each pass a simultaneous valid tightening.
        total=lo[xx]+lo[yy]
        np.maximum.at(lo,jj,total-hi[ii]); np.maximum.at(lo,ii,total-hi[jj])
        total=hi[ii]+hi[jj]
        np.minimum.at(hi,xx,total-lo[yy]); np.minimum.at(hi,yy,total-lo[xx])
        np.minimum.at(hi,cx,hi[cy]); np.maximum.at(lo,cy,lo[cx])
        v=np.add.reduceat(lo[ss],off)
        np.maximum.at(lo,ap,(v-hi[ab]+k-1)//k); np.maximum.at(lo,ab,v-k*hi[ap])
        np.minimum.at(hi,ss,lo[ss]+np.repeat(hi[ab]+k*hi[ap]-v,k+1))
        if (hi<lo).any(): return
        if before==(hi-lo).sum(): return lo,hi

def branches():
    for idx,(t,A,X,G) in enumerate(reps):
        stab=[g for g in grp if {g[r] for r in t}==set(t)]
        for vs in ((3,3,3),*sorted(set(permutations((3,3,4))))):
            val=dict(zip(t,vs))
            if vs!=min(tuple(val[g[x]] for x in t) for g in stab): continue
            stab1=[g for g in stab if all(val[g[x]]==val[x] for x in t)]
            e=sum(vs)-8
            for x in product(*(range(e,c+1) for c in vs)):
                for a in range(max(u+v for u,v in cb(x,2)),min(6,sum(x)-e)+1):
                    for gg in product(*(range(a+c-d,7) for c,d in zip(vs,x))):
                        if sum(gg)>8+2*a: continue
                        ds=dict([(E,8),(A,a),*zip(t,vs),*zip(X,x),*zip(G,gg)])
                        key=tuple(ds[s] for s in (*X,*G))
                        if key!=min(tuple(ds[g[s]] for s in (*X,*G)) for g in stab1): continue
                        stab2=[g for g in stab1 if all(ds[g[s]]==ds[s] for s in (*X,*G))]
                        base=box(ds)
                        if base is None: continue
                        possible={T for T in H if base[1][T]>=6}
                        # A forced 6 is already a complete choice of marked T for this box.
                        must=sorted(T for T in possible if base[0][T]==6)
                        if must: possible={must[0]}
                        while possible:
                            T=min(possible); possible-={g[T] for g in stab2}
                            dom=box({T:6},base)
                            if dom is not None: yield idx,vs,ds,T,dom

stats=defaultdict(Counter); maxima=defaultdict(Counter); patterns=defaultdict(set)
start=monotonic()
for idx,vs,ds,T,(lo,hi) in branches():
    v=tuple(sorted(vs)); st=stats[v]; st["boxes"]+=1
    inside=[s for s in L+R if sub(s,T)]
    alters=[s for s in L+R+H if not sub(s,T) and rk[s]==max(1,rk[s&T])+1
            and hi[s]-lo[s&T]>=2 and lo[s]-hi[s&T]<2]
    sizes=[int(hi[s]-lo[s]+1) for s in inside]
    key=(T.bit_count(),sum(w>1 for w in sizes),len(alters))
    patterns[v].add(key)
    mx=maxima[v]
    mx["free internal"]=max(mx["free internal"],key[1])
    mx["product internal domains"]=max(mx["product internal domains"],int(np.prod(sizes,dtype=object)))
    mx["potentially optional exterior corrections"]=max(mx["potentially optional exterior corrections"],len(alters))
    st["fixed internal"]+=int(key[1]==0)
    st["free heights total"]+=sum(lo[s]!=hi[s] for s in L+R+H)
    st["internal domain product total"]+=int(np.prod(sizes,dtype=object))
    if st["boxes"]<=2:
        print("sample box",idx,vs,lab(T),
              "internal domains",[(lab(s),int(lo[s]),int(hi[s])) for s in inside if hi[s]],
              "optional correction flats",[lab(s) for s in alters],flush=True)
for v in stats:
    print(v,dict(stats[v]),"maxima",dict(maxima[v]),"distinct complexity patterns",len(patterns[v]))
print("seconds",round(monotonic()-start,1))
```
