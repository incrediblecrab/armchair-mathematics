```python
from itertools import combinations
from collections import Counter
from time import monotonic
from math import comb
from pathlib import Path
import tempfile, hashlib, gzip
from pysat.solvers import Glucose4, Minisat22

# A trimmed path can retain its omitted vertex for ANY requested length
# up to its original length. Search hereditary obstructions jointly for
# all q4 splits, with the six anchor ranks and arm lengths left variable.
start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-freeowners-",dir="."))
def make(shape):
    n=sum(shape); V=range(n); top=1; C=[[1]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*cl):
        if 1 in cl: return
        xs=set(cl); xs.discard(-1)
        if not any(-x in xs for x in xs): C.append(sorted(xs))
    def both(x,y):
        if x==-1 or y==-1 or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        z=var(); add(-z,x); add(-z,y); add(-x,-y,z)
        return z
    paths=[]; t=0
    for m in shape: paths.append(list(range(t,t+m))); t+=m
    D=[[False]*n for _ in V]
    for ch in paths:
        for i,j in zip(ch,ch[1:]): D[i][j]=True
    for ch,dh in zip(paths,paths[1:]):
        if len(ch)==len(dh): D[ch[0]][dh[0]]=True
    for k in V:
        for i in V:
            if D[i][k]:
                for j in V: D[i][j] |= D[k][j]
    lt=[[-1]*n for _ in V]
    for i,j in combinations(V,2):
        u=1 if D[i][j] else -1 if D[j][i] else var()
        lt[i][j]=u; lt[j][i]=-u
    for i,j,k in combinations(V,3):
        add(-lt[i][j],-lt[j][k],lt[i][k])
        add(lt[i][j],lt[j][k],-lt[i][k])
    L=[-1]*n; H=[-1]*n; Q=[-1]*n
    for ch in paths:
        if len(ch)==1: Q[ch[0]]=1; continue
        xs=[var() for i in ch]
        add(*xs)
        for x,y in combinations(xs,2): add(-x,-y)
        for t,i in enumerate(ch):
            Q[i]=xs[t]
            for arr,ys in [(L,xs[t+1:]),(H,xs[:t])]:
                if not ys: continue
                if len(ys)==1: arr[i]=ys[0]; continue
                z=arr[i]=var(); add(-z,*ys)
                for y in ys: add(-y,z)
    for i in V:
        for j in V:
            if i!=j: add(-L[i],-H[j],lt[i][j])
    seg={(u,v):d for ch in paths for d in range(1,len(ch)) for u,v in zip(ch,ch[d:])}
    red=[[-1]*n for _ in V]; R={}; B={}
    for i,j in combinations(V,2):
        d=seg.get((i,j),0)
        e=1 if d==1 else -1 if d==6 or Q[i]==Q[j]==1 else var()
        red[i][j]=red[j][i]=e
        add(-e,-Q[i],-Q[j])
        for u,v in ((i,j),(j,i)):
            t=lt[u][v]
            if t==-1: continue
            add(-t,-e,L[u],H[v])
            x=both(e,t); y=both(-e,t)
            if x!=-1: R[u,v]=x
            if y!=-1: B[u,v]=y
    P={1:R}
    for d in (2,3):
        T=P[d]={}
        for i in V:
            for j in V:
                if lt[i][j]==-1: continue
                if seg.get((i,j))==d: T[i,j]=1; continue
                terms={(P[d-1][i,h],R[h,j]) for h in V if (i,h) in P[d-1] and (h,j) in R}
                if not terms: continue
                if (1,1) in terms: T[i,j]=1; continue
                if len(terms)==1:
                    T[i,j]=both(*next(iter(terms))); continue
                z=T[i,j]=var()
                for x,y in sorted(terms): add(-x,-y,z)
    for (i,j),e in R.items():
        for h in V:
            if (i,h) in P[3] and (h,j) in P[3]: add(-e,-P[3][i,h],-P[3][h,j])
    for (i,j),d in seg.items():
        if d not in (4,5): continue
        k=6-d
        for h in V:
            if (h,i) in P[k]: add(-P[k][h,i],-red[h][j])
            if (j,h) in P[k]: add(-P[k][j,h],-red[i][h])
        if k==2:
            for h in V:
                if (h,i) in R:
                    for t in V:
                        if (j,t) in R: add(-R[h,i],-R[j,t],-red[h][t])
    Z=B
    for s in range(3,8):
        T={}
        for (i,j),e in B.items():
            terms=set()
            for h in V:
                if h==i or h==j: continue
                if s%2: z=Z.get((h,j),-1); t=lt[i][h]
                else: z=Z.get((i,h),-1); t=lt[h][j]
                if z!=-1 and t!=-1: terms.add((t,z))
            if not terms: continue
            v=-1 if s==7 else var()
            T[i,j]=v
            for t,z in sorted(terms): add(-e,-t,-z,v)
        Z=T
    return n,C,lt,red,Q,paths,top

def cert(C,proof,shape,nv):
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            cl=list(map(int,line.split())); assert cl.pop()==0
            assert not ck.propagate(assumptions=[-x for x in cl])[0],(shape,len(rows))
            rows.append(cl)
            if not cl: break
            ck.add_clause(cl)
    assert rows[-1]==[]
    name="_".join(map(str,shape)); h=hashlib.sha256()
    for ext,ls,head in [("cnf",C,f"p cnf {nv} {len(C)}\n"),("rup",rows,"")]:
        data=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(name+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(data)
        h.update(data)
    return len(rows),h.hexdigest()[:20]

def verify(n,lt,R,Q,paths,model):
    yes=set(model)
    order=sorted(range(n),key=lambda j:sum(lt[i][j] in yes for i in range(n)))
    assert all(lt[i][j] in yes for i,j in combinations(order,2))
    loc={u:i for i,u in enumerate(order)}
    q=[i for i,u in enumerate(order) if Q[u] in yes]
    red={(i,j) for i,j in combinations(range(n),2) if R[order[i]][order[j]] in yes}
    assert len(q)==6 and all((i<q[3] and i not in q) or (j>q[3] and j not in q) for i,j in red)
    for ch in paths:
        assert sum(Q[u] in yes for u in ch)==1
        assert all((loc[i],loc[j]) in red for i,j in zip(ch,ch[1:]))
    r=[bytearray(n) for _ in range(n)]
    for i,j in red: r[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(range(n),7):
        mc+=bool(r[a][b] and r[b][c] and r[c][d] and r[d][e] and r[e][f] and r[f][g] and r[a][g])
        ap+=not(r[a][g] or r[b][g] or r[b][f] or r[c][f] or r[c][e] or r[d][e])
    assert (mc,ap)==(0,0)
    if n==39:
        print("COUNTEREXAMPLE Q",[i+1 for i in q],"RED",sorted((i+1,j+1) for i,j in red),
              "subsets",comb(n,7),"counts",mc,ap,flush=True)
        raise SystemExit

def profiles(total,k,cap):
    if k==0:
        if not total: yield ()
        return
    for t in range((total+k-1)//k,min(cap,total-k+1)+1):
        for v in profiles(total-t,k-1,t): yield (t,)+v

initial=list(profiles(39,6,11))
live=initial.copy(); U={}; S=[]; tried={}; stats=Counter()
def shape(v): return tuple(sorted(v,reverse=True))+(1,)*(6-len(v))
def le(x,y): return all(a<=b for a,b in zip(x,y))
def run(v,budget):
    global live
    x=shape(v)
    if any(le(u,x) for u in U): return "u"
    if any(le(x,s) for s in S): return "s"
    n,C,lt,R,Q,paths,nv=make(x)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget); ans=sol.solve_limited()
        if ans is False:
            U[x]=cert(C,sol.get_proof(),x,nv)
            live=[p for p in live if not le(x,p)]
            res="U"
        elif ans is True:
            verify(n,lt,R,Q,paths,sol.get_model()); S.append(x); res="S"
        else: res="?"
    tried[x]=budget; stats[res]+=1
    print("path lengths",x,"status",res,U.get(x,""),"live",len(live),"elapsed",round(monotonic()-start,1),flush=True)
    return res

print("six-path profiles with maximum <=11",len(initial),flush=True)
for v in [(12,),(11,8),(10,8),(9,9),(11,7),(10,7),(9,8),(8,8),
          (7,7,7),(8,7,7),(8,8,7),(9,7,7),(10,6,6),(7,7,6,6)]:
    if monotonic()-start>145: break
    run(v,24000)
for k,budget,deadline in [(2,85000,175),(3,45000,220),(4,36000,251)]:
    while live and monotonic()-start<deadline:
        opts={shape(p[:k]) for p in live}
        opts=[x for x in opts if tried.get(x,0)<budget and not any(le(x,s) for s in S)]
        if not opts: break
        x=max(opts,key=lambda x:(sum(le(x,p) for p in live)/(1+0.1*abs(sum(x[:k])-(7*k+2))),x))
        run(x,budget)
print("remaining full profiles",len(live),"of",len(initial),"stats",dict(stats),
      "checked shape frontier",[(u,v) for u,v in U.items() if not any(t!=u and le(t,u) for t in U)],
      "elapsed",round(monotonic()-start,1),flush=True)
```
