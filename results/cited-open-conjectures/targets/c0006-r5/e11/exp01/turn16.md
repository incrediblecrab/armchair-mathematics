```python
from itertools import combinations
from collections import Counter
from math import comb
from time import monotonic
from pathlib import Path
import tempfile, hashlib, gzip
from pysat.solvers import Glucose4, Minisat22

# Choose one maximum matching canonically: minimize the sum of arc spans,
# then maximize the sum of squared spans. Both optimality tests below
# transfer to induced subinstances; no assumption on a red path being
# consecutive, or on the order of its omitted vertex, is made.
start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-canonical-",dir="."))
def make(shape,flags):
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
    for ch,dh,f,g in zip(paths,paths[1:],flags,flags[1:]):
        if len(ch)==len(dh) and f==g: D[ch[0]][dh[0]]=True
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
    Q=[-1]*n; L=[-1]*n; H=[-1]*n
    for ch in paths:
        if len(ch)==1: Q[ch[0]]=1; continue
        xs=[var() for _ in ch]; add(*xs)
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
    M=[(u,v) for (u,v),d in seg.items() if d==1]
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

    # Crossing arcs i->j and u->v, i<u and j<v, cannot both be
    # exchangeable. The squared-span gain on swapping is 2(u-i)(v-j).
    for (i,j),(u,v) in combinations(M,2):
        x=R.get((i,v),-1); y=R.get((u,j),-1)
        add(-lt[i][u],-lt[j][v],-x,-y)
        add(-lt[u][i],-lt[v][j],-x,-y)

    # Reachable free right copies: starting at a genuinely unmatched
    # right copy s, any matched i->j with a red i->s can free j. A chain
    # of such exchanges changes total span by exactly pos(s)-pos(j).
    # Dually, from a free left copy s, freeing i changes it by pos(i)-pos(s).
    # flag 2: both endpoints are original; flag 1: at least one is.
    ends=[]
    for ch,f in zip(paths,flags):
        if not f: continue
        left=right=1
        if f==1: left=var(); right=-left
        ends.extend([(ch[0],left,False),(ch[-1],right,True)])
    for s,enabled,src in ends:
        reachable={s:enabled}
        for i,j in M:
            h=i if src else j
            assert h!=s
            w=reachable[h]=var()
            add(-w,lt[s][h] if src else lt[h][s])
        for h,x in reachable.items():
            for i,j in M:
                dest=i if src else j
                if dest==h: continue
                e=R.get((h,j) if src else (i,h),-1)
                add(-x,-e,reachable[dest])
            for t,on,other in ends:
                if other==src: continue
                # A red arc between these two free copies would augment M.
                e=R.get((h,t) if src else (t,h),-1)
                add(-x,-on,-e)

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

def cert(C,proof,tag,nv):
    rows=[]
    with Minisat22(bootstrap_with=C) as ck:
        for line in list(proof)+["0"]:
            if not line or line.startswith("d"): continue
            cl=list(map(int,line.split())); assert cl.pop()==0
            assert not ck.propagate(assumptions=[-x for x in cl])[0],(tag,len(rows))
            rows.append(cl)
            if not cl: break
            ck.add_clause(cl)
    assert rows[-1]==[]
    h=hashlib.sha256()
    for ext,ls,head in [("cnf",C,f"p cnf {nv} {len(C)}\n"),("rup",rows,"")]:
        raw=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(tag+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(raw)
        h.update(raw)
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
    E=list(combinations(range(n),2))
    P={ij:int(ij in red) for ij in E}; A=B={ij:int(ij not in red) for ij in E}
    for _ in range(5):
        P={(i,j):sum(P[i,h] for h in range(i+1,j) if (h,j) in red) for i,j in E}
        A,B=({(i,j):sum(B[h,j] for h in range(i+1,j)) if (i,j) not in red else 0 for i,j in E},
             {(i,j):sum(A[i,h] for h in range(i+1,j)) if (i,j) not in red else 0 for i,j in E})
    assert sum(P[ij] for ij in red)==sum(A.values())==0
    if n==39:
        mc=ap=0
        for a,b,c,d,e,f,g in combinations(range(n),7):
            mc+=all(ij in red for ij in [(a,b),(b,c),(c,d),(d,e),(e,f),(f,g),(a,g)])
            ap+=all(ij not in red for ij in [(a,g),(b,g),(b,f),(c,f),(c,e),(d,e)])
        assert (mc,ap)==(0,0)
        print("COUNTEREXAMPLE Q",[i+1 for i in q],"RED",sorted((i+1,j+1) for i,j in red),
              "subsets",comb(n,7),"counts",mc,ap,flush=True)
        raise SystemExit

def parts(total,k,cap):
    if not k:
        if not total: yield ()
        return
    for t in range((total+k-1)//k,min(cap,total-k+1)+1):
        for v in parts(total-t,k-1,t): yield (t,)+v

old=[(11,7),(10,9),(9,9,6),(10,7,7),(10,8,6),(11,6,6)]
live=[p for p in parts(39,6,11) if not any(all(a<=b for a,b in zip(u,p)) for u in old)]
assert len(live)==53
def applies(test,p):
    shape,flags=test
    # Try all assignments, not just sorted componentwise matching.
    # A trimmed m-vertex segment containing its Q can retain an original
    # endpoint whenever the entire path has length <=2m.
    masks={0}
    for t,f in zip(shape,flags):
        nxt=set()
        for i,m in enumerate(p):
            if m<t or (f==2 and m!=t) or (f==1 and m>2*t): continue
            bit=1<<i
            nxt.update(mask|bit for mask in masks if not(mask&bit))
        masks=nxt
        if not masks: return False
    return True

from functools import lru_cache
applies=lru_cache(None)(applies)
def normalized(lens,fs):
    z=sorted(zip(lens,fs),reverse=True)
    z+= [(1,0)]*(6-len(z))
    return tuple(x for x,f in z),tuple(f for x,f in z)

tried={}; proved={}; sat=set(); stats=Counter()
def attempt(test,budget):
    global live
    shape,flags=test
    n,C,lt,R,Q,paths,nv=make(shape,flags)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget); ans=sol.solve_limited()
        if ans is False:
            tag="_".join(f"{t}f{f}" for t,f in zip(shape,flags))
            proved[test]=cert(C,sol.get_proof(),tag,nv)
            live=[p for p in live if not applies(test,p)]
            print("RUP",test,proved[test],"profiles left",len(live),flush=True)
        elif ans is True:
            verify(n,lt,R,Q,paths,sol.get_model()); sat.add(test)
    tried[test]=budget; stats[str(ans)]+=1

for k,budget,span,limit in [(2,15000,24,55),(3,22000,84,95),(3,85000,175,65),
                            (4,38000,224,45),(5,30000,248,14),(6,40000,261,8)]:
    pool=set()
    for p in live:
        for ids in combinations(range(6),k):
            v=tuple(p[i] for i in ids)
            if min(v)<2: continue
            if k<=4:
                for fs in [(1,)*k,(2,)*k]+[tuple(2 if i==j else 1 for i in range(k)) for j in range(k)]:
                    pool.add(normalized(v,fs))
                if k<=3:
                    for j in range(k):
                        if v[j]>3:
                            w=v[:j]+(v[j]-1,)+v[j+1:]
                            pool.add(normalized(w,(1,)*k))
            else: pool.add(normalized(v,(2,)*k))
    for _ in range(limit):
        if not live or monotonic()-start>span: break
        choices=[]
        for t in pool:
            if tried.get(t,0)>=budget or t in sat: continue
            shape,flags=t
            if any(s==shape and all(f<=g for f,g in zip(flags,gs)) for s,gs in sat): continue
            count=sum(applies(t,p) for p in live)
            if count:
                score=count*(1+.11*flags.count(2))/(1+.1*abs(sum(shape[:k])-7*k))
                choices.append((score,count,sum(flags),t))
        if not choices: break
        attempt(max(choices)[-1],budget)
    print("stage",k,budget,"live",len(live),"stats",dict(stats),
          "elapsed",round(monotonic()-start,1),flush=True)
print("remaining canonical profiles",live,"checked manifest",list(proved.items()),flush=True)
```
