```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from math import comb
from pathlib import Path
import tempfile, gzip, hashlib
from pysat.solvers import Glucose4, Minisat22

# q4=4: reverse the order. The 33 successor vertices become six
# predecessor arms ending at the six Q vertices. Keep the arm lengths
# sorted but let the solver assign their owners arbitrary Q ranks.
start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-c4-",dir="."))
def make(shape):
    n=6+sum(shape); V=range(n); qs=range(6); out=range(6,n)
    C=[[1]]; top=1
    def var():
        nonlocal top
        top+=1
        return top
    def add(*xs):
        if 1 in xs: return
        c=set(xs); c.discard(-1)
        if not any(-x in c for x in c): C.append(sorted(c))
    def one(xs):
        add(*xs)
        for x,y in combinations(xs,2): add(-x,-y)
    def both(x,y):
        if x==-1 or y==-1 or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        u=var(); add(-u,x); add(-u,y); add(-x,-y,u)
        return u
    chains=[]; t=6; D=[[False]*n for _ in V]
    for q,b in enumerate(shape):
        ch=list(range(t,t+b))+[q]; t+=b; chains.append(ch)
        for i,j in zip(ch,ch[1:]): D[i][j]=True
        if q and shape[q-1]==b: D[q-1][q]=True
    for k in V:
        for i in V:
            if D[i][k]:
                for j in V: D[i][j] |= D[k][j]
    lt=[[-1]*n for _ in V]
    for i,j in combinations(V,2):
        v=1 if D[i][j] else -1 if D[j][i] else var()
        lt[i][j]=v; lt[j][i]=-v
    for i,j,k in combinations(V,3):
        add(-lt[i][j],-lt[j][k],lt[i][k])
        add(lt[i][j],lt[j][k],-lt[i][k])
    seg={(u,v):d for ch in chains for d in range(1,len(ch)) for u,v in zip(ch,ch[d:])}
    red=[[-1]*n for _ in V]; R={}; B={}
    for i,j in combinations(V,2):
        d=seg.get((i,j),seg.get((j,i)))
        e=1 if d==1 else -1 if d==6 or j<6 else var()
        red[i][j]=red[j][i]=e
        if i<6: add(-e,lt[j][i])
        for u,v in ((i,j),(j,i)):
            if lt[u][v]==-1: continue
            x=both(e,lt[u][v]) if u>=6 else -1
            if x!=-1: R[u,v]=x
            y=both(-e,lt[u][v])
            if y!=-1: B[v,u]=y  # B is in ORIGINAL order

    # Channel sorted Q ranks into comparisons and colours. The same
    # paper AP7 also supplies short clauses on Q+x and five Q plus x,y.
    rank=[[var() for q in qs] for k in qs]
    for row in rank: one(row)
    for q in qs: one([row[q] for row in rank])
    for k in range(5):
        for i in qs:
            for j in qs: add(-rank[k][i],-rank[k+1][j],lt[i][j])
    before={}; qr={}
    for x in out:
        for k in qs:
            a=before[k,x]=var() if k<2 else -1  # every outsider precedes the third Q
            z=qr[k,x]=var()
            for u in qs:
                s=rank[k][u]; h=lt[u][x]; e=red[u][x]
                add(-s,-a,h); add(-s,a,-h)
                add(-s,-z,e); add(-s,z,-e)
        add(before[0,x],qr[5,x],qr[4,x])
        add(-before[0,x],before[1,x],qr[4,x],qr[3,x])
        add(-before[1,x],qr[3,x],qr[2,x])

    # In reversed order the seven ranks are traversed 7,1,6,2,5,3,4.
    ap=((6,0),(0,5),(5,1),(1,4),(4,2),(2,3))
    def ahead(i,j):
        if i<6 and j<6: return 1 if i<j else -1
        if i<6: return before[i,j]
        if j<6: return -before[j,i]
        return lt[i][j]
    def colour(i,j):
        if i<6 and j<6: return -1
        if min(i,j)<6: return qr[min(i,j),max(i,j)]
        return red[i][j]
    low=set()
    for x,y in combinations(out,2):
        for u,v in ((x,y),(y,x)):
            if lt[u][v]==-1: continue
            for five in combinations(qs,5):
                for a,b in combinations(range(7),2):
                    it=iter(five)
                    w=[u if k==a else v if k==b else next(it) for k in range(7)]
                    row=[-ahead(i,j) for i,j in zip(w,w[1:])]
                    if 1 in row: continue
                    row.extend(colour(w[i],w[j]) for i,j in ap)
                    if 1 in row: continue
                    cl=frozenset(l for l in row if l!=-1)
                    if len(cl)<=6 and not any(-l in cl for l in cl): low.add(cl)
    C.extend(sorted(map(sorted,low)))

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
                if len(terms)==1: T[i,j]=both(*next(iter(terms))); continue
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
                if s%2: z=Z.get((h,j),-1); t=lt[h][i]
                else: z=Z.get((i,h),-1); t=lt[j][h]
                if z!=-1 and t!=-1: terms.add((t,z))
            if not terms: continue
            v=-1 if s==7 else var()
            T[i,j]=v
            for t,z in sorted(terms): add(-e,-t,-z,v)
        Z=T
    return n,C,lt,red,chains,top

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
        raw=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(name+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(raw)
        h.update(raw)
    return len(rows),h.hexdigest()[:20]

def verify(n,lt,R,chains,model):
    yes=set(model)
    rev=sorted(range(n),key=lambda j:sum(lt[i][j] in yes for i in range(n)))
    assert all(lt[i][j] in yes for i,j in combinations(rev,2))
    order=rev[::-1]; loc={u:i for i,u in enumerate(order)}
    q=sorted(loc[u] for u in range(6))
    red={(i,j) for i,j in combinations(range(n),2) if R[order[i]][order[j]] in yes}
    assert q[:4]==[0,1,2,3] and all(j not in q for i,j in red)
    for ch in chains:
        assert all((loc[j],loc[i]) in red for i,j in zip(ch,ch[1:]))
    E=[bytearray(n) for _ in range(n)]
    for i,j in red: E[i][j]=1
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(range(n),7):
        mc+=bool(E[a][b] and E[b][c] and E[c][d] and E[d][e] and E[e][f] and E[f][g] and E[a][g])
        ap+=not(E[a][g] or E[b][g] or E[b][f] or E[c][f] or E[c][e] or E[d][e])
    assert (mc,ap)==(0,0)
    if n==39:
        print("COUNTEREXAMPLE Q",[i+1 for i in q],"red",sorted((i+1,j+1) for i,j in red),
              "seven-subsets",comb(n,7),"counts",mc,ap,flush=True)
        raise SystemExit

def parts(total,k,cap):
    if not k:
        if not total: yield ()
        return
    for t in range((total+k-1)//k,min(cap,total)+1):
        for v in parts(total-t,k-1,t): yield (t,)+v

def le(x,y): return all(a<=b for a,b in zip(x,y))
def pad(x): return tuple(sorted(x,reverse=True))+(0,)*(6-len(x))
U={}; S=[]; tried={}; stats=Counter()
def test(x,budget):
    n,C,lt,R,chains,nv=make(x)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget); ans=sol.solve_limited()
        if ans is False:
            U[x]=cert(C,sol.get_proof(),x,nv)
            print("RUP",x,U[x],flush=True)
        elif ans is True:
            verify(n,lt,R,chains,sol.get_model()); S.append(x)
    tried[x]=budget; stats[str(ans)]+=1
    return ans

test(pad((9,)),30000)
assert pad((9,)) in U
profiles=list(parts(33,6,8))
def live(): return [p for p in profiles if not any(le(u,p) for u in U)]
for k,budget,deadline in [(2,40000,35),(3,35000,135),(3,140000,205),
                          (4,55000,235),(5,35000,250),(6,40000,263)]:
    while monotonic()-start<deadline and live():
        ps=live()
        # Weakening the last few arms encourages reusable trim certificates.
        pool=set()
        for p in ps:
            for ids in combinations(range(6),k):
                v=tuple(p[i] for i in ids)
                if not min(v): continue
                pool.add(pad(v))
                if k<=4:
                    for j in range(k):
                        if v[j]>2: pool.add(pad(v[:j]+(v[j]-1,)+v[j+1:]))
        pool=[x for x in pool if tried.get(x,0)<budget and not any(le(x,s) for s in S)]
        if not pool: break
        aim={2:14,3:18,4:23,5:28,6:33}[k]
        x=max(pool,key=lambda x:(sum(le(x,p) for p in ps)/(1+.23*abs(sum(x)-aim)),sum(x),x))
        test(x,budget)
    print("stage",k,budget,"live",len(live()),"/",len(profiles),"results",dict(stats),
          "elapsed",round(monotonic()-start,1),flush=True)
    if not live(): break
print("q4=4 unresolved profiles",live(),"minimal checked successor obstructions",
      [(u,c) for u,c in U.items() if not any(v!=u and le(v,u) for v in U)],flush=True)
```
