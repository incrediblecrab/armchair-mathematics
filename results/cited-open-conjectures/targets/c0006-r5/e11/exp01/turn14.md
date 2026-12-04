```python
from itertools import combinations
from collections import Counter
from time import monotonic
from math import comb
from pathlib import Path
import tempfile, hashlib, gzip
from pysat.solvers import Glucose4, Minisat22

# q4=37: label vertices by path ownership, not by position. Branch only
# on comparisons between labels; this keeps every matched path edge fixed
# across all interleavings. Start with the 21 surviving named profiles.
start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-named-",dir="."))
remaining=[tuple(map(int,s)) for s in
           "266766 267666 356766 357666 365766 366657 366666 366675 "
           "366756 366765 367566 367656 367665 555675 555765 556755 "
           "557655 565575 567555 575565 576555".split()]
assert len(remaining)==21 and all(sum(p)==33 for p in remaining)
def le(a,b): return all(x<=y for x,y in zip(a,b))

def make(shape):
    n=6+sum(shape); V=range(n); q=range(6)
    one=1; zero=-1; top=1; C=[[one]]
    def var():
        nonlocal top
        top+=1
        return top
    def add(*cl):
        if one in cl: return
        xs=set(cl); xs.discard(zero)
        if any(-x in xs for x in xs): return
        C.append(sorted(xs,key=lambda v:(abs(v),v)))
    def conj(x,y):
        if x==zero or y==zero or x==-y: return zero
        if x==one or x==y: return y
        if y==one: return x
        u=var()
        add(-u,x); add(-u,y); add(-x,-y,u)
        return u
    chains=[]; t=6; D=[[False]*n for _ in V]
    for i in range(5): D[i][i+1]=True
    for i,b in enumerate(shape):
        ch=list(range(t,t+b))+[i]; t+=b
        chains.append(ch)
        for u,v in zip(ch,ch[1:]): D[u][v]=True
        for u in ch[:-1]: D[u][3]=True
    for k in V:
        for i in V:
            if D[i][k]:
                for j in V: D[i][j] |= D[k][j]
    lt=[[zero]*n for _ in V]
    for i,j in combinations(V,2):
        u=one if D[i][j] else zero if D[j][i] else var()
        lt[i][j]=u; lt[j][i]=-u
    for i,j,k in combinations(V,3):
        add(-lt[i][j],-lt[j][k],lt[i][k])
        add(lt[i][j],lt[j][k],-lt[i][k])
    lengths={(u,v):d for ch in chains for d in range(1,len(ch))
             for u,v in zip(ch,ch[d:])}
    red=[[zero]*n for _ in V]; R={}; B={}
    for i,j in combinations(V,2):
        d=lengths.get((i,j),lengths.get((j,i)))
        e=(one if d==1 else zero if d==6 or j<6 else var())
        red[i][j]=red[j][i]=e
        if i<6: add(-e,lt[j][i])  # Q can receive red edges but cannot send them
        for u,v in ((i,j),(j,i)):
            if lt[u][v]==zero: continue
            x=conj(lt[u][v],e) if u>=6 else zero
            y=conj(lt[u][v],-e)
            if x!=zero: R[u,v]=x
            if y!=zero: B[u,v]=y
    # Short AP clauses obtained directly on Q+x and on five members of Q
    # plus two outsiders. Only comparisons not fixed by chains survive.
    outside=range(6,n)
    for x in outside:
        add(lt[0][x],red[x][5])
        add(lt[x][0],lt[1][x],red[x][4],red[x][5])
        add(lt[x][1],lt[2][x],red[x][3],red[x][4])
        add(lt[x][2],red[x][3])
    apidx=((0,6),(1,6),(1,5),(2,5),(2,4),(3,4))
    low=set()
    for x,y in combinations(outside,2):
        for u,v in ((x,y),(y,x)):
            if lt[u][v]==zero: continue
            for qs in combinations(q,5):
                for a,b in combinations(range(7),2):
                    it=iter(qs)
                    w=[u if k==a else v if k==b else next(it) for k in range(7)]
                    row=[-lt[i][j] for i,j in zip(w,w[1:])]
                    if one in row: continue
                    row.extend(red[w[i]][w[j]] for i,j in apidx)
                    if one in row: continue
                    key=frozenset(v for v in row if v!=zero)
                    if len(key)<=5 and not any(-v in key for v in key): low.add(key)
    C.extend(sorted(map(sorted,low)))

    # Red MC7: two directed three-edge paths and the closing edge.
    P={1:R}
    for d in (2,3):
        T=P[d]={}
        for i,j in lt_pairs:
            if i>=n or j>=n or lt[i][j]==zero: continue
            terms=[(P[d-1][i,h],R[h,j]) for h in V if (i,h) in P[d-1] and (h,j) in R]
            if not terms: continue
            if lengths.get((i,j))==d or (one,one) in terms:
                T[i,j]=one
            else:
                z=T[i,j]=var()
                for x,y in terms: add(-x,-y,z)
    for (i,j),e in R.items():
        for h in V:
            if (i,h) in P[3] and (h,j) in P[3]:
                add(-e,-P[3][i,h],-P[3][h,j])
    # Additional valid cycle clauses conditional only on the short parts
    # outside an already fixed four- or five-edge segment of a named path.
    for (i,j),d in lengths.items():
        if d not in (4,5): continue
        k=6-d
        for h in V:
            if (h,i) in P[k]: add(-P[k][h,i],-red[h][j])
            if (j,h) in P[k]: add(-P[k][j,h],-red[i][h])
        if k==2:
            for h in V:
                if (h,i) not in R: continue
                for t in V:
                    if (j,t) in R: add(-R[h,i],-R[j,t],-red[h][t])

    # Exact blue zigzags on named vertices. From outer i<j, the next
    # vertex h must be strictly interior. The inner state supplies one
    # of the strict comparisons, so only the other comparison is needed.
    Z=B
    for s in range(3,8):
        T={}
        for (i,j),blue in B.items():
            terms=[]
            for h in V:
                if h==i or h==j: continue
                if s%2: z=Z.get((h,j),zero); t=lt[i][h]
                else: z=Z.get((i,h),zero); t=lt[h][j]
                if z!=zero and t!=zero: terms.append((t,z))
            if not terms: continue
            v=zero if s==7 else var()
            T[i,j]=v
            for t,z in terms: add(-blue,-t,-z,v)
        Z=T
    return n,C,lt,red,chains,top

lt_pairs=[(i,j) for i in range(39) for j in range(39) if i!=j]
def checked(C,proof,tag,nv):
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
        data=(head+"".join(" ".join(map(str,cl+[0]))+"\n" for cl in ls)).encode()
        with gzip.open(root/(tag+"."+ext+".gz"),"wb",compresslevel=1) as f: f.write(data)
        h.update(data)
    return len(rows),h.hexdigest()[:16]

def verify(n,lt,R,chains,model):
    yes=set(model)
    order=sorted(range(n),key=lambda j:sum(lt[i][j] in yes for i in range(n)))
    assert all(lt[i][j] in yes for i,j in combinations(order,2))
    loc={u:i for i,u in enumerate(order)}
    q=[loc[u] for u in range(6)]
    assert q==sorted(q) and q[3:]==[n-3,n-2,n-1]
    red={(i,j) for i,j in combinations(range(n),2) if R[order[i]][order[j]] in yes}
    assert all(i not in q for i,j in red)
    for ch in chains:
        assert all((loc[i],loc[j]) in red for i,j in zip(ch,ch[1:]))
    mc=ap=0
    for a,b,c,d,e,f,g in combinations(range(n),7):
        mc+=((a,b) in red and (b,c) in red and (c,d) in red and (d,e) in red
             and (e,f) in red and (f,g) in red and (a,g) in red)
        ap+=not ((a,g) in red or (b,g) in red or (b,f) in red or (c,f) in red
                 or (c,e) in red or (d,e) in red)
    assert (mc,ap)==(0,0)
    if n==39:
        print("COUNTEREXAMPLE Q",[i+1 for i in q],"red",sorted((i+1,j+1) for i,j in red),
              "seven-subsets",comb(n,7),"counts",mc,ap,flush=True)
        raise SystemExit

U={}; S=[]; tried={}; stats=Counter()
for k,budget,deadline in [(3,60000,112),(3,180000,207),(4,55000,255)]:
    while remaining and monotonic()-start<deadline:
        pool={tuple(p[i] if i in ids else 0 for i in range(6))
              for p in remaining for ids in combinations(range(6),k)}
        pool=[x for x in pool if tried.get(x,0)<budget and not any(le(x,s) for s in S)]
        if not pool: break
        shape=max(pool,key=lambda x:(sum(le(x,p) for p in remaining),sum(x),x))
        n,C,lt,R,chains,nv=make(shape)
        with Glucose4(bootstrap_with=C,with_proof=True) as sol:
            sol.conf_budget(budget); ans=sol.solve_limited()
            if ans is False:
                U[shape]=checked(C,sol.get_proof(),"".join(map(str,shape)),nv)
                remaining=[p for p in remaining if not le(shape,p)]
                print("RUP",shape,U[shape],"still live",len(remaining),flush=True)
            elif ans is True:
                verify(n,lt,R,chains,sol.get_model()); S.append(shape)
        tried[shape]=budget; stats[str(ans)]+=1
    print("stage",k,budget,"live",len(remaining),"status",dict(stats),
          "elapsed",round(monotonic()-start,1),flush=True)
print("q4=37 unresolved named profiles",remaining,"new proof manifest",U,flush=True)
```
