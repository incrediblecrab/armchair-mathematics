```python
from itertools import combinations, permutations
from time import monotonic
from math import comb
from pathlib import Path
import tempfile, gzip, hashlib
from pysat.solvers import Glucose4, Minisat22

# Use the fact that *every* six-path decomposition at q4=4 must have one
# of the two surviving profiles. Repartitioning two paths therefore gives
# constraints even on trimmed instances, where the original lengths are known.
start=monotonic()
root=Path(tempfile.mkdtemp(prefix="mc7-switch-",dir="."))
allowed={(6,6,6,5,5,5),(7,6,5,5,5,5)}
def make(full,keep,named):
    n=6+sum(keep); V=range(n); qs=range(6); out=range(6,n)
    C=[[1]]; nv=1
    def var():
        nonlocal nv
        nv+=1
        return nv
    def add(*ls):
        if 1 in ls: return
        c=set(ls); c.discard(-1)
        if not any(-l in c for l in c): C.append(sorted(c))
    def one(ls):
        add(*ls)
        for x,y in combinations(ls,2): add(-x,-y)
    def both(x,y):
        if x==-1 or y==-1 or x==-y: return -1
        if x==1 or x==y: return y
        if y==1: return x
        u=var(); add(-u,x); add(-u,y); add(-x,-y,u)
        return u
    t=6; paths=[]; D=[[False]*n for _ in V]
    for q,b in enumerate(keep):
        ch=[q]+list(range(t,t+b)); t+=b; paths.append(ch)
        for i,j in zip(ch,ch[1:]): D[i][j]=True
    if named:
        for i in range(5): D[i][i+1]=True
        for i in out: D[3][i]=True
    else:
        for i,j in combinations(qs,2):
            if (full[i],keep[i])==(full[j],keep[j]): D[i][j]=True
    for k in V:
        for i in V:
            if D[i][k]:
                for j in V: D[i][j]|=D[k][j]
    lt=[[-1]*n for _ in V]
    for i,j in combinations(V,2):
        u=1 if D[i][j] else -1 if D[j][i] else var()
        lt[i][j]=u; lt[j][i]=-u
    for i,j,k in combinations(V,3):
        add(-lt[i][j],-lt[j][k],lt[i][k])
        add(lt[i][j],lt[j][k],-lt[i][k])
    seg={(u,v):d for ch in paths for d in range(1,len(ch)) for u,v in zip(ch,ch[d:])}
    red=[[-1]*n for _ in V]; R={}; B={}
    for i,j in combinations(V,2):
        d=seg.get((i,j))
        e=1 if d==1 else -1 if d==6 or j<6 else var()
        red[i][j]=red[j][i]=e
        if i<6: add(-e,lt[i][j])
        for u,v in ((i,j),(j,i)):
            if lt[u][v]==-1: continue
            x=both(e,lt[u][v]) if v>=6 else -1
            if x!=-1: R[u,v]=x
            y=both(-e,lt[u][v])
            if y!=-1: B[u,v]=y

    if named:
        bef={(k,x):lt[k][x] for k in qs for x in out}
        qr={(k,x):red[k][x] for k in qs for x in out}
    else:
        rank=[[var() for q in qs] for k in qs]
        for row in rank: one(row)
        for q in qs: one([row[q] for row in rank])
        for k in range(5):
            for i in qs:
                for j in qs: add(-rank[k][i],-rank[k+1][j],lt[i][j])
        bef={}; qr={}
        for x in out:
            for k in qs:
                a=bef[k,x]=1 if k<4 else var()
                z=qr[k,x]=var()
                for q in qs:
                    s=rank[k][q]; h=lt[q][x]; e=red[q][x]
                    add(-s,-a,h); add(-s,a,-h)
                    add(-s,-z,e); add(-s,z,-e)
    for x in out:
        add(bef[4,x],qr[2,x],qr[3,x])
        add(-bef[4,x],bef[5,x],qr[1,x],qr[2,x])
        add(-bef[5,x],qr[0,x],qr[1,x])
    ap=((0,6),(1,6),(1,5),(2,5),(2,4),(3,4))
    def ahead(i,j):
        if i<6 and j<6: return 1 if i<j else -1
        if i<6: return bef[i,j]
        if j<6: return -bef[j,i]
        return lt[i][j]
    def colour(i,j):
        if max(i,j)<6: return -1
        if min(i,j)<6: return qr[min(i,j),max(i,j)]
        return red[i][j]
    short=set()
    for x,y in combinations(out,2):
        for u,v in ((x,y),(y,x)):
            if lt[u][v]==-1: continue
            for five in combinations(qs,5):
                for a,b in combinations(range(4,7),2):
                    # Also allow a new vertex at rank 4 (zero-based 3):
                    # handled below by the full DP, so omitted here safely.
                    it=iter(five)
                    w=[u if k==a else v if k==b else next(it) for k in range(7)]
                    ls=[-ahead(i,j) for i,j in zip(w,w[1:])]
                    if 1 in ls: continue
                    ls.extend(colour(w[i],w[j]) for i,j in ap)
                    if 1 in ls: continue
                    c=frozenset(l for l in ls if l!=-1)
                    if len(c)<=6 and not any(-l in c for l in c): short.add(c)
    C.extend(sorted(map(sorted,short)))

    # Choose the lexicographically largest (sorted profile, profile in
    # actual Q order), and then maximize squared arc spans. Exchange tests
    # compare original lengths, not lengths after the deletions.
    base=tuple(sorted(full,reverse=True))
    def exclude(A,B,delta,need):
        if not delta: return
        w=list(full); w[A]+=delta; w[B]-=delta; s=tuple(sorted(w,reverse=True))
        if s not in allowed or s>base: add(*[-x for x in need])
        elif s==base:
            more,less=(A,B) if delta>0 else (B,A)
            add(-lt[more][less],*[-x for x in need])
    def edge(u,v): return R.get((u,v),-1)
    def succ(A,i):
        if i==full[A]: return None
        return paths[A][i+1] if i<keep[A] else -2
    for A,Bb in combinations(qs,2):
        U,W=paths[A],paths[Bb]
        for i,u in enumerate(U):
            for j,w in enumerate(W):
                v,z=succ(A,i),succ(Bb,j)
                if v==-2 or z==-2: continue
                need=([edge(w,v)] if v is not None else [])+([edge(u,z)] if z is not None else [])
                delta=(full[Bb]-j)-(full[A]-i)
                exclude(A,Bb,delta,need)
                if delta==0 and v is not None and z is not None:
                    add(-lt[u][w],-lt[v][z],*[-x for x in need])
                    add(-lt[w][u],-lt[z][v],*[-x for x in need])
    for A,Bb in permutations(qs,2):
        U,W=paths[A],paths[Bb]
        for i,k in combinations(range(len(U)),2):
            v=succ(A,k)
            if v==-2: continue
            for j,w in enumerate(W):
                z=succ(Bb,j)
                if z==-2: continue
                need=[edge(w,U[i+1])]
                if v is not None: need.append(edge(U[i],v))
                if z is not None: need.append(edge(U[k],z))
                exclude(Bb,A,k-i,need)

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
                if s%2: z=Z.get((h,j),-1); t=lt[i][h]
                else: z=Z.get((i,h),-1); t=lt[h][j]
                if z!=-1 and t!=-1: terms.add((t,z))
            if not terms: continue
            v=-1 if s==7 else var()
            T[i,j]=v
            for t,z in sorted(terms): add(-e,-t,-z,v)
        Z=T
    return n,C,lt,red,paths,nv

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
    return len(rows),h.hexdigest()[:16]

def verify(n,lt,R,paths,model):
    yes=set(model)
    order=sorted(range(n),key=lambda j:sum(lt[i][j] in yes for i in range(n)))
    assert all(lt[i][j] in yes for i,j in combinations(order,2))
    loc={u:i for i,u in enumerate(order)}
    q=sorted(loc[u] for u in range(6))
    red={(i,j) for i,j in combinations(range(n),2) if R[order[i]][order[j]] in yes}
    assert q[:4]==[0,1,2,3] and all(j not in q for i,j in red)
    for ch in paths: assert all((loc[i],loc[j]) in red for i,j in zip(ch,ch[1:]))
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
        print("COUNTEREXAMPLE Q",[i+1 for i in q],"red",sorted((i+1,j+1) for i,j in red),
              "seven-subsets",comb(n,7),"counts",mc,ap,flush=True)
        raise SystemExit

proofs=[]
def test(full,keep,named,budget):
    n,C,lt,R,paths,nv=make(full,keep,named)
    with Glucose4(bootstrap_with=C,with_proof=True) as sol:
        sol.conf_budget(budget); ans=sol.solve_limited()
        if ans is False:
            tag=("n" if named else "f")+"".join(map(str,full))+"_"+"".join(map(str,keep))
            record=cert(C,sol.get_proof(),tag,nv)
            proofs.append((tag,record))
            print("RUP",tag,record,flush=True)
        elif ans is True: verify(n,lt,R,paths,sol.get_model())
    return ans

live={p:set(permutations(p)) for p in allowed}
for p in sorted(allowed):
    for k,budget in [(2,8000),(3,14000),(4,16000),(5,18000),(6,24000)]:
        choices=sorted({tuple(sorted((p[i] for i in ids),reverse=True)) for ids in combinations(range(6),k)},reverse=True)
        for lens in choices:
            rem=list(lens); keep=[]
            for b in p:
                if b in rem: keep.append(b); rem.remove(b)
                else: keep.append(0)
            ans=test(p,tuple(keep),False,budget)
            print("unranked",p,lens,ans,"elapsed",round(monotonic()-start,1),flush=True)
            if ans is False: live[p].clear(); break
        if not live[p] or monotonic()-start>115: break
    if monotonic()-start>115: break

# Named subinstances depend on a deleted path length only through the
# exchange tests. Reuse an UNSAT when every new conditional exchange is
# still forbidden; easiest is to keep the actual full profile unchanged.
for p in sorted(allowed):
    for full in sorted(live[p]):
        if monotonic()-start>255: break
        ids=sorted(range(6),key=lambda i:(-full[i],i))
        groups=[ids[:3],ids[:4],ids[:5],list(range(6))]
        for grp,budget in zip(groups,[6000,10000,16000,24000]):
            keep=tuple(b if i in grp else 0 for i,b in enumerate(full))
            if test(full,keep,True,budget) is False:
                live[p].discard(full); break
            if monotonic()-start>255: break
    print("base",p,"remaining ranked profiles",len(live[p]),flush=True)
print("q4=4 still possible",[(p,sorted(v)) for p,v in live.items() if v],
      "checked",len(proofs),"elapsed",round(monotonic()-start,1),flush=True)
```
