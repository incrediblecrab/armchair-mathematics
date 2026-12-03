```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib
from pysat.solvers import Solver

V = range(1, 26)
pairs = list(combinations(V, 2))
work = Path(mkdtemp(prefix="mc4-ap8-saturated-"))
parent = [int(x,16) for x in "2dffc0 3ffe00 1fff00 5bff8 3ffc0 16ffe b7ff ff80 7fd0 3fe0 ff0 fc0 7e0 290 1c8 a4 52 29 0 0 0 0 0 0".split()]

# Within a fixed p branch, choose an avoiding colouring of maximum blue
# edge count. Every red edge except (i,25) with i<p must then complete
# a blue AP8 if changed to blue: the change cannot create a red cycle.
# This is an existence-preserving normalization, not an assumption
# about all avoiding colourings. It also gives exactly the canonical F.
def build(p):
    C = []
    n = 0
    def var():
        nonlocal n
        n += 1
        return n
    T = var()
    C.append([T])
    def add(*c):
        if T not in c:
            C.append([x for x in c if x != -T])
    def both(x,y):
        if x == -T or y == -T or x == -y: return -T
        if x == T or x == y: return y
        if y == T: return x
        z = var()
        add(-z,x); add(-z,y); add(-x,-y,z)
        return z
    def either(x,y): return -both(-x,-y)
    def scan(xs):
        a=[]
        for x in xs: a.append(either(a[-1],x) if a else x)
        return a
    def total(xs,cap,exact=True):
        if len(xs)==1: return xs
        h=len(xs)//2
        a,b=total(xs[:h],cap,exact),total(xs[h:],cap,exact)
        t=[var() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 0<k<=len(t):
                    add(*([-a[i-1]] if i else []),*([-b[j-1]] if j else []),t[k-1])
                if exact and k<len(t):
                    add(-t[k],*([a[i]] if i<len(a) else []),*([b[j]] if j<len(b) else []))
        for lo,hi in zip(t,t[1:]): add(-hi,lo)
        return t
    E={ij:var() for ij in pairs}
    def red(i,j): return E[min(i,j),max(i,j)]

    # Inner part of a candidate AP8, on all 25 vertices. Even layers
    # start on the left with minimum i; odd layers on the right with max j.
    D={}
    for m in range(2,8):
        for d in range(m-1,25):
            for i in range(1,26-d):
                j=i+d
                old=D.get((m,i,j-1) if m%2==0 else (m,i+1,j),-T)
                child=(T if m==2 else D[m-1,i+1,j] if m%2==0 else D[m-1,i,j-1])
                z=D[m,i,j]=either(old,both(-E[i,j],child))
                if m>=4: add(-z,D[m-2,i,j])
    for i in range(1,25):
        x=E[i,25]
        if i<p: add(x)
        elif i==p: add(-x)
        else:
            h=D.get((6,i,24),-T)
            add(-x,h); add(x,-h)

    # O[t,i,j]: the first t-1 edges of AP8 can lead to edge (i,j)
    # in position t. These edges use vertices outside (i,j), so any
    # such outer witness can be joined to ANY matching inner witness.
    O={(1,i,j):T for i,j in pairs}
    for t in range(2,8):
        for d in range(24,0,-1):
            for i in range(1,26-d):
                j=i+d
                a,b=(i-1,j) if t%2==0 else (i,j+1)
                if (a,b) not in E:
                    O[t,i,j]=-T
                else:
                    O[t,i,j]=either(O[t,a,b],both(-E[a,b],O[t-1,a,b]))
    blocking={}
    for i,j in pairs:
        witnesses=[]
        for t in range(1,8):
            inner=(T if t==7 else D.get((8-t,i+1,j) if t%2 else (8-t,i,j-1),-T))
            h=both(O[t,i,j],inner)
            if h!=-T:
                witnesses.append(h)
                add(E[i,j],-h)
        blocking[i,j]=witnesses
        if not (j==25 and i<p):
            add(-E[i,j],*witnesses)

    A={}
    for i,j in pairs:
        z=var()
        for b in range(i+1,j): add(-E[i,b],-E[b,j],z)
        for t in range(1,i): add(-E[t,i],-E[t,j],-z)
        for t in range(j+1,26): add(-E[i,t],-E[j,t],-z)
        A[i,j]=both(E[i,j],-z); A[j,i]=both(E[i,j],z)
        add(-E[i,j],A[i,j],A[j,i])
    for a,b,c,d in combinations(V,4): add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

    holes=[]
    active={ij:-x for ij,x in E.items()}
    lo,hi=1,25
    for step in range(6):
        nxt={}
        groups=([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                if step%2==0 else
                [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
        for group in groups:
            hits=scan([active[ij] for ij in group])
            holes.append(-hits[-1])
            # An empty first-peel column j can always be filled by
            # (1,j): an AP8 using it would need another edge into j.
            if step==0: add(hits[-1])
            for k,ij in enumerate(group[1:],1):
                if step==5: add(-active[ij],-hits[k-1])
                else: nxt[ij]=both(active[ij],hits[k-1])
        active=nxt
        if step%2==0: lo+=1
        else: hi-=1

    deficits=[]
    for v in V:
        U=[i for i in V if i!=v]
        for g in ({i:A[v,i] for i in U},{i:A[i,v] for i in U}):
            for i,j in combinations(U,2): add(-g[i],-g[j],-E[i,j])
            xs=list(g.values())
            size=total(xs,8)
            add(-size[7]); deficits.extend(-s for s in size[:7])
            full=size[6]
            pre=scan(xs)
            suf=scan(xs[::-1])[::-1]
            for t,j in enumerate(U):
                for h,i in enumerate(U[:t]):
                    add(-full,-g[j],E[i,j],pre[h],*([suf[t+1]] if t+1<len(U) else []))
            if v!=25: add(-full,-g[25],*([g[p]] if p in g else []))
    H=total(holes,5); add(-H[4])
    add(-total(deficits+[x for x in H[:4] for _ in range(2)],9,False)[8])
    cnt=total([both(E[i,25],red(i,p)) for i in range(1,25) if i!=p],14)
    add(cnt[5])
    for h in range(1,5): add(-H[h-1],cnt[5+2*h])
    if p<=6:
        for i in range(1,p): add(-E[i,p])
    return n,C,E

def enumerate_masks(rows):
    R=[[0]*26 for _ in range(26)]
    for i,x in enumerate(rows,1):
        for j in range(i+1,26): R[j][i]=R[i][j]=(x>>(j-i-1))&1
    n4=nr=n8=nb=0
    for a,b,c,d in combinations(V,4):
        n4+=1; nr+=R[a][b]&R[b][c]&R[c][d]&R[d][a]
    for a,b,c,d,e,f,g,h in combinations(V,8):
        n8+=1; nb+=not(R[a][h]|R[h][b]|R[b][g]|R[g][c]|R[c][f]|R[f][d]|R[d][e])
    return n4,nr,n8,nb

def audit_blockers():
    # Exhaustively mark single-red-edge obstructions directly on the
    # avoiding 24-parent, then compare to the inside/outside recurrence.
    n=24
    Q=list(combinations(range(1,n+1),2))
    blue={(i,j):not ((parent[i-1]>>(j-i-1))&1) for i,j in Q}
    direct=set()
    for a,b,c,d,e,f,g,h in combinations(range(1,n+1),8):
        edges=((a,h),(b,h),(b,g),(c,g),(c,f),(d,f),(d,e))
        bad=[ij for ij in edges if not blue[ij]]
        if len(bad)==1: direct.add(bad[0])
    D={}
    for m in range(2,8):
        for d in range(m-1,n):
            for i in range(1,n+1-d):
                j=i+d
                old=D.get((m,i,j-1) if m%2==0 else (m,i+1,j),False)
                ch=m==2 or D[m-1,i+1,j] if m%2==0 else D[m-1,i,j-1]
                D[m,i,j]=old or (blue[i,j] and ch)
    O={(1,i,j):True for i,j in Q}
    for t in range(2,8):
        for d in range(n-1,0,-1):
            for i in range(1,n+1-d):
                j=i+d
                a,b=(i-1,j) if t%2==0 else (i,j+1)
                O[t,i,j]=(a,b) in blue and (O[t,a,b] or blue[a,b] and O[t-1,a,b])
    dp={(i,j) for i,j in Q if any(O[t,i,j] and
        (t==7 or D.get((8-t,i+1,j) if t%2 else (8-t,i,j-1),False)) for t in range(1,8))}
    assert direct==dp,(direct^dp)
    print("All 276 parent edge blocker statuses match exhaustive enumeration;",
          len(dp),"single-red-edge blockers.",flush=True)

def check(p,n,C,lines):
    dig=[]
    for ext,seq in [("cnf",(f"p cnf {n} {len(C)}" if c is None else " ".join(map(str,c))+" 0"
                            for c in [None]+C)),("drup",lines)]:
        h=hashlib.sha256()
        with gzip.open(work/f"p{p}.{ext}.gz","wb",compresslevel=1) as f:
            for l in seq:
                data=(l+"\n").encode(); f.write(data); h.update(data)
        dig.append(h.hexdigest())
    with Solver(name="m22") as s:
        k=0
        if not any(not s.add_clause(c,no_return=False) for c in C):
            for line in lines:
                if not line or line.startswith("d"): continue
                q=list(map(int,line.split())); assert q.pop()==0
                ok,_=s.propagate(assumptions=[-x for x in q])
                assert not ok,(p,k,q)
                k+=1
                if not q or not s.add_clause(q,no_return=False): break
            else: raise RuntimeError("no contradiction")
    print("CHECKED",p,k,*dig,flush=True)

print("Artifacts:",work,flush=True)
audit_blockers()
start=monotonic()
for p in (4,3,2,1):
    if monotonic()-start>211: break
    n,C,E=build(p)
    t=monotonic()
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.set_phases([x if (parent[i-1]>>(j-i-1))&1 else -x for (i,j),x in E.items() if j<25])
        s.conf_budget(460000)
        ans=s.solve_limited()
        print("p",p,"result",ans,"conflicts",s.accum_stats()["conflicts"],
              "seconds",round(monotonic()-t,2),flush=True)
        if ans is False: check(p,n,C,s.get_proof())
        if ans is True:
            M=set(s.get_model())
            rows=[sum(1<<(j-i-1) for j in range(i+1,26) if E[i,j] in M) for i in V]
            cert=enumerate_masks(rows)
            print("MASKS",*(f"{x:x}" for x in rows),"COUNTS",cert,flush=True)
            assert cert==(12650,0,1081575,0)
            (work/"witness.txt").write_text(" ".join(f"{x:x}" for x in rows)+"\n")
            break
```
