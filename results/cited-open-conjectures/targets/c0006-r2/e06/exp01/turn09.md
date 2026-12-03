```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib
from pysat.solvers import Solver

V=range(1,26)
P=list(combinations(V,2))
work=Path(mkdtemp(prefix="mc4-ap8-common-blue-"))
T=1

def build(p):
    C=[[T]]
    n=1
    def var():
        nonlocal n
        n+=1
        return n
    def add(*c):
        if T not in c: C.append([x for x in c if x!=-T])
    def AND(*xs):
        s=list(dict.fromkeys(x for x in xs if x!=T))
        if -T in s or any(-x in s for x in s): return -T
        if not s: return T
        if len(s)==1: return s[0]
        z=var()
        for x in s: add(-z,x)
        add(z,*[-x for x in s])
        return z
    def OR(*xs): return -AND(*[-x for x in xs])
    def counter(xs,cap):
        prev=[T]+[-T]*cap
        layers=[prev]
        for x in xs:
            cur=[T]+[OR(prev[k],AND(x,prev[k-1])) for k in range(1,cap+1)]
            for k in range(2,cap+1): add(-cur[k],cur[k-1])
            layers.append(cur); prev=cur
        return layers
    def atmost(xs,k):
        def rec(a):
            if len(a)==1: return a
            j=len(a)//2
            l,r=rec(a[:j]),rec(a[j:])
            b=[var() for _ in range(min(k+1,len(l)+len(r)))]
            for i in range(len(l)+1):
                for j in range(len(r)+1):
                    if 0<i+j<=len(b):
                        add(-l[i-1] if i else -T,-r[j-1] if j else -T,b[i+j-1])
            return b
        if len(xs)>k: add(-rec(xs)[k])
    E={q:var() for q in P}
    def red(i,j): return E[min(i,j),max(i,j)]

    D={}
    for m in range(2,8):
        for d in range(m-1,25):
            for i in range(1,26-d):
                j=i+d
                old=D.get((m,i,j-1) if m%2==0 else (m,i+1,j),-T)
                sub=T if m==2 else D[m-1,i+1,j] if m%2==0 else D[m-1,i,j-1]
                z=D[m,i,j]=OR(old,AND(-E[i,j],sub))
                if m>=4: add(-z,D[m-2,i,j])
    for i,j in P:
        tail=D.get((7,i+1,j),-T)
        add(E[i,j],-tail)
        # Within this p choose an avoiding graph with as many blue edges
        # as possible. A red 1j must block a path starting at 1.
        if i==1 and not (j==25 and i<p): add(-E[i,j],tail)
    for i in range(1,25):
        x=E[i,25]
        if i<p: add(x)
        elif i==p: add(-x)
        else:
            h=D.get((6,i,24),-T)
            add(-x,h); add(x,-h)
    ranks=((1,8),(2,8),(2,7),(3,7),(3,6),(4,6),(4,5))
    for i,j in P:
        if j==25 and i<p: continue
        if not any(i>=a and j-i>=b-a and 25-j>=8-b for a,b in ranks):
            add(-E[i,j])

    side={}; A={}
    for i,j in P:
        s=side[i,j]=var()
        for k in range(i+1,j): add(-E[i,k],-E[k,j],s)
        for k in range(1,i): add(-E[k,i],-E[k,j],-s)
        for k in range(j+1,26): add(-E[i,k],-E[j,k],-s)
        A[i,j]=AND(E[i,j],-s); A[j,i]=AND(E[i,j],s)
        add(-E[i,j],A[i,j],A[j,i])
    for a,b,c,d in combinations(V,4): add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

    W=[i for i in V if i not in (p,25)]
    # B = common blue neighbours of p,25. X is its complement in W.
    B={i:AND(-red(p,i),-E[i,25]) for i in W}
    R={i:AND(red(p,i),E[i,25]) for i in W}
    X={i:-B[i] for i in W}
    add(side[p,25])
    for i in range(1,p): add(-E[i,p])
    before=counter([X.get(i,-T) for i in V],14)
    after=counter([X.get(i,-T) for i in reversed(V)],14)
    owners={i:[] for i in W}
    deficits=[]; dv={}
    gap=((7,),(6,7),(5,6),(4,5),(4,),(3,4),(2,3),(1,2))
    for v in V:
        U=[i for i in V if i!=v]
        ds=[]
        for g in ({i:A[v,i] for i in U},{i:A[i,v] for i in U}):
            for i,j in combinations(U,2): add(-g[i],-g[j],-E[i,j])
            pref=counter([g.get(i,-T) for i in V],8)
            size=pref[25]
            add(-size[8])
            full=size[7]
            ds.extend(-s for s in size[1:8])
            for x in U:
                s=side[min(x,v),max(x,v)]
                for h in range(8):
                    for t,required in enumerate(gap):
                        if (v<x and h>t) or (x<v and t>h): continue
                        where=[min(h,t)<r<=max(h,t) for r in required]
                        if all(where) or not any(where):
                            add(-full,g[x],-pref[v-1][h],pref[v-1][h+1],
                                -pref[x-1][t],pref[x-1][t+1],
                                s if all(where) else -s)
            if v!=25:
                add(-full,-g[25],g.get(p,-T))
                if v!=p:
                    owner=AND(full,g[25])
                    owners[v].append(owner)
                    add(-owner,R[v])
                    for b in W:
                        if b!=v: add(-owner,-g[b],B[b])
            # A common-blue vertex cannot start a blue AP6. If at least
            # four members of g lie strictly between it and a fifth
            # member j<25, then its edge to j is forced red.
            for b in W:
                if b<=p: continue
                for j in U:
                    if not b+5<=j<25: continue
                    for k in range(4):
                        add(-B[b],-g[j],pref[b][k+1],-pref[j-1][k+4],E[b,j])
        deficits.extend(ds)
        dv[v]=counter(ds,9)[-1]

    # Every full side containing 25 is {p,25} plus five members of B.
    # A member b of those five has six known blue neighbours. If the
    # owner v>b, b is blue to EVERY earlier X. For x red to 25 this
    # follows from chord b,25; for x red only to p from chord p,b
    # (x<p is already red to 25). For v<b all later X are blue to b.
    # Thus missing red degree at b pays for every such X beyond four.
    own={v:OR(*owners[v]) for v in W}
    for b in W:
        if b<=p: continue
        for direction in (0,1):
            cand=[v for v in W if (v>b if direction==0 else v<b)]
            # Restrict to actual membership in a full side, not just redness
            # to an owner (the edge may belong to its other side).
            memberships=[]
            for v in cand:
                out=AND(owners[v][0],A[v,b])
                inc=AND(owners[v][1],A[b,v])
                memberships.extend((out,inc))
            used=OR(*memberships)
            count=before[b-1] if direction==0 else after[25-b]
            for k in range(5,14): add(-used,-count[k],dv[b][k-4])
            for x in W:
                if (x<b if direction==0 else x>b):
                    add(-used,-X[x],-red(b,x))
        # Also apply the one-sided external-neighbour rule for ANY
        # common red witness, even if it has no full oriented side.
        for forward in (True,False):
            hit=OR(*[AND(R[v],red(b,v)) for v in W if (v>b if forward else v<b)])
            for x in W:
                if (x<b if forward else x>b):
                    add(-B[b],-hit,-X[x],-red(b,x))

    holes=[]
    active={ij:-x for ij,x in E.items()}
    lo,hi=1,25
    for step in range(6):
        nxt={}
        groups=([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                if step%2==0 else
                [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
        for group in groups:
            anyprev=-T
            for ij in group:
                left=AND(active[ij],anyprev)
                if step==5: add(-left)
                elif anyprev!=-T: nxt[ij]=left
                anyprev=OR(anyprev,active[ij])
            holes.append(-anyprev)
        active=nxt
        if step%2==0: lo+=1
        else: hi-=1
    atmost(deficits+holes+holes,8)
    # Every red neighbour of 25 that isn't an owner costs one distinct
    # deficit, in addition to the 14-d(25) deficits at 25 itself.
    atmost([-own[v] for v in W]+holes+holes,len(W)-6)
    return n,C,E

def counts(rows):
    R=[[0]*26 for _ in range(26)]
    for i,x in enumerate(rows,1):
        for j in range(i+1,26): R[i][j]=R[j][i]=(x>>(j-i-1))&1
    n4=nr=n8=nb=0
    for a,b,c,d in combinations(V,4):
        n4+=1; nr+=R[a][b]&R[b][c]&R[c][d]&R[d][a]
    for a,b,c,d,e,f,g,h in combinations(V,8):
        n8+=1; nb+=not(R[a][h]|R[h][b]|R[b][g]|R[g][c]|R[c][f]|R[f][d]|R[d][e])
    return n4,nr,n8,nb

def prove(p,n,C,lines):
    dig=[]
    for ext,seq in [("cnf",(f"p cnf {n} {len(C)}" if c is None else " ".join(map(str,c))+" 0"
                            for c in [None]+C)),("drup",lines)]:
        h=hashlib.sha256()
        with gzip.open(work/f"p{p}.{ext}.gz","wb",compresslevel=1) as f:
            for l in seq:
                d=(l+"\n").encode(); f.write(d); h.update(d)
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
            else: raise RuntimeError("no checked contradiction")
    print("CHECKED",p,k,*dig,flush=True)

print("Artifacts:",work,flush=True)
start=monotonic()
for p in (3,2,1):
    if monotonic()-start>175: break
    n,C,E=build(p)
    t=monotonic()
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(460000)
        ans=s.solve_limited()
        print("p",p,"variables",n,"clauses",len(C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),flush=True)
        if ans is False: prove(p,n,C,s.get_proof())
        if ans is True:
            M=set(s.get_model())
            rows=[sum(1<<(j-i-1) for j in range(i+1,26) if E[i,j] in M) for i in V]
            cert=counts(rows)
            print("MASKS",*(f"{x:x}" for x in rows),"COUNTS",cert,flush=True)
            assert cert==(12650,0,1081575,0)
            (work/"witness.txt").write_text(" ".join(f"{x:x}" for x in rows)+"\n")
            break
```
