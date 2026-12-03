```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib
from pysat.solvers import Solver

V = range(1, 26)
P = list(combinations(V, 2))
work = Path(mkdtemp(prefix="mc4-ap8-clique-gaps-"))
T = 1
# If x is inserted in gap t of a sorted blue seven-clique, these
# are exactly the clique ranks that MUST contain a red neighbour of x.
targets = []
walk = (0,7,1,6,2,5,3,4)
for t in range(8):
    targets.append(tuple(sorted({1+b-(b>t) for a,b in
        list(zip(walk,walk[1:]))+list(zip(walk[1:],walk)) if a==t})))
assert targets == [(7,), (6,7), (5,6), (4,5), (4,), (3,4), (2,3), (1,2)]

def build(p):
    C = [[T]]
    n = 1
    def var():
        nonlocal n
        n += 1
        return n
    def add(*xs):
        if T not in xs:
            C.append([x for x in xs if x != -T])
    def conj(*xs):
        s = list(dict.fromkeys(x for x in xs if x != T))
        if -T in s or any(-x in s for x in s): return -T
        if not s: return T
        if len(s)==1: return s[0]
        z=var()
        for x in s: add(-z,x)
        add(z,*[-x for x in s])
        return z
    def disj(*xs): return -conj(*[-x for x in xs])
    def atmost(xs,k):
        # Forward totalizer. The selected literals need not be distinct.
        def merge(seq):
            if len(seq)==1: return seq
            h=len(seq)//2
            a,b=merge(seq[:h]),merge(seq[h:])
            z=[var() for _ in range(min(k+1,len(a)+len(b)))]
            for i in range(len(a)+1):
                for j in range(len(b)+1):
                    if 0<i+j<=len(z):
                        add(-a[i-1] if i else -T,-b[j-1] if j else -T,z[i+j-1])
            return z
        if len(xs)>k: add(-merge(xs)[k])
    E={q:var() for q in P}
    def red(i,j): return E[min(i,j),max(i,j)]
    D={}
    for m in range(2,8):
        for d in range(m-1,24):
            for i in range(1,25-d):
                j=i+d
                old=D.get((m,i,j-1) if m%2==0 else (m,i+1,j),-T)
                sub=T if m==2 else D[m-1,i+1,j] if m%2==0 else D[m-1,i,j-1]
                D[m,i,j]=disj(old,conj(-E[i,j],sub))
                if m>=4: add(-D[m,i,j],D[m-2,i,j])
    for i,j in P:
        if j<25 and j-i>=7: add(E[i,j],-D[7,i+1,j])
    for i in range(1,25):
        x=E[i,25]
        if i<p: add(x)
        elif i==p: add(-x)
        else:
            h=D.get((6,i,24),-T)
            add(-x,h); add(x,-h)

    # Work in a maximum-blue solution within this branch (if one exists).
    # Edges which cannot appear in ANY ordered AP8 must be blue unless
    # their redness is a requirement of the branch.
    ranks=[tuple(sorted((a+1,b+1))) for a,b in zip(walk,walk[1:])]
    for i,j in P:
        if j==25 and i<p: continue
        if not any(i>=a and j-i>=b-a and 25-j>=8-b for a,b in ranks):
            add(-E[i,j])

    side={}
    A={}
    for i,j in P:
        z=side[i,j]=var()  # true: common reds allowed only inside (i,j)
        for k in range(i+1,j): add(-E[i,k],-E[k,j],z)
        for k in range(1,i): add(-E[k,i],-E[k,j],-z)
        for k in range(j+1,26): add(-E[i,k],-E[j,k],-z)
        A[i,j]=conj(E[i,j],-z); A[j,i]=conj(E[i,j],z)
        add(-E[i,j],A[i,j],A[j,i])
    for a,b,c,d in combinations(V,4): add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

    deficits=[]
    for v in V:
        U=[i for i in V if i!=v]
        for g in ({i:A[v,i] for i in U},{i:A[i,v] for i in U}):
            for i,j in combinations(U,2): add(-g[i],-g[j],-E[i,j])
            # pref[i][k]: at least k clique members up to position i.
            pref=[[T]+[-T]*8]
            for i in V:
                a=pref[-1]
                x=g.get(i,-T)
                b=[T]+[disj(a[k],conj(x,a[k-1])) for k in range(1,9)]
                for k in range(2,9): add(-b[k],b[k-1])
                pref.append(b)
            add(-pref[25][8])
            full=pref[25][7]
            deficits.extend(-s for s in pref[25][1:8])
            if v!=25: add(-full,-g[25],g.get(p,-T))
            # If x is not in this seven-clique, it must see a target rank
            # in red. That target is a common red neighbour of x and v:
            # every such neighbour lies on the single side side[v,x].
            # h,t are the two prefix counts at v and x. The inside ranks
            # are precisely min(h,t)+1 ... max(h,t), even across the cut.
            for x in U:
                s=side[min(x,v),max(x,v)]
                for h in range(8):
                    for t,required in enumerate(targets):
                        inside=[min(h,t)<r<=max(h,t) for r in required]
                        if v<x and h>t or x<v and t>h: continue
                        if all(inside) or not any(inside):
                            add(-full,g[x],-pref[v-1][h],pref[v-1][h+1],
                                -pref[x-1][t],pref[x-1][t+1],
                                s if all(inside) else -s)
            # At the two branch anchors and at the order extremes, also
            # channel insertion to the actual edge colours at the ranks.
            if v in {1,2,3,4,p,23,24,25}:
                sel={k:{i:conj(g[i],pref[i-1][k-1],-pref[i-1][k]) for i in U}
                     for k in range(1,8)}
                for x in U:
                    hit=[None]+[var() for _ in range(7)]
                    for k in range(1,8):
                        for i,q in sel[k].items():
                            if i!=x and q!=-T: add(-hit[k],-q,red(i,x))
                    for t,required in enumerate(targets):
                        add(-full,g[x],-pref[x-1][t],pref[x-1][t+1],
                            *[hit[k] for k in required])
    # Each missed deletion in the six outer peelings costs one blue edge.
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
                remain=conj(active[ij],anyprev)
                if step==5: add(-remain)
                elif anyprev!=-T: nxt[ij]=remain
                anyprev=disj(anyprev,active[ij])
            holes.append(-anyprev)
        active=nxt
        if step%2==0: lo+=1
        else: hi-=1
    atmost(deficits+holes+holes,8)
    common=[conj(E[i,25],red(i,p)) for i in range(1,25) if i!=p]
    # At least 6+2H common red neighbours: each red neighbour of 25
    # not seeing p uses a distinct deficient oriented side; include
    # both degree deficits at 25 in the same bound.
    atmost([-s for s in common]+holes+holes,len(common)-6)
    if p<=6:
        add(side[p,25])
        for i in range(1,p): add(-E[i,p])
    return n,C,E

def enumerate_masks(rows):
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
                d=(l+"\n").encode();f.write(d);h.update(d)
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

print("Artifacts:",work,"required red ranks by insertion gap:",targets,flush=True)
start=monotonic()
for p in (4,3,2,1):
    if monotonic()-start>209: break
    n,C,E=build(p)
    t=monotonic()
    with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
        s.conf_budget(330000)
        ans=s.solve_limited()
        print("p",p,"variables",n,"clauses",len(C),"result",ans,
              "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-t,2),flush=True)
        if ans is False: prove(p,n,C,s.get_proof())
        if ans is True:
            M=set(s.get_model())
            rows=[sum(1<<(j-i-1) for j in range(i+1,26) if E[i,j] in M) for i in V]
            cert=enumerate_masks(rows)
            print("MASKS",*(f"{x:x}" for x in rows),"COUNTS",cert,flush=True)
            assert cert==(12650,0,1081575,0)
            (work/"witness.txt").write_text(" ".join(f"{x:x}" for x in rows)+"\n")
            break
```
