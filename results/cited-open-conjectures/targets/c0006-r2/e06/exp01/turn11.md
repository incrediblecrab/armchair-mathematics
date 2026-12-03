```python
from itertools import combinations
from pathlib import Path
from tempfile import mkdtemp
from time import monotonic
import gzip, hashlib, subprocess, shutil
from pysat.solvers import Solver

# In the cyclic order immediately after v write O,I for its outgoing
# and incoming red neighbours. For EVERY cut, the I's before the cut
# together with the O's after it form a blue clique: a red triangle
# on v,x,y in clockwise order would have to be v->x->y->v.
# This includes many cliques other than the two homogeneous sides.
work=Path(mkdtemp(prefix="mc4-ap8-mixed-"))
V=range(1,26)
pairs=list(combinations(V,2))
p=2

def build():
    C=[[1]]; n=1; T=1
    def var():
        nonlocal n
        n+=1
        return n
    def add(*xs):
        if T not in xs: C.append([x for x in xs if x!=-T])
    def AND(*xs):
        a=list(dict.fromkeys(x for x in xs if x!=T))
        if -T in a or any(-x in a for x in a): return -T
        if not a: return T
        if len(a)==1: return a[0]
        z=var()
        for x in a: add(-z,x)
        add(z,*[-x for x in a])
        return z
    def OR(*xs):return -AND(*[-x for x in xs])
    def scan(xs,k):
        a=[T]+[-T]*k; out=[a]
        for x in xs:
            a=[T]+[OR(a[i],AND(x,a[i-1])) for i in range(1,k+1)]
            for i in range(2,k+1):add(-a[i],a[i-1])
            out.append(a)
        return out
    def merge(a,b,cap,exact=True):
        t=[var() for _ in range(min(cap,len(a)+len(b)))]
        for i in range(len(a)+1):
            for j in range(len(b)+1):
                k=i+j
                if 0<k<=len(t):add(-a[i-1] if i else -T,-b[j-1] if j else -T,t[k-1])
                if exact and k<len(t):add(-t[k],a[i] if i<len(a) else -T,b[j] if j<len(b) else -T)
        for lo,hi in zip(t,t[1:]):add(-hi,lo)
        return t
    def unary(xs,cap,exact=True):
        if len(xs)==1:return xs
        h=len(xs)//2
        return merge(unary(xs[:h],cap,exact),unary(xs[h:],cap,exact),cap,exact)
    E={q:var() for q in pairs}
    def red(i,j):return E[min(i,j),max(i,j)]
    D={}
    for m in range(2,8):
        for d in range(m-1,25):
            for i in range(1,26-d):
                j=i+d
                old=D.get((m,i,j-1) if m%2==0 else (m,i+1,j),-T)
                sub=T if m==2 else D[m-1,i+1,j] if m%2==0 else D[m-1,i,j-1]
                z=D[m,i,j]=OR(old,AND(-E[i,j],sub))
                if m>=4:add(-z,D[m-2,i,j])
    for i,j in pairs:
        tail=D.get((7,i+1,j),-T)
        add(E[i,j],-tail)
        if i==1 and not (j==25 and i<p):add(-E[i,j],tail)
    for i in range(1,25):
        x=E[i,25]
        if i<p:add(x)
        elif i==p:add(-x)
        else:
            h=D.get((6,i,24),-T);add(x,-h);add(-x,h)
    ranks=((1,8),(2,8),(2,7),(3,7),(3,6),(4,6),(4,5))
    for i,j in pairs:
        if j==25 and i<p:continue
        if not any(i>=a and j-i>=b-a and 25-j>=8-b for a,b in ranks):add(-E[i,j])
    side={}; A={}
    for i,j in pairs:
        s=side[i,j]=var()
        for k in range(i+1,j):add(-E[i,k],-E[k,j],s)
        for k in range(1,i):add(-E[k,i],-E[k,j],-s)
        for k in range(j+1,26):add(-E[i,k],-E[j,k],-s)
        A[i,j]=AND(E[i,j],-s);A[j,i]=AND(E[i,j],s)
        add(-E[i,j],A[i,j],A[j,i])
    for a,b,c,d in combinations(V,4):add(-E[a,b],-E[b,c],-E[c,d],-E[a,d])

    def tail_cuts(g,pref):
        for b in range(p+1,20):
            for j in range(b+5,25):
                if j not in g:continue
                for h in range(4):
                    # Four clique vertices strictly between b and j,
                    # followed by clique vertex j, give the necessary
                    # five-vertex suffix of a blue AP6 starting at b.
                    add(E[b,25],E[b,j],-g[j],pref[b][h+1],-pref[j-1][h+4])

    deficits=[]; delta={}; sides={}; owners=[]
    for v in V:
        U=[i for i in V if i!=v]
        cw=[*range(v+1,26),*range(1,v)]
        pos={x:h for h,x in enumerate(cw)}
        go={i:A[v,i] for i in U}; gi={i:A[i,v] for i in U}
        ds=[]
        for g in (go,gi):
            for i,j in combinations(U,2):add(-g[i],-g[j],-E[i,j])
            pref=scan([g.get(i,-T) for i in V],8)
            sz=pref[-1];add(-sz[8]);sides[v,id(g)]=sz
            ds.extend(-s for s in sz[1:8])
            tail_cuts(g,pref)
            if v!=25:
                own=AND(sz[7],g[25]);owners.append(own)
                add(-own,g.get(p,-T))
        deficits.extend(ds)
        # Each half's deficit thresholds are just its reversed size bits.
        u=[-x for x in reversed(sides[v,id(go)][1:8])]
        w=[-x for x in reversed(sides[v,id(gi)][1:8])]
        delta[v]=merge(u,w,9)
        sides[v]=(go,gi,sides[v,id(go)],sides[v,id(gi)])
        inc=scan([gi[x] for x in cw],8)
        out=scan([go[x] for x in reversed(cw)],8)
        for cut in range(1,24):
            l,r=inc[cut],out[24-cut]
            def member(x):
                if x==v:return -T
                return gi[x] if pos[x]<cut else go[x]
            for a in range(9):add(-l[a],-r[8-a])
            for a in range(8):
                if v!=25:add(-l[a],-r[7-a],-member(25),member(p))
            if v in {1,p,24,25}:
                g={i:member(i) for i in U}
                pref=scan([g.get(i,-T) for i in V],7)
                tail_cuts(g,pref)

    # If i,j belong to an oriented blue clique of size s at v, their
    # red neighbourhood union misses the whole clique. Thus their common
    # red count is >= 3+s-delta(i)-delta(j). All these common reds must
    # lie in the same open arc as v. Apply to both short and wrapping arcs.
    for i,j in pairs:
        pairdef=merge(delta[i],delta[j],9)
        for left,right,d in ((i,j,j-i),(j,i,25-j+i)):
            if not 2<=d<=10:continue
            for off in range(1,d):
                v=(left-1+off)%25+1
                go,gi,so,si=sides[v]
                for g,sz in ((go,so),(gi,si)):
                    for s in range(max(2,d-2),8):
                        lb=4+s-d
                        if lb>0:add(-g[i],-g[j],-sz[s],pairdef[lb-1])
    holes=[];active={q:-x for q,x in E.items()}
    lo,hi=1,25
    for step in range(6):
        nxt={}
        groups=([[(i,j) for i in range(lo,j)] for j in range(lo+1,hi+1)]
                if step%2==0 else [[(i,j) for j in range(hi,i,-1)] for i in range(lo,hi)])
        for group in groups:
            anyprev=-T
            for q in group:
                left=AND(active[q],anyprev)
                if step==5:add(-left)
                elif anyprev!=-T:nxt[q]=left
                anyprev=OR(anyprev,active[q])
            holes.append(-anyprev)
        active=nxt
        if step%2==0:lo+=1
        else:hi-=1
    add(-unary(deficits+holes+holes,9,False)[8])
    H=unary(holes,5);add(-H[4])
    num=unary(owners,14);add(num[5])
    for k in range(1,5):add(-H[k-1],num[5+2*k])
    add(side[p,25])
    for i in range(1,p):add(-E[i,p])
    return n,C,E

def counts(rows):
    R=[[0]*26 for _ in range(26)]
    for i,x in enumerate(rows,1):
        for j in range(i+1,26):R[i][j]=R[j][i]=(x>>(j-i-1))&1
    n4=nr=n8=nb=0
    for a,b,c,d in combinations(V,4):
        n4+=1;nr+=R[a][b]&R[b][c]&R[c][d]&R[d][a]
    for a,b,c,d,e,f,g,h in combinations(V,8):
        n8+=1;nb+=not(R[a][h]|R[h][b]|R[b][g]|R[g][c]|R[c][f]|R[f][d]|R[d][e])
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
    print("retained CNF/DRUP",*dig,flush=True)
    # Honour deletions by periodically rebuilding the separate BCP engine.
    # Counter handles a learned clause equal to an original or duplicate.
    from collections import Counter
    active=Counter()
    base={tuple(sorted(c)) for c in C}
    chk=Solver(name="m22",bootstrap_with=C)
    k=0
    try:
        for line in lines:
            if not line:continue
            delete=line.startswith("d")
            q=list(map(int,(line[1:] if delete else line).split()))
            assert q.pop()==0
            key=tuple(sorted(q))
            if delete:
                if active[key]:
                    active[key]-=1
                    if not active[key]:del active[key]
                continue
            ok,_=chk.propagate(assumptions=[-x for x in q])
            assert not ok,("not RUP",p,k,q)
            k+=1
            if not q or not chk.add_clause(q,no_return=False):break
            if key not in base:active[key]+=1
            if k%20000==0:
                chk.delete()
                chk=Solver(name="m22",bootstrap_with=C)
                if any(not chk.add_clause(c,no_return=False) for c in active):break
        else:raise RuntimeError("no checked contradiction")
    finally:chk.delete()
    print("CHECKED",p,k,*dig,flush=True)

print("Artifacts:",work,flush=True)
n,C,E=build()
print("p",p,"variables",n,"clauses",len(C),flush=True)
t=monotonic()
with Solver(name="g4",bootstrap_with=C,with_proof=True) as sol:
    sol.conf_budget(950000)
    ans=sol.solve_limited()
    print("p",p,"result",ans,"conflicts",sol.accum_stats()["conflicts"],
          "solve seconds",round(monotonic()-t,2),flush=True)
    if ans is False:prove(p,n,C,sol.get_proof())
    if ans is True:
        M=set(sol.get_model())
        rows=[sum(1<<(j-i-1) for j in range(i+1,26) if E[i,j] in M) for i in V]
        cert=counts(rows)
        print("MASKS",*(f"{x:x}" for x in rows),"COUNTS",cert,flush=True)
        assert cert==(12650,0,1081575,0)
        (work/"witness.txt").write_text(" ".join(f"{x:x}" for x in rows)+"\n")
```
