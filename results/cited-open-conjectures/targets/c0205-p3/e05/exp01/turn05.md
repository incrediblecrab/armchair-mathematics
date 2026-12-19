```python
from collections import Counter
from itertools import combinations, product
from threading import Timer
from time import monotonic
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Target the entire b=11 branch using a necessary condition from the splice.
# Let p count doubly slack vertices, d=|A(H)|-3|V(H)|, q count internal
# tight-tail -> tight-head arcs, and m count heavy seam arcs in the splice.
# The internal heavy support has b+p nodes and h=d+3p+3+q-m edges.
# It is a forest, and each component has at most one marked node (incident
# with a heavy seam): two marks give a cycle through the reversed copy.
# Hence h+m <= b+p, or d+2p+3+q <= b. If m=0 the inequality is strict.
# Also d>=ceil((b+p)/2), and q>=2-p when p<=1: delete the root and all
# doubly slack vertices, then cover the crossings between the two banks.
# Thus b=11 forces p=0, d=6, q=2, m>0. The two crossings form a matching.
# Up to reversal there are six tight-out vertices X and five tight-in Y.
# The six heavy columns all have augmented sum 5; five heavy rows have
# augmented sums 5,5,5,5,6. The grounded heavy forest must be a tree.

def profiles():
    out = []
    for t,u in product(range(1,4),repeat=2):
        # t counts X -> root, u counts root -> Y. Removing the two
        # crossing tails forces a third X port, and dually for the heads.
        if t+u == 6:
            continue
        for f,g in product(range(4),repeat=2):
            if f.bit_count() >= t or g.bit_count() >= u:
                continue
            flags = tuple(((f>>i)&1,(g>>i)&1) for i in range(2))
            if flags != tuple(sorted(flags)):
                continue
            out.append((t,u,f,g))
    return sorted(out, key=lambda a: (6-a[0]-a[1],a))

def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z ^= b

def portset(group,flags,total):
    return ({group[i] for i in range(2) if flags>>i&1}
            | set(group[2:2+total-flags.bit_count()]))

def pms(rows,cols,mat):
    def rec(k,free,mp):
        if k == len(rows):
            yield mp.copy()
            return
        i=rows[k]
        for j in bits(mat[i]&free):
            mp[i]=j
            yield from rec(k+1,free^(1<<j),mp)
    yield from rec(0,sum(1<<j for j in cols),{})

def splice_cert(a):
    n=len(a)
    b=n-1
    g=[0]*(2*b)
    for x,row in enumerate(a):
        for y in bits(row):
            if x==0:
                g[b+y-1] |= 1<<(y-1)
            elif y==0:
                g[x-1] |= 1<<(b+x-1)
            else:
                g[x-1] |= 1<<(y-1)
                g[b+y-1] |= 1<<(b+x-1)
    def verify(rows,rooted):
        N=len(rows)
        full=(1<<N)-1
        tr=[sum(1<<x for x in range(N) if rows[x]>>j&1) for j in range(N)]
        deg=[(i.bit_count(),o.bit_count()) for i,o in zip(tr,rows)]
        assert all(min(d)>=3 for d in deg)
        assert [x for x,d in enumerate(deg) if d==(3,3)]==([0] if rooted else [])
        assert all(not row&(1<<x) for x,row in enumerate(rows))
        ds=[(s,full^sum(1<<v for v in s)) for k in range(3)
            for s in combinations(range(N),k)]
        def reach(M,x,keep):
            seen=f=1<<x
            while f:
                z=0
                for i in bits(f):
                    z |= M[i]
                f=z&keep&~seen
                seen |= f
            return seen
        for s,keep in ds:
            x=(keep&-keep).bit_length()-1
            assert reach(rows,x,keep)==reach(tr,x,keep)==keep
        wit={}
        for x,row in enumerate(rows):
            for y in bits(row):
                if rooted and min(deg[x][1],deg[y][0])==3:
                    continue
                z=rows.copy()
                z[x]^=1<<y
                for s,keep in ds:
                    if x in s or y in s or (rooted and 0 in s):
                        continue
                    if not reach(z,x,keep)&(1<<y):
                        wit[x,y]=s
                        break
                else:
                    raise AssertionError(("missing certificate",rooted,x,y))
        return deg,len(ds),wit
    verify(a,True)
    deg,c,wit=verify(g,False)
    print("HIT; root 0; H masks",a)
    print("Splice adjacency, indexed from zero",[list(bits(z)) for z in g])
    print("(indegree,outdegree)",deg)
    print("Strong, deletion sets in size-then-lexicographic order:","1"*c)
    print("Deleted arc = failed ordered pair; blockers",wit,flush=True)

def branch(profile,seconds):
    t,u,f,g=profile
    V=list(range(12))
    X=list(range(1,7))       # tight nonroot rows
    I=list(range(7,12))      # heavy rows
    Y=list(range(1,6))       # tight nonroot columns (independent labels)
    J=list(range(6,12))      # heavy columns
    P=portset(X,f,t)|set(I[:3-t])
    Q=portset(Y,g,u)|set(J[:3-u])
    pool=IDPool()
    var=pool.id
    A=[[var() for j in V] for i in V]
    fixed={}
    for i in V:
        fixed[i,0]=int(i==0 or i in P)
        fixed[0,i]=int(i==0 or i in Q)
    for i in X:
        for j in Y:
            fixed[i,j]=int(i==j and i in (1,2))
    cnf=[[A[i][j] if v else -A[i][j]] for (i,j),v in fixed.items()]
    add=cnf.append
    def card(lits,k,lower=False,guard=()):
        enc=CardEnc.atleast if lower else CardEnc.atmost
        for c in enc(lits=lits,bound=k,vpool=pool).clauses:
            add(list(guard)+c)
    def exact(lits,k):
        card(lits,k)
        card(lits,k,True)
    def amo(lits):
        for x,y in combinations(lits,2):
            add([-x,-y])

    for i in X:
        exact(A[i],4)
    for i in I:
        card(A[i],5,True)
        card(A[i],6)
    for j in Y+J:
        exact([A[i][j] for i in V],4 if j in Y else 5)

    # Independent row and column relabeling is valid before selecting the
    # two diagonal matchings. Enforce adjacent lex leaders only where the
    # fixed incidence pattern, degree class, and root port are identical.
    def lex(a,b):
        pre=[]
        for x,y in zip(a,b):
            add(pre+[x,-y])
            z=var()
            add(pre+[x,y,z])
            add(pre+[-x,-y,z])
            pre=[-z]
    for group in (X,I):
        for i,k in zip(group,group[1:]):
            if all(fixed.get((i,j))==fixed.get((k,j)) for j in V):
                lex(A[i],A[k])
    for group in (Y,J):
        for j,l in zip(group,group[1:]):
            if all(fixed.get((i,j))==fixed.get((i,l)) for i in V):
                lex([A[i][j] for i in V],[A[i][l] for i in V])

    # In augmented coordinates a size-two blocker is a rectangle with
    # |rows|+|columns|=10 and exactly one occupied cell. Since no heavy
    # cell is matched here, such a rectangle misses both matched copies
    # of at most two vertices, for EVERY compatible choice of matching.
    L,R={},{}
    for i,j in product(I,J):
        e=A[i][j]
        l=L[i,j]=[var() for x in V]
        r=R[i,j]=[var() for x in V]
        for z in l+r:
            add([-z,e])
        add([-e,l[i]])
        add([-e,r[j]])
        add([-e,l[0],r[0]])
        add([-e]+[l[x] for x in V if x!=i])
        add([-e]+[r[y] for y in V if y!=j])
        card(l+r,10,True,[-e])
        for x,y in product(V,V):
            if (x,y)==(i,j) or fixed.get((x,y))==0:
                continue
            c=[-l[x],-r[y]]
            if (x,y) not in fixed:
                c.append(-A[x][y])
            add(c)
    for i in I:
        for y in V:
            amo([R[i,j][y] for j in J])
        if i not in P:
            add([R[i,j][0] for j in J])
    for j in J:
        for x in V:
            amo([L[i,j][x] for i in I])
        if j not in Q:
            add([L[i,j][0] for i in I])
    # Disjointness is Lemma 2.1 applied in H. Every edge assigns the root
    # to exactly one fragment. Marks cannot receive an assignment, and
    # h=11-m, so every nonmark must receive one.
    for i,k in combinations(I,2):
        for j,l in combinations(J,2):
            add([-A[i][j],-A[k][j],-A[i][l],-A[k][l]])
    for i,j in product(P.intersection(I),Q.intersection(J)):
        add([-A[i][j]])
    for i,k in combinations(P.intersection(I),2):
        for j in J:
            add([-A[i][j],-A[k][j]])
    for j,l in combinations(Q.intersection(J),2):
        for i in I:
            add([-A[i][j],-A[i][l]])

    status="budget"
    models=cuts=0
    full=(1<<12)-1
    end=monotonic()+seconds
    with Minisat22(bootstrap_with=cnf) as s:
        timer=Timer(seconds,s.interrupt)
        timer.start()
        try:
            while monotonic()<end:
                ans=s.solve_limited(expect_interrupt=True)
                if ans is not True:
                    status="UNSAT" if ans is False else "budget"
                    break
                models+=1
                sol=set(s.get_model())
                mat=[sum(1<<j for j in V if A[i][j] in sol) for i in V]
                N=[0]*(full+1)
                fail=False
                for U in range(1,full+1):
                    lo=U&-U
                    nbr=N[U]=N[U^lo]|mat[lo.bit_length()-1]
                    if nbr.bit_count()<min(12,U.bit_count()+3):
                        s.add_clause([A[i][j] for i in bits(U) for j in bits(full^nbr)])
                        cuts+=1
                        fail=True
                if fail:
                    continue
                mp={}
                for rs,cs in ((X,J),(I,Y)):
                    perm=next(pms(rs,cs,mat),None)
                    if perm is not None:
                        mp.update(perm)
                        continue
                    C=sum(1<<j for j in cs)
                    for k in range(1,len(rs)+1):
                        for U in combinations(rs,k):
                            Z=N[sum(1<<i for i in U)]&C
                            if Z.bit_count()<k:
                                s.add_clause([A[i][j] for i in U for j in bits(C^Z)])
                                cuts+=1
                                fail=True
                if fail:
                    continue
                mp[0]=0
                a=[sum(1<<y for y in V if y!=i and mat[i]&(1<<mp[y])) for i in V]
                splice_cert(a)
                status="HIT"
                break
        finally:
            timer.cancel()
            timer.join()
        return status,models,cuts,s.accum_stats()["conflicts"]

ps=profiles()
print("b=11 canonical marked tight-block profiles, up to reversal:",len(ps),flush=True)
start=monotonic()
counts=Counter()
open_profiles=[]
for ix,p in enumerate(ps):
    remain=245-(monotonic()-start)
    if remain<1:
        open_profiles+=ps[ix:]
        break
    ans,models,cuts,con=branch(p,max(.25,min(8,(remain-0.18*(len(ps)-ix))/(len(ps)-ix))))
    counts[ans]+=1
    if ans=="budget":
        open_profiles.append(p)
    print("X->root,root->Y,cross-tail flags,cross-head flags",p,
          ans,"models,Hall/expansion cuts,conflicts",(models,cuts,con),flush=True)
    if ans=="HIT":
        break
print("b=11 branch outcomes",dict(counts),"unresolved profiles",open_profiles,flush=True)
```
