```python
from itertools import combinations, permutations
from math import comb
from time import monotonic
from threading import Timer
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

def experiment(k, s, d, seconds):
    start = monotonic()
    c = s + d
    if k == 5:
        b, tree, anchors = 6, [(0,1),(0,2),(0,3),(1,4),(1,5)], (2,4)
    else:
        b, tree, anchors = 10, [(0,j) for j in (1,2,3)] + [
            (j, 4+2*(j-1)+h) for j in (1,2,3) for h in (0,1)], (4,6)
    n = c+b
    m = n-s
    rhs = comb(s,2)+s*m+((5*m+1)//6 if k==5 else m-m//10)
    pairs = list(combinations(range(n),2))
    pool = IDPool(start_from=2)
    cnf = [[1]]
    def clause(xs):
        a = set(xs)
        if 1 not in a and not any(-x in a for x in a):
            cnf.append(list(a-{-1}))
    def card(xs, lim, atmost=False, guard=-1):
        if guard==1: return
        lim -= xs.count(1)
        xs = [x for x in xs if abs(x)!=1]
        if (atmost and lim>=len(xs)) or (not atmost and lim<=0): return
        if (atmost and lim<0) or (not atmost and lim>len(xs)):
            clause([guard]); return
        fn = CardEnc.atmost if atmost else CardEnc.atleast
        for row in fn(xs, bound=lim, vpool=pool, encoding=EncType.seqcounter).clauses:
            clause([guard]+row)
    A = [[-1]*n for _ in range(n)]
    for x,y in pairs:
        if y<s: v=1
        elif x>=c: v=1 if (x-c,y-c) in tree else -1
        elif x<s and y-c in anchors: v=1
        else: v=pool.id()
        A[x][y]=A[y][x]=v
    # The anchor leaves have distance >=3: any common s-clique is in the core.
    # For k=5 each leaf pair on the same hub gets one mask.
    if k==5:
        for x in range(c):
            for i,j in [(2,3),(4,5)]:
                a,z=A[x][c+i],A[x][c+j]
                clause([-a,z]); clause([a,-z])
        for x,y,z in combinations(range(c),3):
            clause([A[x][y],A[y][z],A[x][z]])
        for x,y,z,w in permutations(range(c),4):
            if x<w: clause([A[x][y],A[y][z],A[z][w]])
    # Sort spoke rows within the anchor clique and within the remaining core.
    for group in [range(s),range(s,c)]:
        for x,y in zip(group,group[1:]):
            equal=1
            for i in range(c,n):
                a,z=A[x][i],A[y][i]
                clause([-equal,a,-z])
                nxt=pool.id()
                clause([-equal,-a,-z,nxt]); clause([-equal,a,z,nxt])
                equal=nxt
    card([A[x][y] for x,y in pairs],rhs-1,True)
    # A universal vertex reduces s=4 to the proved s=3 case.
    if s==4:
        for x in range(c):
            clause([-A[x][y] for y in range(n) if y!=x])
    # Each nonedge must have a common s-clique: every edge of the target
    # belongs to a K_(s+2). Encode actual clique witnesses, not just degrees.
    for x,y in pairs:
        g=A[x][y]
        if g==1: continue
        vs=[]; sels=[]
        for z in range(n):
            if z in (x,y) or -1 in (A[x][z],A[y][z]): continue
            t=pool.id(); vs.append(z); sels.append(t)
            clause([-t,A[x][z]]); clause([-t,A[y][z]])
        card(sels,s,guard=g)
        for i,j in combinations(range(len(vs)),2):
            clause([-sels[i],-sels[j],A[vs[i]][vs[j]]])
    def copy(B):
        def path(v,avail,left):
            if left==1: return (v,)
            opt=B[v]&avail
            while opt:
                bit=opt&-opt; opt-=bit
                p=path(bit.bit_length()-1,avail^bit,left-1)
                if p: return (v,)+p
        def center(C,opt,common):
            if len(C)==s:
                if common.bit_count()<k: return
                q=common
                while q:
                    bit=q&-q; q-=bit
                    p=path(bit.bit_length()-1,common^bit,k)
                    if p: return C,p
                return
            while opt.bit_count()>=s-len(C):
                bit=opt&-opt; opt-=bit; v=bit.bit_length()-1
                inter=common&B[v]
                if inter.bit_count()<k+s-len(C)-1: continue
                hit=center(C+(v,),opt&B[v],inter)
                if hit: return hit
        return center((),(1<<n)-1,(1<<n)-1)
    free,contained=0,0
    with Solver(name='g4',bootstrap_with=cnf) as sol:
        timer=Timer(max(.01, seconds-(monotonic()-start)),sol.interrupt)
        timer.start()
        try:
            while monotonic()-start<seconds:
                status=sol.solve_limited(expect_interrupt=True)
                if status is not True:
                    return ("UNSAT" if status is False else "timeout",free,contained)
                pos=set(v for v in sol.get_model() if v>0)
                B=[0]*n
                for x,y in pairs:
                    if A[x][y] in pos: B[x]|=1<<y; B[y]|=1<<x
                hit=copy(B)
                if hit:
                    contained+=1; C,P=hit
                    edges=list(combinations(C,2))+[(u,v) for u in C for v in P]+list(zip(P,P[1:]))
                    sol.add_clause(list({-A[x][y] for x,y in edges if A[x][y]!=1}))
                    continue
                free+=1
                for x,y in reversed(pairs):
                    if B[x]>>y&1: continue
                    B[x]|=1<<y; B[y]|=1<<x
                    if not copy(B): break
                    B[x]^=1<<y; B[y]^=1<<x
                else:
                    return ("COUNTEREXAMPLE",k,s,n,rhs,[(x,y) for x,y in pairs if B[x]>>y&1])
                # Grow this failed addition to obtain a monotone blocking clause.
                block={A[x][y]}-{-1}
                for u,v in pairs:
                    if A[u][v]==-1 or B[u]>>v&1: continue
                    B[u]|=1<<v; B[v]|=1<<u
                    if copy(B):
                        B[u]^=1<<v; B[v]^=1<<u
                        block.add(A[u][v])
                sol.add_clause(list(block))
            return ("timeout",free,contained)
        finally:
            timer.cancel(); timer.join()

for d in range(5):
    for k in (5,6):
        result=experiment(k,4,d,20)
        print("one block, k,s,d =",k,4,d,result,flush=True)
        if result[0]=="COUNTEREXAMPLE": raise SystemExit
```
