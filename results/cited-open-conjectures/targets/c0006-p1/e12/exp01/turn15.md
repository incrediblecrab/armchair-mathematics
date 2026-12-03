```python
from itertools import combinations, permutations
from collections import Counter
from functools import lru_cache
from math import comb
from time import monotonic
from pysat.formula import IDPool
from pysat.solvers import Solver

start = monotonic()
V = range(25)
E = list(combinations(V, 2))
T = list(combinations(V, 3))
prior = {(1,1,1),(1,1,2),(0,1,2),(0,1,1),(0,0,2),(0,0,1),(0,0,0)}
remaining = {(0,2,2),(0,0,4),(0,1,3),(0,0,3)}
assert prior | remaining == {(a,b,c) for a in range(5) for b in range(a,5)
                             for c in range(b,5) if a+b+c <= 4}
walk = (0,7,1,6,2,5,3,4)

def encode(t, alphabet, ordered):
    p = IDPool()
    var = p.id
    K = var()
    cnf = [[K]]
    def add(*xs):
        if K not in xs:
            cnf.append([x for x in xs if x != -K])
    @lru_cache(None)
    def cached_meet(a):
        if not a: return K
        if len(a) == 1: return a[0]
        if -K in a or any(-x in a for x in a): return -K
        z = var()
        for x in a: add(-z,x)
        add(z,*(-x for x in a))
        return z
    def meet(*a):
        return cached_meet(tuple(sorted({x for x in a if x != K})))
    def thresholds(seq, cap):
        seq = list(seq)
        k = min(cap,seq.count(K))
        old = [K]*k
        for bit in seq:
            if abs(bit) == K: continue
            new = [K]*k
            for j in range(k,min(cap,len(old)+1)):
                a = old[j] if j<len(old) else -K
                b = old[j-1] if j else K
                if b==K and a==-K: z=bit
                else:
                    z=var()
                    add(-a,z); add(-b,-bit,z)
                    add(-z,a,b); add(-z,a,bit)
                new.append(z)
            old=new
        return [K]+old+[-K]*(cap-len(old)+1)
    def edge(a,b):
        return (a,b) if a<b else (b,a)

    classes,groups,kernels = [],[],[]
    n=3
    for i,k in enumerate(t):
        A=list(range(n,n+6-k)); n+=6-k
        U=list(range(n,n+k)); n+=k
        W=list(range(n,n+k)); n+=k
        classes.extend((set([i]+A+U),set([i]+A+W)))
        kernels.append(A[:2])
        groups.extend((A[:2],A[2:],U,W))
    groups.append(list(range(n,25)))
    assert n==21+sum(t)
    red,blue,arcs=set(),set(),set()
    for i in range(3):
        for v in V:
            if i==v: continue
            if v in classes[2*((i+1)%3)]: arcs.add((i,v)); red.add(edge(i,v))
            elif v in classes[2*((i+2)%3)+1]: arcs.add((v,i)); red.add(edge(i,v))
            else: blue.add(edge(i,v))
    for C in classes: blue.update(combinations(sorted(C),2))
    assert not red&blue
    R=[[-K]*25 for _ in V]
    O=[[-K]*25 for _ in V]
    D,L={},{}
    for a,b in E:
        r=R[a][b]=R[b][a]=K if (a,b) in red else -K if (a,b) in blue else var()
        d=D[a,b]=K if (a,b) in arcs else -K if (b,a) in arcs else var()
        O[a][b]=meet(r,d); O[b][a]=meet(r,-d)
        if ordered:
            z=var()
            L[a,b],L[b,a]=z,-z

    F,H={},{}
    for h in (0,1):
        loss=[]
        for v in V:
            q=thresholds((O[v][u] if h==0 else O[u][v] for u in V),8)
            add(-q[8])
            F[v,h],H[v,h]=q[7],q[6]
            loss.extend(-x for x in q[1:8])
        add(-thresholds(loss,5)[5])
    sat=[meet(F[v,0],F[v,1]) for v in V]
    for G in groups:
        for i,j in zip(G,G[1:]):
            add(-sat[j],sat[i])
            if ordered:
                add(-sat[j],L[i,j]); add(sat[i],L[i,j])

    # With two equal defects, swapping the corresponding abstract
    # anchor names allows the clockwise arrow convention. Nothing
    # moves in the physical linear order. With three distinct defects
    # both conventions must be retained.
    flip = K if len(set(t))<3 else var()
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if ordered:
            add(-L[a,b],-L[b,c],L[a,c]); add(L[a,b],L[b,c],-L[a,c])
            if sum(R[i][j]!=-K for i,j in es)>=2:
                cw=var()
                for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
                    add(-L[i,j],-L[j,k],cw); add(L[i,j],L[j,k],-cw)
                sign=cw if flip==K else var()
                if flip!=K:
                    add(-cw,-flip,sign); add(cw,flip,sign)
                    add(-cw,flip,-sign); add(cw,-flip,-sign)
                for i,j,k,d in ((a,b,c,D[a,b]),(b,c,a,D[b,c]),(a,c,b,-D[a,c])):
                    add(-R[i][k],-R[j][k],-sign,d)
                    add(-R[i][k],-R[j][k],sign,-d)
        if all(R[i][j]!=-K for i,j in es):
            for i,j,k in permutations((a,b,c)):
                add(-O[i][j],-O[j][k],-O[i][k])

    for v in V:
        opts=[]
        for w in (kernels[v] if v<3 else V):
            if w==v or R[v][w]==K or any(v in C and w not in C for C in classes):
                continue
            z=K if v<3 else var()
            opts.append(z)
            add(-z,-R[v][w])
            for u in V:
                if u!=v:
                    add(-z,-F[u,0],-O[u][v],O[u][w])
                    add(-z,-F[u,1],-O[v][u],O[w][u])
        for h in (0,1): add(-F[v,h],-H[v,1-h],*opts)
        add(-sat[v],*opts)
        for j in range(len(opts)): add(-sat[v],*(opts[:j]+opts[j+1:]))

    defects=sorted({d for pat in alphabet for d in pat})
    labels={}
    for i,j in E:
        if R[i][j]==-K: continue
        q=thresholds((meet(R[i][v],R[j][v]) for v in V),8)
        for d in defects: labels[i,j,d]=meet(q[7-d],-q[8-d])
        if 0 not in defects: continue
        for a,b in ((i,j),(j,i)):
            pre=[-labels[i,j,0],-O[a][b],-sat[a],-sat[b]]
            for v in V:
                if v not in (a,b):
                    add(*pre,-O[v][a],O[b][v]); add(*pre,-O[b][v],O[v][a])

    allowed=sorted({v for pat in alphabet for v in permutations(pat)})
    # Encode the surviving tables by supports, rather than merely
    # listing previously forbidden triples. One missing support can
    # now propagate an edge label before all three labels are fixed.
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if any(R[i][j]==-K for i,j in es): continue
        guard=meet(sat[a],sat[b],sat[c],*(R[i][j] for i,j in es))
        witnesses=[]
        for pat in allowed:
            z=meet(*(labels[i,j,d] for (i,j),d in zip(es,pat)))
            if z!=-K: witnesses.append((z,pat))
        add(-guard,*(z for z,_ in witnesses))
        for h,(i,j) in enumerate(es):
            for d in defects:
                add(-guard,-labels[i,j,d],*(z for z,pat in witnesses if pat[h]==d))

    distinct=sorted({tuple(sorted(C)) for C in classes})
    for A,B in combinations(distinct,2):
        Q=sorted(set(A)|set(B))
        k=comb(len(Q)-6,2)
        if k: add(thresholds((R[i][j] for i,j in combinations(Q,2)),k)[k])
        # Two blue 7-cliques require a red matching between their
        # differences saturating both sides: otherwise a vertex cover
        # of size <|A-B| leaves at least eight independent vertices.
        U=sorted(set(A)-set(B))
        W=sorted(set(B)-set(A))
        m={(x,y):var() for x in U for y in W if R[x][y]!=-K}
        for (x,y),z in m.items(): add(-z,R[x][y])
        for G in ([z for (x,y),z in m.items() if x==v] for v in U):
            add(*G)
        for G in ([z for (x,y),z in m.items() if y==v] for v in W):
            for x,y in combinations(G,2): add(-x,-y)
    for C in distinct:
        for x in V:
            if x not in C: add(*(R[x][v] for v in C))

    if ordered:
        for C in distinct:
            pos={}
            for u in C:
                q=thresholds((L[v,u] for v in C if v!=u),6)
                for j in range(7): pos[u,j]=meet(q[j],-q[j+1])
            for x in V:
                if x in C: continue
                q=thresholds((L[v,x] for v in C),7)
                hit=[var() for _ in C]
                for j,z in enumerate(hit):
                    for v in C: add(-pos[v,j],-z,R[x][v])
                for j in range(8):
                    h=walk.index(j)
                    ns=[walk[k] for k in (h-1,h+1) if 0<=k<8]
                    add(-q[j],q[j+1],*(hit[k-(k>j)] for k in ns))
        B=[(i,j) for i in V for j in V if i!=j and R[i][j]!=K]
        old={e:meet(L[e],-R[e[0]][e[1]]) for e in B}
        for h in range(2,8):
            new={e:var() for e in B} if h<7 else {}
            for (i,j),q in old.items():
                for v in V:
                    if v in (i,j): continue
                    e=(v,j) if h%2==0 else (i,v)
                    if R[e[0]][e[1]]!=K:
                        add(-q,-L[i,v],-L[v,j],R[e[0]][e[1]],
                            *([new[e]] if h<7 else []))
            old=new
    cached_meet.cache_clear()
    return cnf,R,L

def certify(R,L,model):
    yes={x for x in model if x>0}
    def holds(x): return (abs(x) in yes)==(x>0)
    order=sorted(V,key=lambda v:sum(holds(L[x,v]) for x in V if x!=v))
    r=[[holds(R[i][j]) for j in order] for i in order]
    rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a]
           for a,b,c,d in combinations(V,4))
    bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or r[c][f] or
               r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
    print("CANDIDATE lex-pair little-endian red mask",
          hex(sum(1<<j for j,(a,b) in enumerate(E) if r[a][b])),
          "MC4",rc,"/",comb(25,4),"standard AP8",bc,"/",comb(25,8),flush=True)
    assert rc==bc==0

def check(cnf,proof):
    with Solver(name="m22",bootstrap_with=cnf) as m:
        steps=0
        for line in proof:
            if line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if m.propagate(assumptions=[-x for x in c])[0]: return False,steps
            steps+=1
            if not c: return True,steps
            m.add_clause(c)
            if steps%2048==0 and monotonic()-start>283: return None,steps
        return not m.propagate()[0],steps

proved=[]
found=False
for ordered,seconds in ((False,3),(True,14),(True,33)):
    for t in ((0,2,2),(0,0,4),(0,1,3),(0,0,3)):
        if t not in remaining: continue
        if monotonic()-start>260 or found: break
        cnf,R,L=encode(t,remaining,ordered)
        with Solver(name="g4",with_proof=True,bootstrap_with=cnf) as s:
            ans=None
            deadline=min(start+263,monotonic()+seconds)
            while ans is None and monotonic()<deadline:
                s.conf_budget(3000)
                ans=s.solve_limited()
            if ans is True and ordered:
                certify(R,L,s.get_model())
                found=True
            proof=s.get_proof() if ans is False else None
        if proof is not None:
            ok,n=check(cnf,proof)
            print("anchor",t,"ordered",ordered,"UNSAT, RUP checked",ok,
                  "checked additions",n,"input clauses",len(cnf),
                  "s",round(monotonic()-start,1),flush=True)
            if ok:
                proved.append(t)
                remaining.remove(t)
        else:
            print("anchor",t,"ordered",ordered,"result",
                  "UNKNOWN" if ans is None else "SAT" if ordered else "relaxation SAT",
                  "s",round(monotonic()-start,1),flush=True)
    if found or not remaining or monotonic()-start>260: break
print("new checked elimination order",proved,"checked total",len(prior)+len(proved),
      "remaining",sorted(remaining),"counterexample",found)
```
