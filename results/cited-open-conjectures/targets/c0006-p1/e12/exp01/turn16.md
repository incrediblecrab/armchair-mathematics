```python
from itertools import combinations, permutations
from functools import lru_cache
from math import comb
from time import monotonic
import numpy as np
from pysat.solvers import Solver
from pysat.formula import IDPool

start = monotonic()
V = range(25)
E = list(combinations(V, 2))
T = list(combinations(V, 3))
walk = (0,7,1,6,2,5,3,4)
open_profiles = {(0,0,3),(0,0,4),(0,1,3)}

# Add the small ordered projections as propagation lemmas to the three
# remaining proof branches. All tables use the original linear cut.
@lru_cache(None)
def paths(n):
    return np.array([[q[j] for j in walk] for q in combinations(range(n),8)],
                    dtype=np.intp).reshape(-1,8)

def survives(B):
    p = paths(len(B))
    return not B[p[:,:-1],p[:,1:]].all(axis=1).any()

star = []
for xx in combinations(range(14),7):
    X = set(xx)
    if any(2*sum(j in X for j in range(i))<i for i in range(1,15)):
        continue
    for cut in range(15):
        seq = list(range(cut,14))+[14]+list(range(cut))
        B = np.array([[u!=14 and v!=14 and not(min(u,v) in X and max(u,v) not in X)
                       for v in seq] for u in seq],dtype=bool)
        if not survives(B):
            continue
        w = tuple(2 if u==14 else int(u not in X) for u in seq)
        slots = []
        cp = seq.index(14)
        for j in range(16):
            keep = [i for i in range(16) if i!=j]
            k = cut+j if j<=cp else j-cp-1
            ok = False
            for side in (range(k),range(k,14)):
                M = np.ones((16,16),dtype=bool)
                M[np.ix_(keep,keep)] = B
                for i,u in enumerate(seq):
                    if u in side:
                        M[keep[i],j] = M[j,keep[i]] = False
                if survives(M):
                    ok = True
                    break
            slots.append(ok)
        star.append((w,tuple(slots)))
assert len(star)==188 and sum(sum(s) for _,s in star)==1594

@lru_cache(None)
def bagwords(k):
    m = 7+k
    out = []
    for U in combinations(range(m),k):
        for W in combinations(sorted(set(range(m))-set(U)),k):
            w = np.zeros(m,dtype=np.int8)
            w[list(U)] = 1
            w[list(W)] = 2
            B = ~(((w[:,None]==1)&(w==2))|((w[:,None]==2)&(w==1)))
            if survives(B): out.append(tuple(map(int,w)))
    return out

print("table audit:",len(star),"stars; bag word counts",
      [len(bagwords(k)) for k in range(5)],flush=True)

def build(prof,alphabet):
    p = IDPool()
    var = p.id
    K = var()
    cnf = [[K]]
    def add(*c):
        if K not in c: cnf.append([x for x in c if x!=-K])
    @lru_cache(None)
    def cm(a):
        if not a: return K
        if len(a)==1: return a[0]
        if -K in a or any(-x in a for x in a): return -K
        z=var()
        for x in a: add(-z,x)
        add(z,*(-x for x in a))
        return z
    def meet(*a):
        return cm(tuple(sorted({x for x in a if x!=K})))
    def count(xs,k):
        xs=list(xs)
        fixed=min(k,xs.count(K))
        old=[K]*fixed
        for bit in xs:
            if abs(bit)==K: continue
            new=[K]*fixed
            for j in range(fixed,min(k,len(old)+1)):
                a=old[j] if j<len(old) else -K
                b=old[j-1] if j else K
                if a==-K and b==K: z=bit
                else:
                    z=var()
                    add(-a,z); add(-b,-bit,z); add(-z,a,b); add(-z,a,bit)
                new.append(z)
            old=new
        return [K]+old+[-K]*(k-len(old)+1)
    def edge(i,j): return (i,j) if i<j else (j,i)
    cls,groups,ker=[],[],[]
    n=3
    for i,k in enumerate(prof):
        A=list(range(n,n+6-k)); n+=6-k
        U=list(range(n,n+k)); n+=k
        W=list(range(n,n+k)); n+=k
        cls.extend((set(A+U+[i]),set(A+W+[i])))
        groups.extend((A[:2],A[2:],U,W))
        ker.append(A[:2])
    groups.append(list(range(n,25)))
    assert n==21+sum(prof)
    fr,fb,arcs=set(),set(),set()
    for i in range(3):
        for v in V:
            if v==i: continue
            if v in cls[2*((i+1)%3)]: arcs.add((i,v)); fr.add(edge(i,v))
            elif v in cls[2*((i+2)%3)+1]: arcs.add((v,i)); fr.add(edge(i,v))
            else: fb.add(edge(i,v))
    for C in cls: fb.update(combinations(sorted(C),2))
    assert not fr&fb
    R=[[-K]*25 for _ in V]
    O=[[-K]*25 for _ in V]
    L,D={},{}
    for a,b in E:
        r=R[a][b]=R[b][a]=K if (a,b) in fr else -K if (a,b) in fb else var()
        d=D[a,b]=K if (a,b) in arcs else -K if (b,a) in arcs else var()
        O[a][b]=meet(r,d); O[b][a]=meet(r,-d)
        z=var(); L[a,b]=z; L[b,a]=-z
    F,H={},{}
    for d in (0,1):
        loss=[]
        for v in V:
            q=count((O[v][u] if d==0 else O[u][v] for u in V),8)
            add(-q[8])
            F[v,d],H[v,d]=q[7],q[6]
            loss.extend(-x for x in q[1:8])
        add(-count(loss,5)[5])
    sat=[meet(F[v,0],F[v,1]) for v in V]
    for G in groups:
        for i,j in zip(G,G[1:]):
            add(-sat[j],sat[i]); add(-sat[j],L[i,j]); add(sat[i],L[i,j])

    flip=K if len(set(prof))<3 else var()
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        add(-L[a,b],-L[b,c],L[a,c]); add(L[a,b],L[b,c],-L[a,c])
        if sum(R[i][j]!=-K for i,j in es)<2: continue
        cw=var()
        for i,j,k in ((a,b,c),(b,c,a),(c,a,b)):
            add(-L[i,j],-L[j,k],cw); add(L[i,j],L[j,k],-cw)
        sign=cw if flip==K else var()
        if flip!=K:
            add(-cw,-flip,sign); add(cw,flip,sign)
            add(-cw,flip,-sign); add(cw,-flip,-sign)
        for i,j,k,d in ((a,b,c,D[a,b]),(b,c,a,D[b,c]),(a,c,b,-D[a,c])):
            add(-R[i][k],-R[j][k],-sign,d); add(-R[i][k],-R[j][k],sign,-d)
        if all(R[i][j]!=-K for i,j in es):
            for i,j,k in permutations((a,b,c)): add(-O[i][j],-O[j][k],-O[i][k])

    for v in V:
        opts=[]
        for w in (ker[v] if v<3 else V):
            if w==v or R[v][w]==K or any(v in C and w not in C for C in cls): continue
            z=K if v<3 else var()
            opts.append(z)
            add(-z,-R[v][w])
            for u in V:
                if u==v: continue
                add(-z,-F[u,0],-O[u][v],O[u][w])
                add(-z,-F[u,1],-O[v][u],O[w][u])
        for h in (0,1): add(-F[v,h],-H[v,1-h],*opts)
        add(-sat[v],*opts)
        for j in range(len(opts)): add(-sat[v],*(opts[:j]+opts[j+1:]))

    ds=sorted({d for w in alphabet for d in w})
    lab={}
    for i,j in E:
        if R[i][j]==-K: continue
        q=count((meet(R[i][v],R[j][v]) for v in V),8)
        for d in ds: lab[i,j,d]=meet(q[7-d],-q[8-d])
        for a,b in ((i,j),(j,i)):
            pre=[-lab[i,j,0],-O[a][b],-sat[a],-sat[b]]
            for v in V:
                if v not in (a,b):
                    add(*pre,-O[v][a],O[b][v]); add(*pre,-O[b][v],O[v][a])
    allowed=sorted({w for t in alphabet for w in permutations(t)})
    for a,b,c in T:
        es=((a,b),(a,c),(b,c))
        if any(R[i][j]==-K for i,j in es): continue
        guard=meet(sat[a],sat[b],sat[c],*(R[i][j] for i,j in es))
        pats=[(meet(*(lab[i,j,d] for (i,j),d in zip(es,w))),w) for w in allowed]
        add(-guard,*(z for z,w in pats))
        for h,(i,j) in enumerate(es):
            for d in ds: add(-guard,-lab[i,j,d],*(z for z,w in pats if w[h]==d))

    @lru_cache(None)
    def rank(C,x):
        q=count((L[v,x] for v in C if v!=x),len(C)-(x in C))
        return tuple(meet(a,-b) for a,b in zip(q,q[1:]))
    distinct=sorted({tuple(sorted(C)) for C in cls})
    for A,B in combinations(distinct,2):
        Q=sorted(set(A)|set(B))
        k=comb(len(Q)-6,2)
        if k: add(count((R[i][j] for i,j in combinations(Q,2)),k)[k])
        U,W=sorted(set(A)-set(B)),sorted(set(B)-set(A))
        m={(i,j):var() for i in U for j in W if R[i][j]!=-K}
        for (i,j),z in m.items(): add(-z,R[i][j])
        for i in U: add(*(m[i,j] for j in W if (i,j) in m))
        for j in W:
            for a,b in combinations([m[i,j] for i in U if (i,j) in m],2): add(-a,-b)
    for C in distinct:
        for x in V:
            if x in C: continue
            hit=[var() for _ in C]
            for u in C:
                for j,q in enumerate(rank(C,u)): add(-q,-hit[j],R[x][u])
            for j,q in enumerate(rank(C,x)):
                h=walk.index(j)
                add(-q,*(hit[walk[k]-(walk[k]>j)] for k in (h-1,h+1) if 0<=k<8))

    # A vertex's exact physical rank within a fixed core identifies its
    # emitted symbol. In a star, the free convention swaps X/Y only,
    # never the physical order or the blue traversal.
    def word_table(C,labels,words,isstar):
        C=tuple(sorted(C))
        emit=[[var() for _ in range(3)] for h in C]
        for row in emit:
            for a,b in combinations(row,2): add(-a,-b)
        for u in C:
            for h,q in enumerate(rank(C,u)):
                c=labels[u]
                if not isstar or c==2 or flip==K: add(-q,emit[h][c])
                else:
                    add(-q,-flip,emit[h][c]); add(-q,flip,emit[h][1-c])
        occupied=[var() for _ in range(len(C)+1)] if isstar else []
        if isstar:
            for x in V:
                if x not in C:
                    for h,q in enumerate(rank(C,x)): add(-q,occupied[h])
        opts=[]
        for w,slots in words:
            z=var(); opts.append(z)
            for h,c in enumerate(w): add(-z,emit[h][c])
            for h,ok in enumerate(slots):
                if not ok: add(-z,-occupied[h])
        add(*opts)
    for v in range(3):
        U,W=cls[2*((v+1)%3)],cls[2*((v+2)%3)+1]
        z={x:0 for x in U}; z.update({x:1 for x in W}); z[v]=2
        word_table(z,z,star,True)
        A,B=cls[2*v],cls[2*v+1]
        if A!=B:
            z={x:(0 if x in A&B else 1 if x in A else 2) for x in A|B}
            word_table(z,z,((w,()) for w in bagwords(prof[v])),False)

    blue=[(i,j) for i in V for j in V if i!=j and R[i][j]!=K]
    old={e:meet(L[e],-R[e[0]][e[1]]) for e in blue}
    for t in range(2,8):
        new={e:var() for e in blue} if t!=7 else {}
        for (i,j),q in old.items():
            for v in V:
                if v==i or v==j: continue
                e=(v,j) if t%2==0 else (i,v)
                if R[e[0]][e[1]]!=K:
                    add(-q,-L[i,v],-L[v,j],R[e[0]][e[1]],*([new[e]] if t!=7 else []))
        old=new
    cm.cache_clear(); rank.cache_clear()
    return cnf,R,L

def certificate(R,L,model):
    yes={x for x in model if x>0}
    def holds(x): return (abs(x) in yes)==(x>0)
    order=sorted(V,key=lambda v:sum(holds(L[x,v]) for x in V if x!=v))
    r=[[holds(R[i][j]) for j in order] for i in order]
    rc=sum(r[a][b] and r[b][c] and r[c][d] and r[d][a] for a,b,c,d in combinations(V,4))
    bc=sum(not(r[a][h] or r[b][h] or r[b][g] or r[c][g] or r[c][f] or
               r[d][f] or r[d][e]) for a,b,c,d,e,f,g,h in combinations(V,8))
    print("CANDIDATE lex pairs bit 0 first",hex(sum(1<<j for j,(a,b) in enumerate(E) if r[a][b])),
          "MC4",rc,"/",comb(25,4),"standard AP8",bc,"/",comb(25,8),flush=True)
    assert rc==bc==0

def check(cnf,proof):
    with Solver(name="m22",bootstrap_with=cnf) as m:
        n=0
        for line in proof:
            if line.startswith("d"): continue
            row=list(map(int,line.split()))
            assert row[-1]==0
            c=row[:-1]
            if m.propagate(assumptions=[-x for x in c])[0]: return False,n
            n+=1
            if not c: return True,n
            m.add_clause(c)
            if n%2048==0 and monotonic()-start>282: return None,n
        return not m.propagate()[0],n

proved=[]
found=False
for secs in (24,51):
    for t in ((0,0,3),(0,1,3),(0,0,4)):
        if t not in open_profiles: continue
        if monotonic()-start>258 or found: break
        cnf,R,L=build(t,open_profiles)
        with Solver(name="g4",with_proof=True,bootstrap_with=cnf) as s:
            ans=None
            deadline=min(start+259,monotonic()+secs)
            while ans is None and monotonic()<deadline:
                s.conf_budget(3000); ans=s.solve_limited()
            if ans is True:
                certificate(R,L,s.get_model()); found=True
            proof=s.get_proof() if ans is False else None
        if proof is not None:
            ok,n=check(cnf,proof)
            print("anchor",t,"UNSAT, RUP checked",ok,"additions checked",n,
                  "input clauses",len(cnf),"s",round(monotonic()-start,1),flush=True)
            if ok: open_profiles.remove(t); proved.append(t)
        else:
            print("anchor",t,"SAT" if ans else "UNKNOWN","s",round(monotonic()-start,1),flush=True)
    if found or not open_profiles or monotonic()-start>258: break
print("new checked profiles",proved,"checked total",11-len(open_profiles),
      "remaining",sorted(open_profiles),"counterexample",found)
```
