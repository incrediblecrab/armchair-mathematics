```python
from itertools import combinations, product
from functools import lru_cache
from random import Random
from time import monotonic
from pysat.solvers import Solver

P = ((0,1,2),(3,4,5),(6,7,8),(9,10))
cuts = [0,21,42,63,1,20,41,62,76,2,61,65,60]
rng = Random(41323)
blue = [[(a-b)%11 in (0,1,2,9,10) for b in range(11)] for a in range(11)]

def profiles(cut):
    p = next(k for k in range(4) if cut < (21,42,63,77)[k])
    d = cut-(0,21,42,63)[p]
    for head in product(range(8),repeat=len(P[p])):
        if sum(head)!=d:
            continue
        def vertices(a,lo,hi):
            return list(range(7*a+lo,7*a+hi))
        first = sum((vertices(a,0,7-h) for a,h in zip(P[p],head)),[])
        last = sum((vertices(a,7-h,7) for a,h in zip(P[p],head)),[])
        mids = [sum((vertices(a,0,7) for a in P[(p+k)%4]),[]) for k in (1,2,3)]
        yield head,[g for g in [first,*mids,last] if g]

def tables(seq):
    w=[x//7 for x in seq]
    L=[[0]*77 for _ in seq]
    R=[[0]*77 for _ in seq]
    col=[1]*77
    starts=[]
    best=0
    for i in range(76,-1,-1):
        row=1
        b=blue[w[i]]
        for j in range(i+1,77):
            if b[w[j]]:
                l,r=L[i][j],R[i][j]=1+col[j],1+row
                if l>row: row=l
                if r>col[j]: col[j]=r
                if l>=23:
                    starts.append((i,j))
                    if l>best: best=l
    return L,R,starts,best or max(map(max,L))

def exact(seq):
    w=[v//7 for v in seq]
    assert [w.count(a) for a in range(11)]==[7]*11
    red=sum(not(blue[w[a]][w[b]] or blue[w[b]][w[c]] or
                blue[w[c]][w[d]] or blue[w[d]][w[a]])
            for a,b,c,d in combinations(range(77),4))
    @lru_cache(None)
    def ap(t,i,j,left):
        if j-i+1<t or not blue[w[i]][w[j]]: return 0
        if t==2: return 1
        if left: return sum(ap(t-1,h,j,False) for h in range(i+1,j))
        return sum(ap(t-1,i,h,True) for h in range(i+1,j))
    print("CERTIFICATE",w,"red_MC4",red,"blue_AP23",
          sum(ap(23,i,j,True) for i,j in combinations(range(77),2)),flush=True)

def trial(groups,deadline):
    group={v:k for k,g in enumerate(groups) for v in g}
    var={}
    cnf=[]
    for g in groups:
        for a,b in combinations(sorted(g),2):
            if a//7!=b//7: var[a,b]=len(var)+2
    def before(a,b):
        if a>b: return -before(b,a)
        if a//7==b//7: return 1
        return var[a,b]
    for g in groups:
        for a,b,c in combinations(sorted(g),3):
            x,y,z=before(a,b),before(b,c),before(a,c)
            for cl in ((-x,-y,z),(x,y,-z)):
                if 1 not in cl: cnf.append([u for u in cl if u!=-1])

    # In a sorted 23-set the required edge rank sums (zero-based) are
    # precisely 22 and 23. Generalize the witness: drop order comparisons
    # whenever rank bounds still keep every red pair away from those sums.
    def block(s):
        typ=[v//7 for v in s]
        gid=[group[v] for v in s]
        prev=[-1]*23
        nxt=[-1]*23
        lo=[0]*23
        hi=[0]*23
        moves=[]
        seen={}
        for i,(a,g) in enumerate(zip(typ,gid)):
            h=seen.get((g,a),-1)
            prev[i]=h
            if h>=0: nxt[h]=i
            seen[g,a]=i
            lo[i]=i if not i or g!=gid[i-1] else lo[i-1]
            if i and gid[i-1]==g and typ[i-1]!=a: moves.append(i)
        for i in reversed(range(23)):
            hi[i]=i if i==22 or gid[i+1]!=gid[i] else hi[i+1]
        lower=[]; upper=[]
        for i,j in combinations(range(23),2):
            if not blue[typ[i]][typ[j]]:
                assert i+j not in (22,23)
                (upper if i+j<22 else lower).append((i,j))
        kept=[False]*24
        for i in moves: kept[i]=True
        def safe():
            anc=[0]*23
            des=[0]*23
            for i,h in enumerate(prev):
                if h>=0: anc[i]=anc[h]|(1<<h)
                if kept[i]: anc[i]|=anc[i-1]|(1<<(i-1))
            for i in reversed(range(23)):
                h=nxt[i]
                if h>=0: des[i]=des[h]|(1<<h)
                if kept[i+1]: des[i]|=des[i+1]|(1<<(i+1))
            mn=[v+x.bit_count() for v,x in zip(lo,anc)]
            mx=[v-x.bit_count() for v,x in zip(hi,des)]
            return (all(mx[i]+mx[j]<=21 for i,j in upper) and
                    all(mn[i]+mn[j]>=24 for i,j in lower))
        rng.shuffle(moves)
        for i in moves:
            kept[i]=False
            if not safe(): kept[i]=True
        return [-before(s[i-1],s[i]) for i in moves if kept[i]]

    models=clauses=0
    best=78
    with Solver(name='m22',bootstrap_with=[[1],*cnf]) as sol:
        while monotonic()<deadline:
            if not sol.solve():
                return "UNSAT",models,clauses,best
            pos={v for v in sol.get_model() if v>0}
            seq=[]
            for g in groups:
                def rank(a):
                    return sum((lit in pos if lit>0 else -lit not in pos)
                               for b in g if b!=a for lit in (before(b,a),))
                seq.extend(sorted(g,key=rank))
            models+=1
            L,R,starts,h=tables(seq)
            best=min(best,h)
            if not starts:
                exact(seq)
                return "WITNESS",models,clauses,best
            rng.shuffle(starts)
            starts=sorted(starts[:64],key=lambda ij:ij[1]-ij[0])[:16]
            for i,j in starts:
                path=[i,j]
                for t in range(21,0,-1):
                    if t%2:
                        opts=[u for u in range(i+1,j) if R[u][j]>=t+1]
                        i=rng.choice(opts); path.append(i)
                    else:
                        opts=[u for u in range(i+1,j) if L[i][u]>=t+1]
                        j=rng.choice(opts); path.append(j)
                s=[seq[u] for u in sorted(path)]
                cl=block(s)
                sol.add_clause(cl)
                clauses+=1
                if not cl: return "UNSAT",models,clauses,best
    return "UNKNOWN",models,clauses,best

start=monotonic()
jobs=[(c,h,g) for c in cuts for h,g in profiles(c)]
unknown=[]
done=[]
for idx,(cut,head,groups) in enumerate(jobs):
    budget=max(0.1,(start+255-monotonic())/(len(jobs)-idx))
    status,m,b,best=trial(groups,monotonic()+min(16,budget))
    print(cut,head,status,"models",m,"clauses",b,"best",best,flush=True)
    if status=="WITNESS": break
    (done if status=="UNSAT" else unknown).append((cut,head))
print("profile totals",len(done),"UNSAT;",len(unknown),"unresolved of",len(jobs),
      "\nunresolved",unknown,flush=True)
```
