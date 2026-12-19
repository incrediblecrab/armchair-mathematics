```python
from itertools import combinations
from functools import cmp_to_key
from time import monotonic
from importlib.util import find_spec
from ctypes.util import find_library
from pysat.solvers import Solver

print("Exact arithmetic backends:", [(a, bool(find_spec(a))) for a in ('z3','cvc5','ppl','pysmt')],
      "libz3", find_library("z3"), flush=True)

def experiment(t, seconds):
    start = monotonic()
    q = 2*t+1
    core = (0,1,3,4,6)
    w = [a for a in range(8) for _ in range(t if a in core else 1)]
    n = len(w)
    ids = [[i for i in range(n) if w[i]==a] for a in range(8)]
    Csets = [set((a+d)%8 for d in range(3)) for a in range(8)]
    Csets = [C for C in Csets if sum(len(ids[a]) for a in C)==q]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    with Solver(name='cadical195') as S:
        S.add_clause([1])
        def add(*c):
            if 1 not in c: S.add_clause([u for u in c if u!=-1])
        lt = [[-1]*n for _ in w]
        for x,y in combinations(range(n),2):
            u = 1 if w[x]==w[y] else var()
            lt[x][y],lt[y][x] = u,-u
        for x,y,z in combinations(range(n),3):
            add(-lt[x][y],-lt[y][z],lt[x][z])
            add(lt[x][y],lt[y][z],-lt[x][z])
        add(lt[ids[5][0]][ids[7][0]])
        def ge(A,k):
            return 1 if k<=0 else A[k-1] if k<=len(A) else -1
        def merge(A,B):
            C = [var() for _ in range(len(A)+len(B))]
            for i in range(len(A)+1):
                for j in range(len(B)+1):
                    if i+j: add(-ge(A,i),-ge(B,j),ge(C,i+j))
                    if i+j<len(C): add(ge(A,i+1),ge(B,j+1),-ge(C,i+j+1))
            return C
        def blue(x,y):
            return (w[x]-w[y])%8 in (0,1,2,6,7)
        near = set(v for J in ids for v in (J[0],J[-1]))
        singles = {ids[b][0] for b in (2,5,7)}
        def group(x):
            return 's' if x in singles else 'e' if x in near else 'i'
        tags = {}
        def tag(key):
            if key not in tags: tags[key]=var()
            return tags[key]
        ranks = []
        for C in Csets:
            ranks.append([merge(merge(*G[:2]),G[2]) for v in range(n)
                          for G in [sorted(([lt[y][v] for y in ids[b] if y!=v] for b in C),key=len)]])
        for C,F in zip(Csets,ranks):
            for x in range(n):
                if w[x] in C: continue
                choices = []
                for y in range(n):
                    if w[y] not in C or blue(x,y): continue
                    u=var()
                    choices.append(u)
                    for z in (0,1):
                        guard=-lt[x][y] if z else lt[x][y]
                        for r in range(q+1):
                            add(-u,guard,ge(F[x],r+1),ge(F[y],q-z-r))
                            add(-u,guard,-ge(F[x],r),-ge(F[y],q+2-z-r))
                add(-tag('ins:'+group(x)),*choices)

        # For x<y, E is a prefix ending at y with 2h vertices;
        # O ends at x with 2h+1. In both cases the interior is (x,y).
        # The clique used to generate a prefix need not be the clique
        # subsequently used for the suffix.
        for x in range(n):
            for y in range(n):
                if x==y or lt[x][y]==-1 or not blue(x,y): continue
                guard=-lt[x][y]
                cat=''.join(sorted((group(x),group(y))))
                for side in ('E','O'):
                    for h in range(1,t+2):
                        H=var()
                        for C,F in zip(Csets,ranks):
                            X,Y = int(w[x] in C),int(w[y] in C)
                            if side=='E' and X:
                                add(guard,-ge(F[x],h-1),ge(F[y],q-Y-h+2),H)
                            if side=='O' and Y:
                                add(guard,-ge(F[x],h),ge(F[y],q-Y-h+2),H)
                        act=tag(side+':'+cat)
                        m=2*h+(side=='O')
                        if m>q:
                            add(-act,guard,-H)
                        else:
                            for C,F in zip(Csets,ranks):
                                if (w[y] if side=='E' else w[x]) not in C: continue
                                d=q+1-m+int(w[x] in C)
                                for r in range(q+1-d):
                                    add(-act,guard,-H,ge(F[x],r+1),-ge(F[y],r+d))

        def test(name, keys, budget):
            keys=set(keys)
            assumptions=[u if k in keys else -u for k,u in tags.items()]
            end=min(start+seconds,monotonic()+budget)
            while monotonic()<end:
                S.conf_budget(1800)
                res=S.solve_limited(assumptions=assumptions)
                if res is None: continue
                if res is False:
                    used=set(S.get_core() or ())
                    support=sorted(k for k,u in tags.items() if u in used)
                    print(t,name,"UNSAT",support,flush=True)
                    return False
                model=set(S.get_model())
                order=sorted(range(n),key=cmp_to_key(lambda i,j:0 if i==j else -1 if lt[i][j] in model else 1))
                print(t,name,"feasible relaxation",''.join(str(w[i]) for i in order),flush=True)
                return True
            print(t,name,"unknown",flush=True)
        allk=set(tags)
        ins={k for k in allk if k.startswith('ins:')}
        piv=allk-ins
        configs=[
            ('without insertions',piv),
            ('insertions plus singleton pivots',ins|{k for k in piv if k.endswith('ss')}),
            ('extreme pivots only',{k for k in allk if 'i' not in k.split(':')[1]}),
            ('singleton insertions only, all pivots',piv|{'ins:s'}),
            ('all insertions, even pivots',ins|{k for k in piv if k[0]=='E'}),
            ('all insertions, odd pivots',ins|{k for k in piv if k[0]=='O'}),
            ('complete clique obstructions',allk)]
        for label,keys in configs:
            if monotonic()-start>=seconds: break
            test(label,keys,12)
        print("elapsed",t,round(monotonic()-start,1),flush=True)

for t,b in ((3,35),(5,55),(8,70),(10,85)):
    experiment(t,b)
```
