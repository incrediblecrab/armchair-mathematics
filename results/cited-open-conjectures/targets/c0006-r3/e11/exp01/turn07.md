```python
from itertools import combinations
from functools import cmp_to_key
from time import monotonic
from pysat.solvers import Solver

def universal(s, h, seconds):
    start = monotonic()
    core = (0,1,3,4,6)
    sym = (2,5,7)
    w = [a for a in range(8) for _ in range(s if a in core else 1)]
    n = len(w)
    q = 2*s+1
    ids = [[i for i in range(n) if w[i]==a] for a in range(8)]
    Cs = [frozenset((a+d)%8 for d in range(3)) for a in range(8)]
    Cs = [C for C in Cs if len(C.intersection(core))==2]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    with Solver(name='cadical195') as S:
        lt = [[0]*n for _ in w]
        nv = 0
        for x,y in combinations(range(n),2):
            nv += 1
            lt[x][y],lt[y][x] = nv,-nv
            if w[x]==w[y]: S.add_clause([nv])
        for x,y,z in combinations(range(n),3):
            S.add_clause([-lt[x][y],-lt[y][z],lt[x][z]])
            S.add_clause([lt[x][y],lt[y][z],-lt[x][z]])
        S.add_clause([lt[ids[5][0]][ids[7][0]]])
        models = 0
        cnt = [0,0,0]
        learned = set()
        while monotonic()-start<seconds:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("ALL t >=",s+1,"EXCLUDED",s,h,"models",models,"blocks",cnt,flush=True)
                return True
            model=set(S.get_model())
            order=sorted(range(n),key=cmp_to_key(lambda x,y: 0 if x==y else -1 if lt[x][y] in model else 1))
            a=[w[x] for x in order]
            J=[[i for i in range(n) if a[i]==c] for c in range(8)]
            models+=1
            before=len(learned)
            def cuts(p, colors):
                rel=[]
                for c in colors:
                    lower=[i for i in J[c] if i<p]
                    upper=[i for i in J[c] if i>p]
                    if lower: rel.append((lower[-1],p))
                    if upper: rel.append((p,upper[0]))
                return rel
            def block(k,rel):
                assert all(i<=j for i,j in rel)
                K=tuple(sorted({-lt[order[i]][order[j]] for i,j in rel if i<j and a[i]!=a[j]}))
                if K not in learned:
                    learned.add(K)
                    S.add_clause(list(K))
                    cnt[k]+=1
            # m=t-s extra copies of each core class lie anywhere in its
            # open guard gap. Bounds below are affine and simultaneous
            # validity is required for every integer m>=1.
            gap={c:(J[c][h-1],J[c][h]) for c in core}
            F=[[sum(a[z] in C for z in range(p)) for p in range(n)] for C in Cs]
            for ci,C in enumerate(Cs):
                f=F[ci]
                for x in range(n):
                    if a[x] in C: continue
                    red=[c for c in C if not blue(c,a[x])]
                    rel=cuts(x,C)
                    ok=True
                    for c in red:
                        signs=[]
                        for y in J[c]:
                            v=f[x]+f[y]+int(x<y)-q
                            low=sum((G<=x)+(G<=y) for d,(g,G) in gap.items() if d in C)-2
                            high=sum((g<x)+(g<y) for d,(g,G) in gap.items() if d in C)-2
                            sign=-1 if high<=0 and v+high<0 else 1 if low>=0 and v+low>1 else 0
                            signs.append(sign)
                            if not sign:
                                ok=False
                                break
                            rel+=cuts(y,C)
                            rel.append((min(x,y),max(x,y)))
                        if not ok: break
                        # The rank sum is nondecreasing along c. Bracket
                        # every unmarked y of red type by two marked ones.
                        if c in core and signs[h-1]!=signs[h]:
                            ok=False
                            break
                    if ok: block(0,rel)

            # Two-clique paths at a marked blue pivot x<y. In every lift
            # the achievable length is min(A,B), each a linear expression
            # in the three zone counts of every letter: <x, (x,y), >y.
            for x,y in combinations(range(n),2):
                if not blue(a[x],a[y]): continue
                zones={}
                for c,(g,G) in gap.items():
                    zones[c]=([0] if g<x else [])+([1] if g<y and G>x else [])+([2] if G>y else [])
                    assert zones[c]
                for side in (0,1):
                    first,last=(x,y) if not side else (y,x)
                    for ci,C in enumerate(Cs):
                        if a[first] not in C: continue
                        fc=F[ci]
                        for di,D in enumerate(Cs):
                            if a[last] not in D: continue
                            fd=F[di]
                            inside=fd[y]-fd[x]-int(a[x] in D)
                            A=2*(fc[x]+1-side)+side+inside-q-1
                            B=2*(q-fc[y]-int(a[y] in C)+1)+side+inside-q-1
                            al=be=-2
                            for c,zz in zones.items():
                                al+=min((2*int(c in C),int(c in D),0)[z] for z in zz)
                                be+=min((0,int(c in D),2*int(c in C))[z] for z in zz)
                            if min(al,be,A+al,B+be)<0: continue
                            block(1+side,[(x,y)]+cuts(x,C|D)+cuts(y,C|D))
            if len(learned)==before:
                print("unblocked projected profile",s,h,''.join(map(str,a)),
                      "models",models,"ins/even/odd",cnt,flush=True)
                return False
        print("budget",s,h,"models",models,"ins/even/odd",cnt,flush=True)
        return False

for s,h,b in [(2,1,24),(3,1,24),(3,2,24),(4,2,35),(5,2,35),(6,3,45),(8,4,65)]:
    if universal(s,h,b): break
```
