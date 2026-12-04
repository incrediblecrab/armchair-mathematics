```python
from itertools import combinations
from functools import cmp_to_key, cache
from time import monotonic
from pysat.solvers import Solver

def run(t, seconds):
    start = monotonic()
    q = 2*t+1
    w = [a for a in range(8) for _ in range(1 if a in (2,5,7) else t)]
    n = len(w)
    ids = [[i for i in range(n) if w[i] == a] for a in range(8)]
    def blue(a,b): return (a-b)%8 in (0,1,2,6,7)
    Cs = [tuple((a+j)%8 for j in range(3)) for a in range(8)]
    Cs = [C for C in Cs if sum(len(ids[a]) for a in C)==q]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    with Solver(name='cadical195') as S:
        put = S.add_clause
        put([1])
        def add(*c):
            if 1 not in c: put([x for x in c if x != -1])
        lt = [[-1]*n for _ in w]
        for x,y in combinations(range(n),2):
            u = 1 if w[x]==w[y] else var()
            lt[x][y],lt[y][x] = u,-u
        for a,b in combinations(range(8),2):
            for x in ids[a]:
                for y,z in zip(ids[b],ids[b][1:]):
                    add(-lt[x][y],lt[x][z])
            for y in ids[b]:
                for x,z in zip(ids[a],ids[a][1:]):
                    add(-lt[z][y],lt[x][y])
        for a,b,c in combinations(range(8),3):
            for x in ids[a]:
                for y in ids[b]:
                    for z in ids[c]:
                        put([-lt[x][y],-lt[y][z],lt[x][z]])
                        put([lt[x][y],lt[y][z],-lt[x][z]])
        add(lt[ids[5][0]][ids[7][0]])
        def ge(A,k): return 1 if k<=0 else A[k-1] if k<=len(A) else -1
        def merge(A,B):
            C = [var() for _ in range(len(A)+len(B))]
            for i in range(len(A)+1):
                for j in range(len(B)+1):
                    if i+j: add(-ge(A,i),-ge(B,j),ge(C,i+j))
                    if i+j<len(C): add(ge(A,i+1),ge(B,j+1),-ge(C,i+j+1))
            return C
        F = []
        paircache = {}
        for C in Cs:
            a,b = sorted(c for c in C if len(ids[c])==t)
            s, = [c for c in C if len(ids[c])==1]
            if (a,b) not in paircache:
                paircache[a,b] = [merge([lt[u][v] for u in ids[a] if u!=v],
                                        [lt[u][v] for u in ids[b] if u!=v])
                                  for v in range(n)]
            f = [merge(A,[lt[ids[s][0]][v]]) if w[v]!=s else A
                 for v,A in enumerate(paircache[a,b])]
            F.append(f)
            at = {a:[var() for _ in range(q)] for a in C}
            for k in range(q):
                for c,d in combinations(C,2): put([-at[c][k],-at[d][k]])
                for c in C:
                    for v in ids[c]:
                        add(-ge(f[v],k),ge(f[v],k+1),at[c][k])
            # For x in gap p of C, determine its AP-neighbours on C+x
            # directly from the path traversal, without any rank-sum shortcut.
            for p in range(q+1):
                seq = [i//2 if i%2==0 else q-i//2 for i in range(q+1)]
                h = seq.index(p)
                js = [seq[k] for k in (h-1,h+1) if 0<=k<=q]
                ks = [j-(j>p) for j in js]
                for a in range(8):
                    if a in C: continue
                    red = [at[c][k] for c in C if not blue(c,a) for k in ks]
                    if len(red)==len(C)*len(ks): continue
                    for x in ids[a]:
                        add(-ge(f[x],p),ge(f[x],p+1),*red)

        # Lazy, rank-generalized blocks. For each model try all blue
        # pivots x<y, using C for the outside and D for the inside.
        # The block applies to any order meeting just five inequalities.
        count = [0,0,0]
        learned = set()
        def learn(c,kind):
            key = tuple(sorted(set(x for x in c if x!=-1)))
            assert 1 not in key
            if key not in learned:
                learned.add(key)
                put(list(key))
                count[kind] += 1
        models = 0
        while monotonic()-start < seconds:
            S.conf_budget(1600)
            res = S.solve_limited()
            if res is None: continue
            if res is False:
                print("UNSAT", t, "models",models,"even/odd/path blocks",count,
                      "conflicts",S.accum_stats()['conflicts'],"s",round(monotonic()-start,1),flush=True)
                return False
            models += 1
            model = set(S.get_model())
            order = sorted(range(n),key=cmp_to_key(lambda i,j:0 if i==j else -1 if lt[i][j] in model else 1))
            rank = []
            for C in Cs:
                f = [0]*n
                k = 0
                for x in order:
                    f[x] = k
                    k += w[x] in C
                rank.append(f)
            before = len(learned)
            for x,y in combinations(order,2):
                if not blue(w[x],w[y]): continue
                for side in (0,1):
                    first,last = (x,y) if not side else (y,x)
                    for ci,C in enumerate(Cs):
                        if w[first] not in C: continue
                        fc = rank[ci]
                        maxh = min(fc[x]+1-side,q-fc[y]-(w[y] in C)+1)
                        if maxh<1: continue
                        for di,D in enumerate(Cs):
                            if w[last] not in D: continue
                            fd = rank[di]
                            X = int(w[x] in D)
                            inside = fd[y]-fd[x]-X
                            minh = max(1,(q+2-side-inside)//2)
                            if minh>maxh: continue
                            # Sample the boundary and midpoint thresholds:
                            # every added clause by itself is sound.
                            for h in {minh,(minh+maxh)//2,maxh}:
                                g = [-lt[x][y],-ge(F[ci][x],h-1+side),
                                     ge(F[ci][y],q-int(w[y] in C)-h+2)]
                                need = q+1-(2*h+side)
                                if need<=0:
                                    learn(g,side)
                                else:
                                    for r in {fd[x],fd[y]-need-X}:
                                        learn(g+[ge(F[di][x],r+1),-ge(F[di][y],r+need+X)],side)
            if len(learned)!=before: continue
            a = [w[x] for x in order]
            @cache
            def path(i,j,side):
                if side==0:
                    return max([(i,)]+[(i,)+path(i+1,k,1) for k in range(i+1,j+1)
                                       if blue(a[i],a[k])],key=len)
                return max([(j,)]+[(j,)+path(k,j-1,0) for k in range(i,j)
                                   if blue(a[k],a[j])],key=len)
            p = max((path(i,n-1,0) for i in range(n)),key=len)
            path.cache_clear()
            if len(p)<=q:
                L = [[1]*n for _ in a]
                R = [[1]*n for _ in a]
                for i in reversed(range(n)):
                    for j in range(i+1,n):
                        e = blue(a[i],a[j])
                        L[i][j] = max(L[i][j-1],1+R[i+1][j] if e else 1)
                        R[i][j] = max(R[i+1][j],1+L[i][j-1] if e else 1)
                exact = max(row[-1] for row in L)
                red = sum(not any(blue(a[i],a[j]) for i,j in combinations(T,2))
                          for T in combinations(range(n),3))
                assert len(p)==exact==q and red==0
                print("SURVIVOR",t,''.join(map(str,a)),exact,red,flush=True)
                return True
            for z in range(0,len(p)-q,2):
                v = [order[i] for i in sorted(p[z:z+q+1])]
                learn([-lt[x][y] for x,y in zip(v,v[1:])],2)
        print("OPEN",t,"models",models,"even/odd/path blocks",count,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        return False

for t,budget in [(9,28),(10,32),(11,38),(12,42),(14,48),(16,62)]:
    if run(t,budget): break
```
