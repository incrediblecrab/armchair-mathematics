```python
from itertools import combinations
from functools import cmp_to_key, cache
from time import monotonic
from pysat.solvers import Solver

def run(t, seconds):
    start = monotonic()
    q = 2*t+1
    core = (0,1,3,4,6)
    w = [a for a in range(8) for _ in range(t if a in core else 1)]
    n = len(w)
    ids = [[x for x in range(n) if w[x]==a] for a in range(8)]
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
            if 1 not in c: put([x for x in c if x!=-1])
        lt = [[-1]*n for _ in w]
        for x,y in combinations(range(n),2):
            u = 1 if w[x]==w[y] else var()
            lt[x][y],lt[y][x] = u,-u
        for x,y,z in combinations(range(n),3):
            add(-lt[x][y],-lt[y][z],lt[x][z])
            add(lt[x][y],lt[y][z],-lt[x][z])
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
        pc = {}
        for C in Cs:
            a,b = sorted(c for c in C if c in core)
            s, = [c for c in C if c not in core]
            if (a,b) not in pc:
                pc[a,b] = [merge([lt[u][v] for u in ids[a] if u!=v],
                                 [lt[u][v] for u in ids[b] if u!=v]) for v in range(n)]
            f = [merge(A,[lt[ids[s][0]][v]]) if w[v]!=s else A
                 for v,A in enumerate(pc[a,b])]
            F.append(f)
            at = {a:[var() for _ in range(q)] for a in C}
            for k in range(q):
                for c,d in combinations(C,2): put([-at[c][k],-at[d][k]])
                for c in C:
                    for v in ids[c]:
                        add(-ge(f[v],k),ge(f[v],k+1),at[c][k])
            seq = [i//2 if i%2==0 else q-i//2 for i in range(q+1)]
            for p in range(q+1):
                h = seq.index(p)
                js = [seq[k] for k in (h-1,h+1) if 0<=k<=q]
                ks = [j-int(j>p) for j in js]
                for a in range(8):
                    if a in C or all(not blue(a,c) for c in C): continue
                    red = [at[c][k] for c in C if not blue(c,a) for k in ks]
                    for x in ids[a]: add(-ge(f[x],p),ge(f[x],p+1),*red)

        models = ordinary = rich = full = 0
        learned = set()
        def learn(cl):
            key = tuple(sorted({u for u in cl if u!=-1}))
            assert 1 not in key and not any(u in model for u in key)
            if key in learned: return 0
            put(list(key))
            learned.add(key)
            return 1

        while monotonic()-start<seconds:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",t,"models",models,"ordinary/rich/full",ordinary,rich,full,
                      "conflicts",S.accum_stats()['conflicts'],"s",round(monotonic()-start,1),flush=True)
                return False
            models+=1
            model=set(S.get_model())
            order=sorted(range(n),key=cmp_to_key(lambda x,y:0 if x==y else -1 if lt[x][y] in model else 1))
            a=[w[v] for v in order]
            f = []
            prev = []
            nxt = []
            for C in Cs:
                hits=[i for i in range(n) if a[i] in C]
                f.append([sum(k<i for k in hits) for i in range(n)])
                prev.append([[max((k for k in hits if k<i and blue(b,a[k])),default=-1)
                              for i in range(n)] for b in range(8)])
                nxt.append([[min((k for k in hits if k>i and blue(b,a[k])),default=n)
                             for i in range(n)] for b in range(8)])
            def le(i,j):
                return -lt[order[i]][order[j]]
            def bound(ci,i,h):
                return ge(F[ci][order[i]],h)
            before=len(learned)
            for i,j in combinations(range(n),2):
                if not blue(a[i],a[j]): continue
                for side in (0,1):
                    # Prefix uses two exterior ends in C per pair except
                    # for the pivot. Boundaries lo and hi can be moved to
                    # a blue connector if the pivot itself is outside C.
                    prefixes = []
                    for ci,C in enumerate(Cs):
                        lo,hi=i,j
                        rel = []
                        lbonus,rbonus=1-side,1-int(a[j] in C)
                        if side and a[j] not in C:
                            lo=prev[ci][a[j]][i]
                            if lo<0: continue
                            lbonus=1
                            rel.append(le(lo,i))
                        if not side and a[i] not in C:
                            hi=nxt[ci][a[i]][j]
                            if hi>=n: continue
                            rbonus=1
                            rel.append(le(j,hi))
                        hmax=min(f[ci][lo]+lbonus,q-f[ci][hi]+rbonus)
                        if hmax>=1:
                            prefixes.append((ci,lo,hi,lbonus,rbonus,hmax,rel))
                    for di,D in enumerate(Cs):
                        lo,hi=i,j
                        rel=[]
                        if side and a[i] not in D:
                            hi=prev[di][a[i]][j]
                            if hi<=i: continue
                            rel.extend((le(i,hi),le(hi,j)))
                        if not side and a[j] not in D:
                            lo=nxt[di][a[j]][i]
                            if lo>=j: continue
                            rel.extend((le(i,lo),le(lo,j)))
                        # f(hi)-f(lo) counts [lo,hi); drop i if it is
                        # included and add hi if it is an actual connector.
                        bonus=int(hi!=j)-int(lo==i and a[i] in D)
                        inside=f[di][hi]-f[di][lo]+bonus
                        hmin=max(1,(q+2-side-inside)//2)
                        for ci,u,v,lb,rb,hmax,extra in prefixes:
                            if hmin>hmax: continue
                            for h in {hmin,hmax}:
                                g=[le(i,j),*extra,-bound(ci,u,h-lb),bound(ci,v,q+rb-h+1)]
                                need=q+1-2*h-side
                                isrich=bool(extra)
                                if need<=0:
                                    gained=learn(g)
                                else:
                                    isrich |= bool(rel)
                                    r=f[di][lo]
                                    gained=learn(g+rel+[bound(di,lo,r+1),-bound(di,hi,r+need-bonus)])
                                if isrich: rich+=gained
                                else: ordinary+=gained
            if len(learned)>before: continue
            @cache
            def path(i,j,left):
                if left:
                    return max([(i,)]+[(i,)+path(i+1,k,False) for k in range(i+1,j+1)
                                       if blue(a[i],a[k])],key=len)
                return max([(j,)]+[(j,)+path(k,j-1,True) for k in range(i,j)
                                   if blue(a[k],a[j])],key=len)
            p=max((path(i,n-1,True) for i in range(n)),key=len)
            path.cache_clear()
            if len(p)<=q:
                L=[[1]*n for _ in w]
                R=[[1]*n for _ in w]
                for i in reversed(range(n)):
                    for j in range(i+1,n):
                        e=blue(a[i],a[j])
                        L[i][j]=max(L[i][j-1],1+R[i+1][j] if e else 1)
                        R[i][j]=max(R[i+1][j],1+L[i][j-1] if e else 1)
                exact=max(row[-1] for row in L)
                red=sum(not any(blue(a[i],a[j]) for i,j in combinations(T,2))
                        for T in combinations(range(n),3))
                assert exact==len(p)==q and red==0
                print("SURVIVOR",t,''.join(map(str,a)),exact,red,flush=True)
                return True
            for z in range(0,len(p)-q,2):
                v=sorted(p[z:z+q+1])
                full+=learn([le(i,j) for i,j in zip(v,v[1:])])
        print("OPEN",t,"models",models,"ordinary/rich/full",ordinary,rich,full,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        return False

for t,b in ((10,25),(13,58),(14,80),(15,95)):
    if run(t,b): break
```
