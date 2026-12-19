```python
from itertools import combinations
from functools import cmp_to_key, cache
from time import monotonic
from pysat.solvers import Solver

def blue(a, b):
    return (a-b) % 8 in (0,1,2,6,7)

def search(t, seconds):
    start = monotonic()
    q = 2*t+1
    w = [a for a in range(8) for _ in range(1 if a in (2,5,7) else t)]
    n = len(w)
    ids = [[x for x in range(n) if w[x]==a] for a in range(8)]
    Cs = [tuple((a+j)%8 for j in range(3)) for a in range(8)]
    Cs = [C for C in Cs if sum(len(ids[a]) for a in C)==q]
    nv = 1
    def var():
        nonlocal nv
        nv += 1
        return nv
    seq = [i//2 if i%2==0 else q-i//2 for i in range(q+1)]
    adj = [[] for _ in seq]
    for i,j in zip(seq,seq[1:]):
        adj[i].append(j)
        adj[j].append(i)

    # In a clique of size q, insert outsiders in gaps p,r and omit
    # one clique vertex. Only the neighbours of the outsiders matter.
    @cache
    def patterns(p,r):
        pats = set()
        for skip in range(q):
            x = p-int(skip<p)
            y = r-int(skip<r)+1
            def slots(z):
                out = []
                for i in adj[z]:
                    if i in (x,y): continue
                    k = i-int(x<i)-int(y<i)
                    out.append(k+int(k>=skip))
                return tuple(sorted(out))
            pats.add((y in adj[x],slots(x),slots(y)))
        return sorted(pats)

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
        fs, gaps, redslots, doubles = [], [], [], []
        pc = {}
        for C in Cs:
            a,b = sorted(c for c in C if len(ids[c])==t)
            s, = [c for c in C if len(ids[c])==1]
            if (a,b) not in pc:
                pc[a,b] = [merge([lt[u][v] for u in ids[a] if u!=v],
                                 [lt[u][v] for u in ids[b] if u!=v]) for v in range(n)]
            f = [merge(A,[lt[ids[s][0]][v]]) if w[v]!=s else A
                 for v,A in enumerate(pc[a,b])]
            fs.append(f)
            at = {a:[var() for _ in range(q)] for a in C}
            for k in range(q):
                for c,d in combinations(C,2): put([-at[c][k],-at[d][k]])
                for c in C:
                    for v in ids[c]:
                        add(-ge(f[v],k),ge(f[v],k+1),at[c][k])
            G,red,D = {},{},{}
            for a in range(8):
                if a in C: continue
                A = [c for c in C if not blue(c,a)]
                if len(A)==3: continue
                if len(A)==0: red[a]=[-1]*q
                elif len(A)==1: red[a]=at[A[0]]
                else: red[a]=[-v for v in at[next(c for c in C if c not in A)]]
                G[a] = [var() for _ in range(q+1)]
                if len(ids[a])>=2: D[a] = [var() for _ in range(q+1)]
                for p in range(q+1):
                    for x in ids[a]:
                        add(-ge(f[x],p),ge(f[x],p+1),G[a][p])
                    if a in D:
                        for x,y in zip(ids[a],ids[a][1:]):
                            add(-ge(f[x],p),ge(f[y],p+1),D[a][p])
                    add(-G[a][p],*(red[a][j-int(j>p)] for j in adj[p]))
            gaps.append(G)
            doubles.append(D)
            redslots.append(red)

        models = pairblocks = pathblocks = 0
        learned = set()
        def learn(cl):
            key = tuple(sorted(set(x for x in cl if x!=-1)))
            assert not any(x in model for x in key)
            if key in learned: return 0
            put(list(key))
            learned.add(key)
            return 1
        while monotonic()-start<seconds:
            S.conf_budget(1800)
            res=S.solve_limited()
            if res is None: continue
            if not res:
                print("UNSAT",t,"models",models,"two-outsider/path blocks",pairblocks,pathblocks,
                      "conflicts",S.accum_stats()['conflicts'],"s",round(monotonic()-start,1),flush=True)
                return False
            models+=1
            model=set(S.get_model())
            order=sorted(range(n),key=cmp_to_key(lambda i,j:0 if i==j else -1 if lt[i][j] in model else 1))
            a=[w[v] for v in order]
            before=len(learned)
            for C,G,D,R in zip(Cs,gaps,doubles,redslots):
                pos = []
                k=0
                for c in a:
                    if c in C: k+=1
                    elif c in G: pos.append((k,c))
                for (p,b),(r,c) in set(combinations(pos,2)):
                    if p==r:
                        if b!=c: continue
                        g=[-D[b][p]]
                    else:
                        g=[-G[b][p],-G[c][r]]
                    for joined,I,J in patterns(p,r):
                        if joined and not blue(b,c): continue
                        red=[R[b][i] for i in I]+[R[c][j] for j in J]
                        if not any(z in model for z in red):
                            pairblocks+=learn(g+red)
            if before!=len(learned): continue
            @cache
            def path(i,j,left):
                if left:
                    return max([(i,)]+[(i,)+path(i+1,k,False) for k in range(i+1,j+1)
                                       if blue(a[i],a[k])],key=len)
                return max([(j,)]+[(j,)+path(k,j-1,True) for k in range(i,j)
                                   if blue(a[k],a[j])],key=len)
            P=max((path(i,n-1,True) for i in range(n)),key=len)
            path.cache_clear()
            if len(P)<=q:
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
                assert len(P)==exact==q and red==0
                print("SURVIVOR",t,''.join(map(str,a)),exact,red,flush=True)
                return True
            for z in range(0,len(P)-q,2):
                v=[order[i] for i in sorted(P[z:z+q+1])]
                pathblocks+=learn([-lt[x][y] for x,y in zip(v,v[1:])])
        print("OPEN",t,"models",models,"two-outsider/path blocks",pairblocks,pathblocks,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        return False

for t,b in ((8,20),(12,38),(15,95),(16,100)):
    if search(t,b): break
```
