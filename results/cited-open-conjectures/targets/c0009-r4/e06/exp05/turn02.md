```python
from itertools import combinations
from functools import lru_cache
from time import monotonic
from pysat.solvers import Solver

def graph(T, A, D):
    codes = [('A',m) for m in A] + [('D',m) for m in D] + [('T',i) for i in range(4)]
    def blue(x,y):
        (s,m),(t,n) = codes[x],codes[y]
        if s == t:
            return s == 'T' and (m,n) in T
        if t == 'T':
            return bool(m & (1<<n))
        return not (m & n)
    return codes, {e for e in combinations(range(22),2) if blue(*e)}

def order_test(T, A, D, budget):
    codes,B = graph(T,A,D)
    n = len(codes)
    red = [[i!=j and tuple(sorted((i,j))) not in B for j in range(n)] for i in range(n)]
    clauses = []
    top = 0
    def new():
        nonlocal top
        top += 1
        return top
    lt = [[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        lt[i][j] = new()
        lt[j][i] = -lt[i][j]
    for i,j,k in combinations(range(n),3):
        clauses.extend(([-lt[i][j],-lt[j][k],lt[i][k]],
                        [lt[i][j],lt[j][k],-lt[i][k]]))

    classes = {}
    for i in range(n):
        nb = tuple(j for j in range(n) if tuple(sorted((i,j))) in B)
        classes.setdefault(nb,[]).append(i)
    for c in classes.values():
        for i,j in zip(c,c[1:]):
            clauses.append([lt[i][j]])
    mids = [c[len(c)//2] for c in classes.values() if len(c)%2]
    if len(mids)>=2:
        clauses.append([lt[mids[0]][mids[1]]])

    # H[u,v,k]: a red zigzag of at least k vertices starts with u,v
    # and thereafter takes alternate extremes strictly inside that edge.
    H = {(u,v,k):new() for u in range(n) for v in range(n) if red[u][v]
         for k in range(3,10)}
    for u,v in ((u,v) for u in range(n) for v in range(n) if red[u][v]):
        for k in range(4,10):
            clauses.append([-H[u,v,k],H[u,v,k-1]])
        for w in range(n):
            if w==u or not red[v][w]:
                continue
            for g in ([-lt[u][w],-lt[w][v]],[-lt[v][w],-lt[w][u]]):
                clauses.append(g+[H[u,v,3]])
                for k in range(3,9):
                    clauses.append(g+[-H[v,w,k],H[u,v,k+1]])
                clauses.append(g+[-H[v,w,9]])

    # If x precedes an entire red nonet Q, its last member must be
    # blue to x; dually its first member must be blue if x follows Q.
    def cliques(cand, prefix):
        if len(prefix)==9:
            yield prefix
            return
        for k,u in enumerate(cand):
            if len(cand)-k < 9-len(prefix):
                break
            yield from cliques([v for v in cand[k+1:] if red[u][v]],prefix+[u])
    nq=0
    for Q in cliques(list(range(n)),[]):
        nq+=1
        for x in set(range(n)).difference(Q):
            good = [i for i in Q if not red[x][i]]
            if not good:
                return ('clique obstruction',nq)
            for q in Q:
                if red[x][q]:
                    clauses.append([lt[y][x] for y in Q]+[lt[q][y] for y in good])
                    clauses.append([lt[x][y] for y in Q]+[lt[y][q] for y in good])
    info=(len(B),nq,len(classes),top,len(clauses))
    with Solver(name='cadical195',bootstrap_with=clauses) as s:
        s.conf_budget(budget)
        result=s.solve_limited()
        if result is not True:
            return info,result,s.accum_stats()['conflicts']
        model=set(s.get_model())
        word=sorted(range(n),key=lambda v:sum(lt[u][v] in model for u in range(n) if u!=v))
        p=(0,9,1,8,2,7,3,6,4,5)
        def count(path):
            return sum(all(red[J[i]][J[j]] for i,j in zip(path,path[1:]))
                       for J in combinations(word,10))
        cert=(count(p),count(tuple(9-i for i in p)),
              sum(all(tuple(sorted(e)) in B for e in combinations(t,2)) for t in combinations(word,3)))
        assert cert==(0,0,0)
        return info,result,[codes[i] for i in word],cert

samples=[
    ('C4',{(0,1),(1,2),(2,3),(0,3)},[0]*5+[2,5,5,8],[0]*5+[2,5,5,8]),
    ('star',{(0,1),(0,2),(0,3)},[0]*5+[1,8,12,14],[0]*5+[1,2,6,14])]
for name,T,A,D in samples:
    t=monotonic()
    print(name,order_test(T,A,D,40000),'seconds',round(monotonic()-t,2),flush=True)
```
