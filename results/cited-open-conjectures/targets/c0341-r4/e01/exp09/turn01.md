```python
from collections import Counter, deque
from itertools import combinations
from pysat.solvers import Solver

# A pinwheel consists of a b-by-a rectangle and its three quarter-turns
# in a 6-by-6 square, b=6-a. Each hole gets one antipodal boundary chord.
def pinwheel(a, gap, repetitions, slots):
    b, period = 6-a, 6+gap
    W, H = repetitions*period, 6+2*gap
    V = {(x,y) for x in range(W) for y in range(H+1)}
    edge = lambda u,v: tuple(sorted((u,v)))
    E = {edge((x,y),((x+1)%W,y)) for x,y in V}
    E.update(edge((x,y),(x,y+1)) for x,y in V if y<H)
    rim = ([(x,0) for x in range(b)] + [(b,y) for y in range(a)] +
           [(x,a) for x in range(b,0,-1)] + [(0,y) for y in range(a,0,-1)])
    chords = set()
    for t in range(repetitions):
        for j,i in enumerate(slots):
            def f(x,y):
                for _ in range(j):
                    x,y = 6-y,x
                return ((t*period+x)%W,y+gap)
            for x in range(1,b):
                for y in range(1,a):
                    V.remove(f(x,y))
            for x in range(b):
                for y in range(1,a):
                    E.discard(edge(f(x,y),f(x+1,y)))
            for x in range(1,b):
                for y in range(a):
                    E.discard(edge(f(x,y),f(x,y+1)))
            chords.add(edge(f(*rim[i]),f(*rim[i+6])))
    E.update(chords)
    vertices = sorted(V)
    idx = {v:i for i,v in enumerate(vertices)}
    edges = sorted((idx[u],idx[v]) for u,v in E)
    assert all(u != v for u,v in edges) and len(chords)==4*repetitions
    return vertices,edges

def odd_girth(n,E):
    adj = [[] for _ in range(n)]
    for u,v in E:
        adj[u].append(v); adj[v].append(u)
    best = n+1
    for s in range(n):
        d = [-1]*n
        d[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            if 2*d[u]+1 >= best:
                break
            for v in adj[u]:
                if d[v]<0:
                    d[v]=d[u]+1
                    q.append(v)
                elif d[v]==d[u]:
                    best=min(best,2*d[u]+1)
    return best if best<=n else None

def color(n,E,cycle):
    q,b = (7,1) if cycle else (5,2)
    var = lambda u,i: 1+q*u+i
    C = []
    for u in range(n):
        row = [var(u,i) for i in range(q)]
        C.extend(combinations(row,q-b+1))
        if cycle:
            C.extend((-x,-y) for x,y in combinations(row,2))
    for u,v in E:
        for i in range(q):
            if cycle:
                C.append((-var(u,i),var(v,(i-1)%q),var(v,(i+1)%q)))
            else:
                C.append((-var(u,i),-var(v,i)))
    u,v = E[0]
    for w,start in [(u,0),(v,b)]:
        for i in range(q):
            C.append((var(w,i) if start<=i<start+b else -var(w,i),))
    with Solver(name='g4',bootstrap_with=C) as S:
        S.conf_budget(1800)
        ans = S.solve_limited()
        if ans is not True:
            return ('unsat' if ans is False else 'budget'),None
        positive = set(x for x in S.get_model() if x>0)
    P = [tuple(i for i in range(q) if var(w,i) in positive)[:b] for w in range(n)]
    assert all(len(p)==b for p in P)
    if cycle:
        assert all((P[u][0]-P[v][0])%7 in (1,6) for u,v in E)
    else:
        assert all(set(P[u]).isdisjoint(P[v]) for u,v in E)
    return 'yes',P

tot = Counter()
hard = []
example = None
for a in (2,3,1):
    for gap in (0,1):
        for r in (1,2,3):
            tally = Counter()
            patterns = [(i,)*4 for i in range(6)]
            patterns += [(0,2,4,0),(1,3,5,1),(0,1,2,3),(0,3,0,3)]
            for slots in patterns:
                V,E = pinwheel(a,gap,r,slots)
                og = odd_girth(len(V),E)
                if og != 7:
                    stat = 'og='+str(og)
                else:
                    c,P = color(len(V),E,True)
                    if c=='yes':
                        stat='C7'
                        if example is None and r==2 and gap==0:
                            example=(a,gap,r,slots,len(V),len(E),''.join(str(p[0]) for p in P))
                    else:
                        f,P = color(len(V),E,False)
                        stat='C7:'+c+',5:2:'+f
                        hard.append((f,c,a,gap,r,slots,len(V),len(E)))
                tally[stat]+=1
            tot.update(tally)
            print((a,gap,r),dict(tally),flush=True)
print('totals',dict(tot))
print('first exceptions, prioritizing missing (5:2) certificates',
      sorted(hard,key=lambda z:(z[0]=='yes',z[1]!='unsat',z[6]))[:20])
print('example C7 certificate, vertex order lexicographic (x,y):',example)
```
