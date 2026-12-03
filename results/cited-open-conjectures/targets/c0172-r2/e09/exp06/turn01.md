```python
from itertools import combinations
from collections import Counter, defaultdict
from time import monotonic
from pysat.solvers import Solver

def tri(*x):
    return tuple(sorted(x))

F14 = sorted(tri(*f) for f in [
    (0,1,2),(0,1,7),(0,7,6),(0,6,5),(0,5,4),(0,4,3),(0,3,2),
    (1,7,9),(7,6,13),(6,5,12),(5,4,12),(4,3,11),(3,2,11),
    (1,9,8),(7,13,9),(9,13,8),(6,12,10),(6,13,10),(4,12,11),
    (11,12,10),(11,2,10),(13,8,10),(10,8,2),(8,1,2)])
maps = [list(range(14)), [1,0,2]+list(range(14,25)),
        [0,18,1]+list(range(25,36))]
def incidence(F):
    d = defaultdict(list)
    for i,f in enumerate(F):
        for e in combinations(f,2):
            d[e].append(i)
    return d

def sphere(F,n):
    E = incidence(F)
    assert len(set(F)) == len(F) and n-len(E)+len(F) == 2
    assert all(len(j)==2 for j in E.values())
    def connected(adj):
        seen = set()
        todo = [next(iter(adj))]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(adj[v]-seen)
        return seen == set(adj)
    adj = defaultdict(set)
    for u,v in E:
        adj[u].add(v); adj[v].add(u)
    assert len(adj)==n and connected(adj)
    for v in range(n):
        link = defaultdict(set)
        for f in F:
            if v in f:
                a,b = (u for u in f if u!=v)
                link[a].add(b); link[b].add(a)
        assert all(len(s)==2 for s in link.values()) and connected(link)
    return E,adj

_,N14 = sphere(F14,14)
assert {v for v in N14 if len(N14[v])==4} == {3,5,9}
assert [N14[v] for v in (3,5,9)] == [{0,2,4,11},{0,4,6,12},{1,7,8,13}]
F = []
for k,m in enumerate(maps):
    omit = {tri(0,1,2), tri(0,1,7) if k<2 else tri(0,2,3)}
    F.extend(tri(*(m[v] for v in f)) for f in F14 if f not in omit)
F = sorted(F + [tri(0,1,7),tri(0,1,25)])
E,NB = sphere(F,36)
D = {m[v] for m in maps for v in (3,5,9)}
assert all(len(NB[v])==4 for v in D)
print("G14 faces:", F14)
print("B: vertices edges faces",36,len(E),len(F),"distinguished",sorted(D))

def mask(xs):
    return sum(1<<v for v in xs)
def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def X(v,c):
    return 4*v+c+1
C=range(4)
ALL=(1<<36)-1

def certify(H,P,limit):
    faces=[f for j,f in enumerate(F) if j not in H]
    ef=incidence(faces)
    boundary=[e for e,j in ef.items() if len(j)==1]
    bv=Counter(v for e in boundary for v in e)
    assert len(bv)==len(H)+2 and all(d==2 for d in bv.values())
    assert len(ef)==len(E)-len(H)+1 and 36-len(ef)+len(faces)==1
    N=[set() for _ in range(36)]
    for v,w in ef:
        N[v].add(w); N[w].add(v)
    fm=list(map(mask,faces))
    r0=145
    g0=r0+len(faces)
    clauses=[]
    for v in range(36):
        clauses.append([X(v,c) for c in C])
        clauses.extend([-X(v,c),-X(v,d)] for c,d in combinations(C,2))
        t=min(3,len(N[v]))
        for S in combinations(C,t-1):
            clauses.append([-(g0+v)]+[X(w,c) for w in N[v] for c in C if c not in S])
    for j,f in enumerate(faces):
        for v,w in combinations(f,2):
            clauses.extend([-(r0+j),-X(v,c),-X(w,c)] for c in C)
    nodes=covered=leaves=0
    sample=None
    with Solver(name='g3',bootstrap_with=clauses) as s:
        stack=[(mask(P),0)]
        while stack and nodes<limit:
            inside,outside=stack.pop()
            free=ALL^(inside|outside)
            hi=[j for j,f in enumerate(fm) if not f&inside]
            touched=0
            for j in hi:
                if not fm[j]&~outside:
                    touched |= fm[j]
            must=ALL^touched
            a=[r0+j for j in hi]+[g0+v for v in bits(must)]
            nodes+=1
            if s.solve(assumptions=a):
                model={l for l in s.get_model() if l>0}
                col=[next(c for c in C if X(v,c) in model) for v in range(36)]
                assert all(len({col[v] for v in faces[j]})==3 for j in hi)
                assert all(len({col[w] for w in N[v]})>=min(3,len(N[v])) for v in bits(must))
                covered+=1<<free.bit_count()
                leaves+=1
                if nodes==1:
                    sample=''.join(map(str,col))
                continue
            if not free:
                print("EXACT UNSAT", "hole",[F[i] for i in sorted(H)],
                      "U",list(bits(inside)),"guard",[faces[j] for j in hi],flush=True)
                raise SystemExit
            score=Counter()
            for l in s.get_core():
                if r0<=l<g0:
                    score.update(bits(fm[l-r0]&free))
                elif l>=g0:
                    v=l-g0
                    for j in hi:
                        if v in faces[j]:
                            score.update(bits(fm[j]&free))
            b=1<<(score.most_common(1)[0][0] if score else next(bits(free)))
            stack.extend([(inside|b,outside),(inside,outside|b)])
    if not stack:
        assert covered==1<<(36-len(P))
    return not stack,nodes,leaves,covered,sample

seeds=[("ab",(0,1),None)]+[
    ("89."+str(k+1),tri(m[8],m[9]),m[9]) for k,m in enumerate(maps)]
jobs=[]
for name,e,reduced in seeds:
    curr={frozenset(E[e])}
    for size in range(2,6):
        nxt=set()
        for H in sorted(curr,key=lambda h:tuple(sorted(h))):
            used={v for i in H for v in F[i]}
            crossed={edge for edge,fs in E.items() if set(fs)<=H}
            assert crossed & {edge for edge in E if D.intersection(edge)} == (
                {e} if reduced is not None else set())
            if reduced is not None:
                m=next(m for m in maps if m[9]==reduced)
                assert NB[reduced]-{w for edge in crossed if reduced in edge for w in edge if w!=reduced} == {m[1],m[7],m[13]}
            jobs.append((name,size,H))
            if size==5:
                continue
            for i in H:
                for edge in combinations(F[i],2):
                    if D.intersection(edge):
                        continue
                    j=next(j for j in E[edge] if j!=i)
                    if j not in H and len(used.intersection(F[j]))==2:
                        nxt.add(H|{j})
        curr=nxt
print("shallow disks per seed and size:",sorted(Counter((a,b) for a,b,h in jobs).items()),flush=True)
stats=defaultdict(Counter)
for name,size,H in sorted(jobs,key=lambda p:p[1]):
    done,nodes,leaves,cov,col=certify(H,D,128)
    row=stats[name,size]
    row['disks']+=1; row['complete']+=done; row['one_witness']+=(nodes==1 and done)
    row['certified_U']+=cov; row['SAT_calls']+=nodes
    if size==2:
        print("base",name,"hole",[F[i] for i in sorted(H)],"one-witness coloring",col,
              "complete",done,"certified_U",cov,flush=True)
print("P=all nine, interval enumeration:")
for key,row in sorted(stats.items()):
    print(key,dict(row))
for name,size,H in jobs:
    if size==2:
        done,nodes,leaves,cov,col=certify(H,set(),2048)
        print("P=empty base",name,"complete",done,"calls",nodes,"certified_U",cov,
              "of",1<<36,flush=True)
```
