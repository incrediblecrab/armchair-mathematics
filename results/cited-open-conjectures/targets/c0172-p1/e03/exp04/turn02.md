```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pysat.solvers import Minisat22

C = range(4)
inner = tuple(range(9))
rim = tuple(range(9,21))
band = []
i = o = 0
for step in "IOIOIOO"*3:
    a, b = inner[i%9], rim[o%12]
    if step == "I":
        i += 1
        band.append((a,inner[i%9],b))
    else:
        o += 1
        band.append((a,b,rim[o%12]))
assert (i,o) == (9,12)

def edges(faces):
    return {tuple(sorted(e)) for f in faces for e in combinations(f,2)}

BE = edges(band)
def neighbors(E,v):
    return [b if a==v else a for a,b in E if v in (a,b)]

def words(w=(0,1)):
    if len(w)==9:
        if w[-1]!=w[0]:
            yield w
        return
    for a in range(min(3,max(w)+1)+1):
        if a!=w[-1]:
            yield from words(w+(a,))

W = list(words())
assert len(W)==820
def x(v,a):
    return 4*v+a+1

# Sufficient certificate robust to arbitrary cap-face guards: all band
# triangles rainbow, and inner vertices already satisfied without diagonals.
def solver(phase):
    clauses=[]
    E=set(BE)
    for j in range(6):
        E.add((21+j,21+(j+1)%6))
        for t in range(3):
            E.add((rim[(phase+2*j+t)%12],21+j))
    for v in range(27):
        clauses.append([x(v,a) for a in C])
        clauses.extend([-x(v,a),-x(v,b)] for a,b in combinations(C,2))
    for v,u in E:
        clauses.extend([-x(v,a),-x(u,a)] for a in C)
    for v in inner:
        N=neighbors(BE,v)
        for A in combinations(C,min(3,len(N))-1):
            clauses.append([x(u,a) for u in N for a in C if a not in A])
    return Minisat22(bootstrap_with=clauses)

M=[{},{}]
for s in (0,1):
    with solver(s) as sat:
        for w in W:
            if sat.solve(assumptions=[x(i,a) for i,a in enumerate(w)]):
                pos=set(sat.get_model())
                M[s][w]=tuple(next(a for a in C if x(v,a) in pos) for v in range(27))

print("nine-cycle boundary orbits: (number of colors, even accepted, odd accepted) -> count")
print(sorted(Counter((len(set(w)),w in M[0],w in M[1]) for w in W).items()))

@lru_cache(None)
def triang(a,b):
    if b<=a+1:
        return ((),)
    return tuple(left+right+((a,k,b),)
                 for k in range(a+1,b)
                 for left in triang(a,k) for right in triang(k,b))
T=triang(0,8)
assert len(T)==429 and len(set(T))==429

# Expand each selected certificate to the original graph; the q_j form
# every other outer vertex, not literal edges of a C6 in the final graph.
def verify(TT,s,model,guard_cap):
    faces=list(band)+list(TT)
    guarded=list(faces) if guard_cap else []
    col=list(model[:21])+[0]*12
    for j in range(6):
        a,b,c=(rim[(s+2*j+t)%12] for t in range(3))
        u,v,t=21+2*j,22+2*j,21+(2*j+2)%12
        col[u]=model[21+j]
        faces.extend(((a,b,u),(b,c,u),(c,u,v),(c,v,t)))
        guarded.extend(((a,b,u),(b,c,u)))
    for f in guarded:
        absent=set(C)-{col[z] for z in f}
        assert len(absent)==1
        g=len(col)
        col.append(absent.pop())
        faces.remove(f)
        faces.extend((f[k-1],f[k],g) for k in range(3))
    incidence=Counter(tuple(sorted(e)) for f in faces for e in combinations(f,2))
    boundary={tuple(sorted((21+k,21+(k+1)%12))) for k in range(12)}
    assert {e for e,n in incidence.items() if n==1}==boundary
    assert max(incidence.values())==2 and len(col)-len(incidence)+len(faces)==1
    N=[set() for _ in col]
    for a,b in incidence:
        N[a].add(b)
        N[b].add(a)
    seen=[len({col[u] for u in n}) for n in N]
    assert all(t>=min(3,len(n)) for t,n in zip(seen,N))
    return ''.join(map(str,col)),dict(sorted(Counter(seen).items()))

counts=[[],[]]
both=[]
missing=[]
worst=[None,None]
for TT in T:
    D=edges(TT)-BE
    P=[w for w in W if all(w[a]!=w[b] for a,b in D)]
    B=[{w for w in P if w in m} for m in M]
    both.append(len(B[0]&B[1]))
    for s in (0,1):
        n=len(B[s])
        counts[s].append(n)
        if not n:
            missing.append((s,TT))
            continue
        w=min(B[s])
        plain=verify(TT,s,M[s][w],False)
        marked=verify(TT,s,M[s][w],True)
        if worst[s] is None or n<worst[s][0]:
            worst[s]=(n,TT,w,plain,marked)
for s in (0,1):
    print("phase",s,"#triangulations by number of robust inner-word orbits:",sorted(Counter(counts[s]).items()))
    print("minimum positive case: count, triangles, inner word, unguarded/fully guarded witnesses:",worst[s])
print("orbits working in both phases per triangulation, range:",min(both),max(both))
print("triangulation/phase pairs lacking this sufficient certificate:",len(missing),"first:",missing[:2])
```
