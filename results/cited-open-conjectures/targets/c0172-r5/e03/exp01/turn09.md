```python
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, product
from pysat.solvers import Solver

def edge(i,j):
    i,j = sorted((i,j))
    return 1 << (j*(j-1)//2+i)

@cache
def relabel(g,L):
    return sum(edge(L[i],L[j]) for j in range(len(L)) for i in range(j) if g&edge(i,j))

@cache
def disks(b,t):
    if b==2:
        return (1,) if not t else ()
    root=edge(0,b-1)
    out=[g|root for g in disks(b+1,t-1) if not g&root] if t else []
    for k in range(1,b-1):
        for u in range(t+1):
            L=tuple(range(k+1))+tuple(range(b,b+u))
            R=tuple(range(k,b))+tuple(range(b+u,b+t))
            A=[relabel(g,L) for g in disks(k+1,u)]
            B=[relabel(g,R) for g in disks(b-k,t-u)]
            out.extend(x|y|root for x in A for y in B)
    return tuple(out)

@cache
def layout(b,t):
    d=b-5+t
    M=[]
    for i in range(3):
        j=(i+1)%3
        u=7+d*i
        M.append((0,1+2*i,2+2*i,*range(u,u+b-5),2+2*j,1+2*j,
                  *range(u+b-5,u+d)))
    pairs=[tuple((L[i],L[j]) for L in M) for j in range(b+t) for i in range(j)]
    return 7+3*d,pairs

def assemble(b,t,g):
    n,pairs=layout(b,t)
    N=[0]*n
    while g:
        bit=g&-g
        g-=bit
        for v,w in pairs[bit.bit_length()-1]:
            N[v]|=1<<w
            N[w]|=1<<v
    assert sum(x.bit_count() for x in N)==2*(3*n-3-3*(b-4))
    return N

def vertices(mask):
    while mask:
        bit=mask&-mask
        mask-=bit
        yield bit.bit_length()-1

def var(v,a):
    return 4*v+a+1

@cache
def base(n):
    C=[(var(0,0),)]
    for v in range(n):
        X=tuple(var(v,a) for a in range(4))
        C.append(X)
        C.extend((-x,-y) for x,y in combinations(X,2))
    distinct,mixed=4*n+1,4*n+2
    for a in range(4):
        X=tuple(var(v,a) for v in (1,3,5))
        C.extend((-distinct,-x,-y) for x,y in combinations(X,2))
        C.append((-mixed,*(-x for x in X)))
    return C,distinct,mixed

@lru_cache(maxsize=16384)
def neighborhood(mask):
    N=tuple(vertices(mask))
    r=min(3,len(N))
    # A deficient palette is contained in some (r-1)-subset of the four colors.
    return tuple(tuple(var(w,a) for w in N for a in range(4) if a not in P)
                 for P in combinations(range(4),r-1)) if r else ()

def test(N):
    C,distinct,mixed=base(len(N))
    with Solver(name='g3',bootstrap_with=C) as s:
        for mask in N:
            for clause in neighborhood(mask):
                s.add_clause(clause)
        for k,assumptions in ((3,[distinct]),(2,[mixed]),(1,[])):
            if s.solve(assumptions=assumptions):
                model=set(s.get_model())
                X=tuple(next(a for a in range(4) if var(v,a) in model) for v in range(len(N)))
                seen=tuple(len({X[w] for w in vertices(mask)}) for mask in N)
                assert len({X[1],X[3],X[5]})==k
                assert all(z>=min(3,mask.bit_count()) for z,mask in zip(seen,N))
                return k,X,seen
    return 0,(),()

# Independent of table domination and mask joins: solve each simple
# constant-sector cyclic triple directly on its assembled neighborhoods.
hist=Counter()
tight=[]
unsat=[]
for b,t in product((5,6,7),range(4)):
    H=Counter()
    for g in disks(b,t):
        if g&edge(0,2) and g&edge(0,b-2):
            continue
        N=assemble(b,t,g)
        k,X,S=test(N)
        H[k]+=1
        if k==1:
            tight.append((len(N),b,t,g,X,S))
        if not k:
            unsat.append((b,t,g))
    hist.update(H)
    print("arc/interiors",b-4,t,"counts by maximum middle diversity 0,1,2,3:",
          [H[k] for k in range(4)],flush=True)
print("simple constant triples",sum(hist.values()),"totals 0,1,2,3:",[hist[k] for k in range(4)])
print("unrestricted UNSAT:",unsat)
if tight:
    n,b,t,g,X,S=min(tight)
    print("smallest all-middles-forced-equal triple: n,b,t,g",n,b,t,g)
    print("sector edges",[(i,j) for j in range(b+t) for i in range(j) if g&edge(i,j)])
    print("verified coloring",''.join(map(str,X)),"open-neighborhood color counts",S)
    print("assembled neighborhoods",[tuple(vertices(mask)) for mask in assemble(b,t,g)])
```
