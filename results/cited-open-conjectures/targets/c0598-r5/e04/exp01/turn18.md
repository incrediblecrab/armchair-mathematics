```python
from itertools import combinations, permutations, product
from collections import Counter
from pysat.solvers import Solver

# Exact minimum for TWO possibly different holes in every seed with
# at least two shared C6/P5 vertices. For <=3 added vertices each hole
# uses an old vertex in K, so no separate membership connector is needed.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def first_p6(A):
    def go(v,left,p):
        if len(p)==6:
            return p
        for z in bits(A[v]&left):
            q=go(z,left&~A[v],p+(z,))
            if q:
                return q
    F=(1<<len(A))-1
    for v in range(len(A)):
        q=go(v,F^(1<<v),(v,))
        if q:
            return q

def seeds(o):
    seen=set()
    for pos in combinations(range(5),o):
        for old in permutations((2,3,4),o):
            m=dict(zip(pos,old))
            it=iter(range(6,11-o))
            p=tuple(m[i] if i in m else next(it) for i in range(5))
            if any((abs(i-j)==1)!=(abs(p[i]-p[j])==1)
                   for i,j in combinations(pos,2)):
                continue
            n=11-o
            A=[0]*n
            def join(B,x,y):
                B[x]|=1<<y
                B[y]|=1<<x
            for i in range(6):
                join(A,i,(i+1)%6)
            for x,y in zip(p,p[1:]):
                join(A,x,y)
            free=list(product(range(6,n),sorted(set(range(1,6))-set(old))))
            for f in range(1<<len(free)):
                B=A[:]
                for i in bits(f):
                    join(B,*free[i])
                def word(flip,rev):
                    seq=p[::-1] if rev else p
                    return tuple(32+(6-v if flip else v) if v<6 else
                                 sum(1<<(j-1) for j in range(1,6)
                                     if B[v]>>(6-j if flip else j)&1) for v in seq)
                w=word(False,False)
                if w!=min(word(f,r) for f,r in product(range(2),repeat=2)):
                    continue
                assert w not in seen
                seen.add(w)
                if not first_p6(B):
                    yield w,B,p

def check(A,p,d):
    n=len(A)
    N=n+d
    E={(x,y):i for i,(x,y) in enumerate(
        ((x,y) for y in range(n,N) for x in range(y)),1)}
    def var(x,y):
        return E[min(x,y),max(x,y)]
    cycles=[]
    for u in (3,p[2]):
        V=[v for v in range(n) if v not in (0,1,5,u) and not A[u]>>v&1]+list(range(n,N))
        opts={}
        for k in (4,5,6):
            for T in combinations(V,k):
                for tail in permutations(T[1:]):
                    h=(T[0],)+tail
                    if h[1]>h[-1]:
                        continue
                    L={-var(u,y) for y in h if y>=n}
                    for i,j in combinations(range(k),2):
                        x,y=h[i],h[j]
                        adj=j==i+1 or j-i==k-1
                        if x<n and y<n:
                            if bool(A[x]>>y&1)!=adj:
                                break
                        else:
                            L.add(var(x,y)*(1 if adj else -1))
                    else:
                        opts[tuple(sorted(L))]=h
        if not opts:
            return None
        cycles.append(opts)
    with Solver(name='g3') as sol:
        for i in range(n,N):
            sol.add_clause([-var(0,i)])
        top=len(E)
        for opts in cycles:
            sels=[]
            for lits in opts:
                top+=1
                sels.append(top)
                for lit in lits:
                    sol.add_clause([-top,lit])
            sol.add_clause(sels)
        while sol.solve():
            true=set(sol.get_model())
            B=A[:]+[0]*d
            for (x,y),z in E.items():
                if z in true:
                    B[x]|=1<<y
                    B[y]|=1<<x
            q=first_p6(B)
            if not q:
                hs=[next(h for lits,h in opts.items() if all(z in true for z in lits))
                    for opts in cycles]
                R=((1<<N)-1)&~(B[0]|1)
                K=1<<p[0]
                for _ in range(4):
                    for y in list(bits(K)):
                        K|=R&B[y]
                for u,h in zip((3,p[2]),hs):
                    assert all(K>>v&1 and u!=v and not B[u]>>v&1 for v in h)
                    assert all(bool(B[h[i]]>>h[j]&1)==(j==i+1 or j-i==len(h)-1)
                               for i,j in combinations(range(len(h)),2))
                return hs,tuple(B[n:])
            block=[]
            for i,j in combinations(range(6),2):
                x,y=q[i],q[j]
                if max(x,y)>=n:
                    block.append(var(x,y)*(-1 if j==i+1 else 1))
            assert block
            sol.add_clause(block)

def four_vertex_certificate(A,p):
    # For every seed sent here, exhibit a C4 substituted at a new vertex
    # missing both guards and adjacent to K. Check the full constructed graph.
    n=len(A)
    for m in range(1,1<<n):
        if m&(1|8|(1<<p[2])) or not (m&~35):
            continue
        B=A[:]+[m]*4
        for i in bits(m):
            B[i]|=15<<n
        for i in range(4):
            B[n+i]|=(1<<(n+(i+1)%4))|(1<<(n+(i-1)%4))
        if not first_p6(B):
            return m
    raise AssertionError("no four-vertex certificate")

for o in (3,2):
    hist=Counter()
    examples={}
    for w,A,p in seeds(o):
        for d in (0,1,2,3):
            result=check(A,p,d)
            if result is not None:
                break
        else:
            d=4
            result=four_vertex_certificate(A,p)
        hist[d]+=1
        examples.setdefault(d,(w,p,result))
    assert sum(hist.values())=={3:7,2:446}[o]
    print("C6/P5 overlap",o,"exact minimum additions for the two holes:",sorted(hist.items()),
          "first marked examples:",sorted(examples.items()),flush=True)
```
