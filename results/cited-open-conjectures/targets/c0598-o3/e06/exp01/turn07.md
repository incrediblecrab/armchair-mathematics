```python
from itertools import combinations
from collections import Counter
import numpy as np
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def bank(m,drop):
    omit = {(i,i+1) for i in range(0,m-1,2)} if drop else set()
    P = [p for p in combinations(range(m),2) if p not in omit]
    return [sum(1<<j for j,y in enumerate(P) if not set(x).intersection(y)) for x in P]

def analyze(name,g):
    n=len(g)
    f=(1<<n)-1
    N=[t|1<<i for i,t in enumerate(g)]
    # For paths in Q store (used vertices, their closed neighborhood, marked end).
    P=[[(0,0,0)]]+[[] for _ in range(6)]
    def dfs(v,u,b,r,av,k):
        P[k].append((u,b,r))
        if k<6:
            for w in bits(av & g[v]):
                dfs(w,u|1<<w,b|N[w],r,av & ~N[v],k+1)
    for i in range(n):
        dfs(i,1<<i,N[i],1<<i,f^(1<<i),1)
    assert not P[6]
    def forests(total, left):
        for u,b,r in P[left]:
            for v,_,s in P[total-left]:
                if not b&v:
                    yield u|v,r,s

    # An induced P6 through a single new guard splits at the guard into
    # anticomplete paths; with two adjacent guards they are consecutive.
    T=np.arange(f+1,dtype=np.int32)
    keep=np.ones(len(T),dtype=bool)
    for u,r in {(u,r|s) for k in range(3) for u,r,s in forests(5,k)}:
        keep &= (T & u)!=r

    def point_or_trace(masks):
        X=np.tile(np.array([f^v for v in N],dtype=np.int32),(len(masks),1))
        while True:
            R=np.zeros_like(X)
            for i,h in enumerate(N):
                z=X & h
                R |= (((z & (z-1))!=0) & ((z & ~masks[:,None])!=0)).astype(np.int32)<<i
            Y=X.copy()
            for i,h in enumerate(N):
                Y[:,i] &= np.bitwise_and.reduce(R[:,list(bits(h))],axis=1)
            if np.array_equal(X,Y):
                return np.any(X!=0,axis=1)
            X=Y
    # A pair may target any given vertex, since D dominates Q and the
    # cross-join allows arbitrary simultaneous switches. Test every union,
    # including unions which need not themselves be legal single traces.
    live=np.concatenate([point_or_trace(a) for a in np.array_split(T,max(1,len(T)//2048))])
    S=T[keep & live]
    m=len(S)
    two=set().union(*(set(forests(4,k)) for k in range(5)))
    allowed=np.zeros((m,m),dtype=bool)
    for i,t in enumerate(map(int,S)):
        ok=live[S|t].copy()
        for u,r,s in two:
            if t&u==r:
                ok &= (S & u)!=s
        allowed[i]=ok
    assert np.array_equal(allowed,allowed.T)
    S=list(map(int,S))
    print(name,"Q order/P5/P6",n,len(P[5])//2,len(P[6]),
          "single traces, ordered compatible pairs, both nonblank",
          m,int(allowed.sum()),sum(bool(t and u and allowed[i,j])
                                    for i,t in enumerate(S) for j,u in enumerate(S)),flush=True)
    def fixed(AA,BB):
        targets={a|b for a in AA for b in BB}
        X=[f^v for v in N]
        hist=[]
        while True:
            hist.append(sum(v.bit_count() for v in X))
            R=[]
            for w in X:
                R.append(sum(1<<i for i,h in enumerate(N)
                             if all(w & h & ~target for target in targets)))
            Y=X.copy()
            for x,h in enumerate(N):
                for y in bits(h):
                    Y[x]&=R[y]
            if X==Y:
                return any(X),hist
            X=Y
    for both in (True,False):
        # "both" requires both sides to see Q; the other branch has
        # only a blank B trace. Multiple guards of identical trace need
        # not be distinguished in this relaxed game.
        clauses=[]
        for i in range(m):
            for j in range(m):
                if not allowed[i,j]:
                    clauses.append([-1-i,-1-m-j])
        for x in range(n):
            clauses.append([1+i+offset for i,t in enumerate(S) if t>>x&1
                            for offset in (0,m)])
        clauses.append([1+i for i,t in enumerate(S) if t])
        if both:
            clauses.append([1+m+i for i,t in enumerate(S) if t])
            # Blank traces add no stronger cop challenges on a nonblank side.
            clauses.extend([[-1-i-offset] for i,t in enumerate(S) if not t for offset in (0,m)])
        else:
            clauses.extend([[(-1 if t else 1)*(1+m+i)] for i,t in enumerate(S)])
        tested=0
        with Solver(name='g3',bootstrap_with=clauses) as sol:
            while tested<10000 and sol.solve():
                on={v for v in sol.get_model() if 1<=v<=2*m}
                # Reduce to an inclusion-minimal cover with the side condition.
                for v in sorted(on,reverse=True):
                    c=on-{v}
                    sides=[[S[i] for i in range(m) if 1+i+off in c] for off in (0,m)]
                    if all(sides) and any(sides[0]) and (not both or any(sides[1])):
                        from functools import reduce
                        from operator import or_
                        if reduce(or_,sides[0]+sides[1],0)==f:
                            on=c
                AA=[S[i] for i in range(m) if 1+i in on]
                BB=[S[i] for i in range(m) if 1+m+i in on]
                win,hist=fixed(AA,BB)
                tested+=1
                if win:
                    print("  both_nonblank",both,"RELAXED survivor",AA,BB,
                          "fixed point counts",hist,"covers tested",tested,flush=True)
                    break
                sol.add_clause([-v for v in sorted(on)])
            else:
                status="exhausted" if not sol.solve() else "cap"
                print("  both_nonblank",both,status,"losing covers blocked",tested,flush=True)

for name,g in [
    ("eight-a",[74,21,138,37,98,152,145,100]),
    ("eight-b",[98,133,74,148,104,145,21,42]),
    ("eight-c",[186,185,248,87,79,199,188,103]),
    ("rook",[sum(1<<j for j in range(9) if i!=j and
                  (i//3==j//3 or i%3==j%3)) for i in range(9)]),
    ("Petersen",bank(5,False)),("six-minus-matching",bank(6,True)),
    ("six-full",bank(6,False))]:
    analyze(name,g)
```
