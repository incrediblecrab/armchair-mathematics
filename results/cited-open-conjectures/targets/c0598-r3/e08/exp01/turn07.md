```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import numpy as np
from pysat.solvers import Solver
import time

# Finish the order-23 Delta=10 branch with the two surviving residuals.
# Empty rows are impossible in a minimum graph: N[x] would be contained
# in N[v], so project x to v and guard it after projected capture.
residuals = [
    ((1442,2821,3210,1812,2472,3601,3968,597,91,234,109,118),
     (234,597,725,746,3968,4032)),
    ((682,2437,3594,1301,2472,3601,3968,1107,602,357,236,118),
     (85,106,420,1554,2696,3329)),
]

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def edge(A,i,j):
    A[i]|=1<<j
    A[j]|=1<<i

def build(R,rows):
    A=list(R)+[0]*(len(rows)+1)
    for x,s in enumerate(rows,len(R)+1):
        edge(A,len(R),x)
        for i in bits(s):
            edge(A,i,x)
    return A

def paths(A,k):
    def go(p,blocked):
        if len(p)==k:
            if p[0]<p[-1]: yield p
            return
        i=p[-1]
        for j in bits(A[i]&~blocked):
            yield from go(p+(j,),blocked|A[i]|1<<i)
    for i in range(len(A)):
        yield from go((i,),1<<i)

def comps(A,s):
    while s:
        todo=s&-s
        c=0
        while todo:
            b=todo&-todo
            c|=b
            todo=(todo-b)|(A[b.bit_length()-1]&s&~c)
        yield c
        s &= ~c

def escape(L,H,U,k):
    # Greatest fixed point: cops traverse L, robber traverses H inside U.
    # An empty entry at ANY placement is enough for the roamers to win.
    n=len(L)
    cl=[s|1<<i for i,s in enumerate(L)]
    safe=np.array([U&~s for s in cl],dtype=np.int32)
    T=np.full((n,)*k,U,dtype=np.int32)
    for j in range(k):
        shape=[1]*k
        shape[j]=n
        T &= safe.reshape(shape)
    moves=[list(bits(s)) for s in cl]
    width=max(map(len,moves))
    ix=np.array([m+[m[0]]*(width-len(m)) for m in moves],dtype=np.intp)
    tabs=[]
    for lo in range(0,U.bit_length(),4):
        t=[0]*16
        for s in range(1,16):
            b=s&-s
            i=lo+b.bit_length()-1
            t[s]=t[s-b]|(((H[i]|1<<i)&U) if i<n else 0)
        tabs.append(np.array(t,dtype=np.int32))
    while T.all():
        M=np.zeros_like(T)
        for j,t in enumerate(tabs):
            M|=t[(T>>(4*j))&15]
        for j in range(k):
            M=np.moveaxis(M,j,0)
            M=np.bitwise_and.reduce(M[ix],axis=1)
            M=np.moveaxis(M,0,j)
        W=T&M
        if np.array_equal(T,W):
            return T
        T=W
    return None

def obstruction(L,H):
    n=len(L)
    full=(1<<n)-1
    work=[]
    for h in range(n):
        certain=full&~(H[h]|1<<h)
        for U in comps(H,full&~(L[h]|1<<h)):
            if not (U&certain):
                continue
            if U.bit_count()<10:
                return "small_component"
            work.append((U.bit_count(),U,h))
    checked=set()
    for _,U,h in sorted(work):
        if U not in checked and escape(L,H,U,2) is None:
            return "clearable_component"
        checked.add(U)
    return None

for R,S in residuals:
    pair={}
    for a,b in combinations_with_replacement(S,2):
        A=build(R,(a,b))
        opts=[]
        for e in (0,1):
            if e: edge(A,13,14)
            if (max(map(int.bit_count,A))<=10 and next(paths(A,6),None) is None
                    and escape(A,A,4095,2) is not None):
                opts.append(e)
        pair[a,b]=opts
    counts=Counter()
    examples=[]
    raw=[]
    for rows in combinations_with_replacement(S,10):
        counts["multisets"]+=1
        L=build(R,rows)
        if max(map(int.bit_count,L))>10: continue
        counts["within_residual_degree_cap"]+=1
        H=L[:]
        for i,j in combinations(range(10),2):
            opts=pair[rows[i],rows[j]]
            if not opts: break
            if 1 in opts: edge(H,13+i,13+j)
            if 0 not in opts: edge(L,13+i,13+j)
        else:
            counts["every_pair_viable"]+=1
            if max(map(int.bit_count,L))>10: continue
            counts["forced_degree_OK"]+=1
            raw.append(rows)
            # If forced degrees saturate a vertex, remove its undecided edges.
            for i in range(13,23):
                if L[i].bit_count()==10:
                    for j in list(bits(H[i]&~L[i])):
                        H[i]&=~(1<<j)
                        H[j]&=~(1<<i)
            reason=obstruction(L,H)
            if reason:
                counts[reason]+=1
                continue
            counts["pass_partial_component_tests"]+=1
            opt=[(i,j) for i,j in combinations(range(13,23),2)
                 if (H[i]^L[i])>>j&1]
            V={ij:i+1 for i,ij in enumerate(opt)}
            with Solver(name="cadical195") as solver:
                for t in range(23):
                    variables=[q for ij,q in V.items() if t in ij]
                    for vs in combinations(variables,11-L[t].bit_count()):
                        solver.add_clause([-v for v in vs])
                # Explicitly introduce even optional variables absent from caps.
                for q in V.values(): solver.add_clause([q,-q])
                while solver.solve():
                    model=set(solver.get_model())
                    A=L[:]
                    for (i,j),q in V.items():
                        if q in model: edge(A,i,j)
                    bad=list(paths(A,6))
                    if bad:
                        counts["SAT_models_cut_by_P6"]+=1
                        for p in bad:
                            cut=[]
                            for i,j in combinations(range(6),2):
                                q=V.get(tuple(sorted((p[i],p[j]))))
                                if q: cut.append(-q if j==i+1 else q)
                            solver.add_clause(cut)
                        continue
                    counts["P6free_completions_visited"]+=1
                    why=obstruction(A,A)
                    if why:
                        counts["completed_"+why]+=1
                    else:
                        counts["unrestricted_three_cop_checks"]+=1
                        T=escape(A,A,(1<<23)-1,3)
                        if T is not None:
                            examples.append((A, sum(1 for _ in paths(A,5)),
                                             int(np.min(T)),T.shape))
                    solver.add_clause([-q if q in model else q for q in V.values()])
    print("R[0]",R[0],"pair edge-option histogram",
          sorted(Counter(tuple(v) for v in pair.values()).items()),
          "degree-ten profile ledger",dict(counts),"examples",examples,flush=True)
```

