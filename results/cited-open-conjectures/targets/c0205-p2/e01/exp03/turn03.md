```python
from collections import Counter
from itertools import combinations
from functools import lru_cache
from time import monotonic
import networkx as nx
import numpy as np
from scipy.optimize import linear_sum_assignment
from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Minisat22

# Search zero-score completions, leaving the perfect matching undetermined.
# R,C are the high-degree parts. Write H=G[R,C], L=G[low,low].
# Any allowed perfect matching uses p=r+s-m edges J of H. For score zero,
# H-J is the paper's heavy-arc forest. J is not a full matching.
def bits(w):
    while w:
        b = w & -w
        yield b.bit_length()-1
        w ^= b

def pop(w):
    return w.bit_count()

def cases(m):
    out = []
    # The paper gives at least four minimum-outdegree and four
    # minimum-indegree vertices in any minimally strongly 3-connected D.
    for r in range(m-3):
        for s in range(r,m-3):
            p = r+s-m
            if p < 0:
                continue
            # A cover of L of size < 3-p violates Hall: remove its low
            # rows from the set of all low rows, and count available columns.
            llmin = max(0,3-p)
            for ll in range(llmin,(m-r)*(m-s)+1):
                hmin = max(5*r-4*(m-s),5*s-4*(m-r))+ll
                for h in range(max(p,hmin), min(r*s,r+s-1+p)+1):
                    out.append((r,s,p,ll,h))
    return out

@lru_cache(None)
def trees(n):
    if n==1:
        return [(1,0,(0,)),(0,1,())]
    ans = []
    for T in nx.nonisomorphic_trees(n):
        co = nx.bipartite.color(T)
        for k in (0,1):
            A = [v for v in T if co[v]==k]
            B = [v for v in T if co[v]!=k]
            row = tuple(sum(1<<j for j,v in enumerate(B) if T.has_edge(u,v)) for u in A)
            ans.append((len(A),len(B),row))
    return ans

def forests(r,s,c):
    if c==1:
        for a,b,w in trees(r+s):
            if (a,b)==(r,s):
                yield w
        return
    assert c==2
    for n in range(1,(r+s)//2+1):
        for a,b,w in trees(n):
            for d,e,t in trees(r+s-n):
                if (a+d,b+e)==(r,s):
                    yield w+tuple(x<<b for x in t)

def lowblocks(a,b,t,h):
    # Fix t disjoint edges of L. All surviving cases have at most one
    # additional edge. The four locations below exhaust its endpoint types.
    w = tuple(1<<i if i<t else 0 for i in range(a))
    if h==t:
        yield w
    else:
        assert h==t+1 and t>=2
        for i,j in [(0,1),(0,t),(t,0),(t,t)]:
            if i<a and j<b:
                v = list(w)
                v[i] |= 1<<j
                yield tuple(v)

def hall_deficit(rows, U, W, delta):
    # U,W are lists of actual vertex labels, delta is the expansion required.
    us = [0]*(1<<len(U))
    wm = sum(1<<j for j in W)
    for t in range(1,len(us)):
        b = t & -t
        us[t] = us[t^b] | rows[U[b.bit_length()-1]]
        if pop(t)+delta>len(W):
            continue
        if pop(us[t]&wm)<pop(t)+delta:
            return [U[i] for i in bits(t)],list(bits(wm & ~us[t]))

def scoring(rows):
    m=len(rows)
    z=(1<<m)-1
    F=list(rows)
    N=[0]*(1<<m)
    for u in range(1,z+1):
        b=u & -u
        N[u]=N[u^b] | rows[b.bit_length()-1]
        if pop(u)>m-3:
            continue
        assert pop(N[u])>=pop(u)+3
        if pop(N[u])==pop(u)+3:
            for i in bits(u):
                F[i] &= ~(rows[i] & ~N[u ^ (1<<i)] if (u ^ (1<<i))<u else 0)
    cols=[sum(1<<i for i,w in enumerate(rows) if w>>j&1) for j in range(m)]
    W=np.array([[(m+1)*int(bool(w>>j&1) and (pop(w)>4 or pop(cols[j])>4))
                 + ((F[i]>>j)&1) for j in range(m)] for i,w in enumerate(rows)])
    a,M=linear_sum_assignment(W,maximize=True)
    used,cover=divmod(int(W[a,M].sum()),m+1)
    assert used==m
    return sum(map(pop,F))-cover,tuple(map(int,M)),tuple(F)

def direct(rows,M):
    m=len(rows)
    z=(1<<m)-1
    inv={j:i for i,j in enumerate(M)}
    D=[sum(1<<inv[j] for j in bits(w) if inv[j]!=i) for i,w in enumerate(rows)]
    def reachable(u,live):
        seen=todo=1<<u
        while todo:
            b=todo & -todo
            t=D[b.bit_length()-1] & live & ~seen
            todo=(todo^b)|t
            seen|=t
        return seen
    lives=[z^s for s in range(z+1) if pop(s)<=2]
    assert all(reachable(i,L)==L for L in lives for i in bits(L))
    deg=[(pop(w),sum(q>>i&1 for q in D)) for i,w in enumerate(D)]
    assert all(min(x)>=3 and max(x)>3 for x in deg)
    cert=[]
    for i,w in enumerate(D):
        for j in bits(w):
            D[i]^=1<<j
            L=next(L for L in lives if L>>i&1 and L>>j&1 and not (reachable(i,L)>>j&1))
            cert.append((i,j,tuple(bits(z^L))))
            D[i]^=1<<j
    print("ZERO DIRECT", "G_rows",rows,"left_to_right",M,"D_rows",D,
          "degrees(out,in)",deg,"S_pass",len(lives),"arc_witnesses",cert,flush=True)

def complete(m,r,s,H,L,J,counts):
    # Variables are the two unknown rectangular blocks. Every heavy edge
    # outside J must be the unique edge of a rectangle with side sizes
    # summing to m-2. Its two sides are existential SAT variables.
    P=IDPool()
    C=[]
    def card(lits,op,b):
        n=len(lits)
        if (op=='le' and b>=n) or (op=='ge' and b<=0):
            return
        if (op=='le' and b<0) or (op=='ge' and b>n):
            C.append([])
        elif (op=='le' and b==0) or (op=='ge' and b==n):
            C.extend([[(-v if op=='le' else v)] for v in lits])
        else:
            fn=CardEnc.atmost if op=='le' else CardEnc.atleast
            C.extend(fn(lits=lits,bound=b,vpool=P).clauses)
    def fixed(i,j):
        if i<r and j<s:
            return H[i]>>j&1
        if i>=r and j>=s:
            return L[i-r]>>(j-s)&1
        return None
    E={(i,j):P.id() for i in range(m) for j in range(m) if fixed(i,j) is None}
    for side in (0,1):
        for u in range(m):
            line=[(u,v) if not side else (v,u) for v in range(m)]
            known=sum(fixed(*xy)==1 for xy in line)
            vs=[E[xy] for xy in line if xy in E]
            high=u<(s if side else r)
            card(vs,'ge',4+high-known)
            if not high:
                card(vs,'le',4-known)
    shared={}
    for x,w in enumerate(H):
        for y in bits(w):
            if (x,y) in J:
                continue
            A={i:P.id() for i in range(m) if i!=x and fixed(i,y)!=1}
            B={j:P.id() for j in range(m) if j!=y and fixed(x,j)!=1}
            card(list(A.values())+list(B.values()),'ge',m-4)
            for i,v in A.items():
                if (i,y) in E:
                    C.append([-v,-E[i,y]])
            for j,v in B.items():
                if (x,j) in E:
                    C.append([-v,-E[x,j]])
            for i,v in A.items():
                for j,u in B.items():
                    f=fixed(i,j)
                    if f==1:
                        C.append([-v,-u])
                    elif f is None:
                        C.append([-v,-u,-E[i,j]])
            # Common-head left end sets and common-tail right end sets
            # are pairwise disjoint (the tight Hall-set argument).
            for i,v in A.items():
                shared.setdefault(('a',y,i),[]).append(v)
            for j,v in B.items():
                shared.setdefault(('b',x,j),[]).append(v)
    for group in shared.values():
        C.extend([[-x,-y] for x,y in combinations(group,2)])
    a0=[i for i in range(r) if all(i!=a for a,b in J)]
    b0=[j for j in range(s) if all(j!=b for a,b in J)]
    tests=[(list(range(m)),list(range(m)),3),
           (a0,list(range(s,m)),0),(list(range(r,m)),b0,0)]
    with Minisat22(bootstrap_with=C) as S:
        while True:
            S.conf_budget(18000)
            sat=S.solve_limited()
            if sat is not True:
                counts['unsat' if sat is False else 'conflict_cap']+=1
                return False
            pos=set(v for v in S.get_model() if v>0)
            rows=tuple(sum(1<<j for j in range(m)
                           if fixed(i,j)==1 or E.get((i,j)) in pos) for i in range(m))
            for U,W,d in tests:
                bad=hall_deficit(rows,U,W,d)
                if bad is not None:
                    UU,WW=bad
                    S.add_clause([E[i,j] for i in UU for j in WW if (i,j) in E])
                    counts['lazy_cuts']+=1
                    break
            else:
                score,M,F=scoring(rows)
                assert score==0
                print("FOUND",m,r,s,"H",H,"L",L,"J",J,"F_rows",F,flush=True)
                direct(rows,M)
                return True

def run(m,deadline):
    print("CASES",m,cases(m),"(r,s,p,|L|,|H|)",flush=True)
    total=Counter()
    for r,s,p,ll,h in cases(m):
        counts=Counter()
        for T in forests(r,s,r+s-h+p):
            extra=[()] if p==0 else [((i,j),) for i in range(r) for j in range(s)
                                     if not (T[i]>>j&1)]
            assert p<=1
            for J in extra:
                H=list(T)
                for i,j in J:
                    H[i]|=1<<j
                # Hall on subsets of high rows, optimistically assuming
                # every such row sees every low column.
                optimistic=[w|(((1<<(m-s))-1)<<s) for w in H]
                if hall_deficit(optimistic,list(range(r)),list(range(m)),3):
                    counts['H_pruned']+=1
                    continue
                for L in lowblocks(m-r,m-s,max(0,3-p),ll):
                    if monotonic()>deadline:
                        print("TIME_CAP",m,"completed earlier cases",dict(total),
                              "current",(r,s,p,ll,h),dict(counts),flush=True)
                        return False
                    if complete(m,r,s,H,L,J,counts):
                        return True
        print("CLASS",m,(r,s,p,ll,h),dict(counts),flush=True)
        total.update(counts)
    print("FINISHED",m,dict(total),flush=True)
    return False

start=monotonic()
for m,budget in [(9,60),(10,145),(11,245)]:
    if run(m,start+budget):
        break
```
