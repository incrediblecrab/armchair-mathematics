```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
import networkx as nx
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

# In the degree-eight branch, a vertex u of degree eight INSIDE H
# gives disjoint N[u],N[v]. R outside both stars has exactly six vertices.
# All folded order-15 cores came from the complete order-14 census (turn 8);
# hence the cores at BOTH centers must be fold-free. In particular every
# satellite on either side sees R. Test the JOINT capacity of both stars.
def ids(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b
def masks(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
def add(A,x):
    return tuple(s|(((x>>i)&1)<<len(A)) for i,s in enumerate(A))+(x,)
def parts(A,s):
    while s:
        f=s&-s;c=0
        while f:
            c|=f
            t=0
            for i in ids(f):t|=A[i]
            f=t&s&~c
        yield c
        s^=c
def path(A):
    def go(i,u,k):
        z=A[i]&u
        if k==1:return bool(z)
        return any(go(j,u&~A[i],k-1) for j in ids(z))
    return any(go(i,((1<<len(A))-1)^(1<<i),5) for i in range(len(A)))
def one(A,q):
    N=[s|(1<<i) for i,s in enumerate(A)]
    S=[q&~s for s in N]
    while all(S):
        T=[]
        for s in S:
            b=s
            for i in ids(s):b|=A[i]
            T.append(b)
        W=[]
        for i,s in enumerate(S):
            for j in ids(N[i]):s&=T[j]
            W.append(s)
        if W==S:return True
        S=W
    return False
def legal(A,q,d):
    return max(s.bit_count() for s in A)<=d and not path(A) and one(A,q)
def analyze(A,d):
    r=len(A);F=(1<<r)-1
    base=A+(0,0)
    out=[]
    for q in parts(A,F):
        if not one(A,q):continue
        M=[x for x in range(1,F+1) if legal(add(base,x|1<<r),q,d)]
        if not M:continue
        P={}
        for i,j in combinations_with_replacement(range(len(M)),2):
            B=add(base,M[i]|1<<r)
            for opp in (0,1):
                tag=0
                for e in (0,1):
                    C=add(B,M[j]|1<<(r+opp)|e<<(r+2))
                    if legal(C,q,d):tag|=1<<e
                P[opp,i,j]=tag
        v=IDPool();clauses=[]
        def atmost(L,k):
            if k<0:clauses.append([])
            elif k<len(L):clauses.extend(CardEnc.atmost(L,bound=k,vpool=v,encoding=EncType.seqcounter).clauses)
        V={}
        for s in range(2):
            for i,x in enumerate(M):
                cap=min([d]+[d-A[j].bit_count() for j in ids(x)])
                if not P[0,i,i]:cap=min(cap,1)
                V[s,i]=[v.id((s,i,k)) for k in range(cap)]
                for b,a in zip(V[s,i][1:],V[s,i]):clauses.append([-b,a])
            L=[b for i in range(len(M)) for b in V[s,i]]
            if len(L)<d:clauses.append([])
            else:clauses.extend(CardEnc.equals(L,bound=d,vpool=v,encoding=EncType.seqcounter).clauses)
            # If r_i folds to r_j in R, both stars separately must break it.
            for i in range(r):
                for j in range(r):
                    if i!=j and not A[i]&~(A[j]|1<<j):
                        clauses.append([V[s,h][0] for h,x in enumerate(M)
                                        if V[s,h] and x&(1<<i) and not x&(1<<j)])
        for j in range(r):
            atmost([b for (s,i),L in V.items() if M[i]&(1<<j) for b in L],d-A[j].bit_count())
        for s in range(2):
            for i,j in combinations(range(len(M)),2):
                if not P[0,i,j] and V[s,i] and V[s,j]:clauses.append([-V[s,i][0],-V[s,j][0]])
        for i in range(len(M)):
            for j in range(len(M)):
                if not P[1,min(i,j),max(i,j)] and V[0,i] and V[1,j]:clauses.append([-V[0,i][0],-V[1,j][0]])
        # Charge all forced satellite-satellite edges against each satellite.
        for (s,i),L in V.items():
            if not L:continue
            terms=[]
            for (t,j),K in V.items():
                if P[int(s!=t),min(i,j),max(i,j)]==2:
                    terms.extend(K[1:] if (s,i)==(t,j) else K)
            k=d-1-M[i].bit_count()
            if k<len(terms):
                enc=CardEnc.atmost(terms,bound=k,vpool=v,encoding=EncType.seqcounter)
                clauses.extend([[-L[0]]+cl for cl in enc.clauses])
        with Solver(name='cadical195',bootstrap_with=clauses) as sol:
            if sol.solve():
                pos=set(sol.get_model())
                pair=[[x for i,x in enumerate(M) for b in V[s,i] if b in pos] for s in range(2)]
                out.append((q,len(M),pair))
    return out
hist=Counter()
for g in nx.graph_atlas_g():
    if len(g)!=6:continue
    A=masks(g);hist['six']+=1
    if 0 in A or path(A):continue
    hist['noIsolatesP6free']+=1
    if not any(one(A,q) for q in parts(A,63)):continue
    hist['oneResistant']+=1
    ans=analyze(A,8)
    if ans:
        hist['jointPack']+=1
        print("PACK",nx.to_graph6_bytes(g,header=False).decode().strip(),ans,flush=True)
print("Antipodal degree-eight census",dict(hist))
```
