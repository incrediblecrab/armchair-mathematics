```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def induced_path(A,k):
    F=(1<<len(A))-1
    def dfs(v,U,left):
        N=U&A[v]
        if not N:
            return None
        if left==1:
            return (v,(N&-N).bit_length()-1)
        V=U&~A[v]
        if V.bit_count()<left-1:
            return None
        for w in bits(N):
            q=dfs(w,V,left-1)
            if q:
                return (v,)+q
    for v in range(len(A)):
        q=dfs(v,F^(1<<v),k-1)
        if q:
            return q

def base(k,S,m):
    A=[0]*(k+len(S)*m)
    for v in range(k):
        A[v]=1<<((v-1)%k) | 1<<((v+1)%k)
    for i,s in enumerate(S):
        block=((1<<m)-1)<<(k+m*i)
        for v in bits(s):
            A[v]|=block
        A[k+m*i:k+m*(i+1)]=[s]*m
    return A

@lru_cache(None)
def allowed(k,s,t):
    A=base(k,[s,t],1)
    absent=not induced_path(A,k)
    A[k]|=1<<(k+1)
    A[k+1]|=1<<k
    return absent,not induced_path(A,k)

def run(k,M,seconds):
    start=monotonic()
    C=base(k,[],1)
    F=(1<<k)-1
    # In a cycle-dominating cop placement only traces inside the omitted
    # triple can survive a cop turn. Larger traces cannot be escape replies.
    H=[sum(1<<v for v in h) for h in combinations(range(k),3)]
    H=[h for h in H if all(C[v]&~h for v in bits(h))]
    S=sorted({s for h in H for s in range(1,1<<k) if not s&~h
              and s.bit_count()>=2 and not any(s==(1<<v|1<<((v+1)%k))
                                                for v in range(k))})
    I=range(len(S))
    R=[[i for i in I if not S[i]&~h] for h in H]
    move=[]
    for h in H:
        masks={0}
        for v in bits(F^h):
            masks={z|1<<w for z in masks for w in bits(C[v]|1<<v) if not z>>w&1}
        move.append([j for j,t in enumerate(H) if (F^t) in masks])

    top=0
    def var():
        nonlocal top
        top+=1
        return top
    clauses=[]
    select=[var() for i in I]
    within=[var() if M>1 else None for i in I]
    edge={}
    joined={}
    perms=[[sum(1<<((a+b*v)%k) for v in bits(s)) for s in S]
           for a in range(k) for b in (-1,1)]
    for i,j in combinations(I,2):
        canon=min(tuple(sorted((p[i],p[j]))) for p in perms)
        no,yes=allowed(k,*canon)
        e=var()
        f=var() if M>1 else e
        edge[i,j,0]=e
        edge[i,j,1]=f
        for b in {e,f}:
            clauses.extend([[-b,select[i]],[-b,select[j]]])
            if not no:
                clauses.append([-select[i],-select[j],b])
            if not yes:
                clauses.append([-b])
        if e==f:
            joined[i,j]=e
        else:
            z=var()
            joined[i,j]=z
            clauses.extend([[-z,e,f],[-e,z],[-f,z]])
    L={(a,i):var() for a,r in enumerate(R) for i in r}
    for a,r in enumerate(R):
        clauses.append([L[a,i] for i in r])
        for i in r:
            clauses.append([-L[a,i],select[i]])
    for i in I:
        clauses.append([-select[i]]+[v for (a,j),v in L.items() if j==i])
    # L[a,i]: robber can survive forever at trace i with cops in F^H[a].
    # For every legal cop move, require a legal robber reply back into L.
    response={}
    for (a,i),v in L.items():
        for b in move[a]:
            opts=[]
            for j in R[b]:
                w=L[b,j]
                if i!=j:
                    key=(i,b,j)
                    if key not in response:
                        z=var()
                        u=joined[min(i,j),max(i,j)]
                        clauses.extend([[-z,w],[-z,u],[z,-w,-u]])
                        response[key]=z
                    w=response[key]
                opts.append(w)
            clauses.append([-v]+opts)
    print("BEGIN k,m",k,M,"placements,traces,losing variables",len(H),len(S),len(L),
          "CNF vars,clauses",top,len(clauses),flush=True)

    def decode(pos):
        return [i for i in I if select[i] in pos]
    def getbit(i,j,diff):
        if i==j:
            return within[i]
        return edge[min(i,j),max(i,j),int(diff)]
    def build(J,pos,m):
        A=base(k,[S[i] for i in J],m)
        for a in range(k,len(A)):
            i,ai=divmod(a-k,m)
            for b in range(k,a):
                j,bi=divmod(b-k,m)
                if getbit(J[i],J[j],ai!=bi) in pos:
                    A[a]|=1<<b
                    A[b]|=1<<a
        return A

    by_size=Counter()
    with Solver(name='g4',bootstrap_with=clauses) as so:
        while monotonic()-start<seconds:
            if not so.solve():
                print("UNSAT: no nonempty-trace evasion even with cops restricted to",
                      "cycle-dominating placements; path clauses",dict(by_size),flush=True)
                return "UNSAT"
            pos=set(x for x in so.get_model() if x>0)
            J=decode(pos)
            for m in sorted({1,min(2,M),M}):
                P=induced_path(build(J,pos,m),k)
                if P:
                    break
            if not P:
                eq=[(S[i],S[j]) for i,j in combinations(J,2) if edge[i,j,0] in pos]
                neq=[(S[i],S[j]) for i,j in combinations(J,2) if edge[i,j,1] in pos]
                diag=[S[i] for i in J if within[i] in pos]
                print("SAT restricted-game survivor: k,m",k,M,"traces",[S[i] for i in J],
                      "equal edges",eq,"unequal edges",neq,"within",diag,
                      "path clauses",dict(by_size),flush=True)
                return "SAT"
            attachments=[(J[(v-k)//m],(v-k)%m) for v in P if v>=k]
            cls={-select[i] for i,x in attachments}
            for (i,x),(j,y) in combinations(attachments,2):
                v=getbit(i,j,x!=y)
                cls.add(-v if v in pos else v)
            so.add_clause(list(cls))
            by_size[m,len(attachments)]+=1
    print("budget reached; no conclusion",dict(by_size),flush=True)
    return "budget"

for k,secs in [(6,75),(7,55),(8,55),(9,45)]:
    result=run(k,2,secs)
    # Any m>=2 restricts to two indices without altering the trace-level
    # robber moves in this cycle-only game. A survivor need not lift, so
    # in that case impose path constraints on all k indices as well.
    if result=="SAT" and k<=7:
        run(k,k,20)
```
