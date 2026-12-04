```python
from itertools import product, combinations
from functools import lru_cache
from collections import Counter
from time import monotonic

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b

P=[p for p in product(range(3),repeat=4) if next((a for a in p if a),0)==1]
def form(p,q):
    return (p[0]*q[1]-p[1]*q[0]+p[2]*q[3]-p[3]*q[2])%3
A=[sum(1<<j for j in range(80) if i//2!=j//2 and
       (bool(form(P[i//2],P[j//2])) ^ ((i^j)&1))) for i in range(80)]
B=[a|1<<i for i,a in enumerate(A)]
roots=[
(0,2,5,8,28,47),(0,2,5,8,28,49),(0,2,5,8,28,65),(0,2,5,8,28,67),
(0,2,5,8,32,57),(0,2,5,8,32,69),(0,2,5,8,32,75),(0,2,5,10,29,77),
(0,2,5,10,31,59),(0,2,5,14,33,77),(0,2,5,14,39,59),(0,2,8,10,26,38),
(0,2,8,11,26,39),(0,2,10,19,31,59),(0,2,10,25,29,79),(0,2,10,29,37,77)]

def path(S):
    def ext(u,Z,k):
        nxt=A[u]&Z
        if k==5:
            return (u,(nxt&-nxt).bit_length()-1) if nxt else ()
        for j in bits(nxt):
            z=ext(j,Z & ~A[u] & ~(1<<j),k+1)
            if z: return (u,)+z
        return ()
    for i in bits(S):
        q=ext(i,S^(1<<i),1)
        if q: return q
    return ()

def components(S):
    while S:
        K=T=S&-S
        while T:
            b=T&-T; T-=b
            z=A[b.bit_length()-1]&S&~K; K|=z; T|=z
        yield K
        S^=K

def cliques(E,R,P,X):
    if not P:
        if not X: yield R
        return
    u=max(bits(P|X),key=lambda j:(E[j]&P).bit_count())
    for j in bits(P&~E[u]):
        b=1<<j
        yield from cliques(E,R|b,P&E[j],X&E[j])
        P^=b; X|=b

@lru_cache(maxsize=180000)
def chordal(C):
    if C.bit_count()<=3: return True
    for v in bits(C):
        Z=C&A[v]
        if all(not Z&~B[u] for u in bits(Z)):
            return chordal(C^(1<<v))
    return False

cnt=Counter()
def two_win(C):
    ids=tuple(bits(C))
    if any(not C&~(B[i]|B[j]) for i in ids for j in ids): return True
    cnt["W2 computations"]+=1
    N=[sum(1<<k for k,j in enumerate(ids) if B[i]>>j&1) for i in ids]
    n=len(ids); full=(1<<n)-1; mov=[list(bits(m)) for m in N]
    W=[[full&~(i|j) for j in N] for i in N]
    def meet(seq):
        z=full
        for a in seq: z&=a
        return z
    @lru_cache(None)
    def reach(m):
        return (N[(m&-m).bit_length()-1]|reach(m&(m-1))) if m else 0
    while True:
        R=[[reach(m) for m in row] for row in W]
        X=[[meet(R[a][b] for b in mov[j]) for j in range(n)] for a in range(n)]
        Y=[[W[i][j]&meet(X[a][j] for a in mov[i]) for j in range(n)] for i in range(n)]
        if any(0 in row for row in Y): return True
        if Y==W: return False
        W=Y

@lru_cache(maxsize=150000)
def hereditary_two(C):
    # True certifies that every connected induced subgraph is two-cop-win.
    if C.bit_count()<=3: return True
    cc=list(components(C))
    if len(cc)>1: return all(hereditary_two(D) for D in cc)
    for v in sorted(bits(C),key=lambda i:(C&~B[i]).bit_count()):
        if chordal(C&~B[v]):
            # If v is present, park there; one cop clears the chordal remainder.
            return hereditary_two(C^(1<<v))
    if C.bit_count()>13: return False  # unknown; never grounds for rejection
    return two_win(C) and all(hereditary_two(C^(1<<v)) for v in bits(C))

def reduce_root(F,U):
    ids=tuple(bits(F))
    pairs=[B[i]|B[j] for i,j in combinations(ids,2)]
    while True:
        U=next((D for D in components(U) if D&F),0)
        if F&~U: return 0
        W=U
        for j in bits(U):
            rem=U&~B[j]
            if any(not (rem&~p) for p in pairs):
                if F>>j&1: return 0
                W^=1<<j
        if W==U: return U
        U=W

def guard_prune(F,U,ct):
    while True:
        U=reduce_root(F,U)
        if not U: return 0
        W=U
        for j in (*bits(F),*bits(U&~F)):
            # Restrict only the robber to a component. Mobile cops can travel
            # anywhere in the actual connected restriction to reach their starts.
            for D in components(U&~B[j]):
                if hereditary_two(D): continue
                if any(chordal(D&~B[a]) for a in bits(F)): continue
                break
            else:
                if F>>j&1:
                    ct["cleared by mandatory guard"]+=1
                    return 0
                W^=1<<j
                ct["optional guard deletions"]+=1
        if W==U: return U
        U=W

def split(F,U,ct):
    ct["split nodes"]+=1
    U=guard_prune(F,U,ct)
    if not U: return
    q=path(U)
    if not q:
        q=next((t for t in combinations(bits(U),3)
                if not U&~(B[t[0]]|B[t[1]]|B[t[2]])),())
    if not q:
        return F,U
    for i in q:
        if F>>i&1: continue
        z=split(F,U^(1<<i),ct)
        if z: return z
        F|=1<<i

t0=monotonic(); tot=Counter(); survivors=[]
for root in roots:
    F=sum(1<<i for i in root)
    opt=sum(1<<j for j in range(80) if not F&(3<<(j&~1)) and not path(F|1<<j))
    E=[0]*80
    for i,j in combinations(bits(opt),2):
        if i//2!=j//2 and not path(F|1<<i|1<<j):
            E[i]|=1<<j; E[j]|=1<<i
    ct=Counter(); example=None
    for O in cliques(E,0,opt,0):
        ct["envelopes"]+=1
        U=reduce_root(F,F|O)
        if not U: continue
        ct["root-dom feasible"]+=1
        if example: continue
        z=split(F,U,ct)
        if z:
            example=[list(bits(m)) for m in z]
            survivors.append(example)
    tot.update(ct)
    print(root,dict(ct),"first unclassified [forced,allowed]",example,flush=True)
print("totals",dict(tot),dict(cnt),"unclassified root types",len(survivors),
      "elapsed",round(monotonic()-t0,1),flush=True)
```
