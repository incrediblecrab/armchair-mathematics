```python
from itertools import product, combinations
from collections import Counter
from time import monotonic

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m -= b

P = [p for p in product(range(3), repeat=4) if next((x for x in p if x),0)==1]
def f(p,q):
    return (p[0]*q[1]-p[1]*q[0]+p[2]*q[3]-p[3]*q[2])%3
def norm(p):
    t = next(x for x in p if x)
    return tuple((t*x)%3 for x in p)
gen = [[P.index(norm(tuple((x+f(p,a)*y)%3 for x,y in zip(p,a)))) for p in P] for a in P]
tr = {0:list(range(40))}
stack = [0]
while stack:
    i = stack.pop()
    for g in gen:
        if g[i] not in tr:
            tr[g[i]] = [g[k] for k in tr[i]]
            stack.append(g[i])
inv = [[tr[i].index(k) for k in range(40)] for i in range(40)]
stab = [g for g in gen if g[0]==0]
A = [sum(1<<j for j in range(80) if i//2!=j//2 and
         (bool(f(P[i//2],P[j//2])) ^ ((i^j)&1))) for i in range(80)]
B = [a|1<<i for i,a in enumerate(A)]
ALL = (1<<80)-1
cycles = set()
def cycle(q,Z):
    u=q[-1]; nxt=Z&A[u]
    if len(q)==5:
        for j in bits(nxt&A[0]):
            cycles.add(tuple(sorted(q+(j,))))
        return
    if len(q)>=2: nxt &= ~A[0]
    for j in bits(nxt):
        cycle(q+(j,),Z & ~(3<<(j&~1)) & (~A[u] if len(q)>=2 else ALL))
cycle((0,),ALL^3)
reps=[]
while cycles:
    q=min(cycles); reps.append(q); cycles.remove(q); stack=[q]
    while stack:
        t=stack.pop()
        def visit(u):
            z=tuple(sorted(u))
            if z in cycles:
                cycles.remove(z); stack.append(z)
        for g in stab: visit(2*g[k//2]+(k&1) for k in t)
        for j in t: visit(2*inv[j//2][k//2]+((j^k)&1) for k in t)
assert len(reps)==16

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

def comp(S,i):
    K=T=1<<i
    while T:
        b=T&-T; T-=b
        add=A[b.bit_length()-1]&S&~K; K|=add; T|=add
    return K

def large_component(S,k):
    while S.bit_count()>=k:
        C=comp(S,(S&-S).bit_length()-1)
        if C.bit_count()>=k: return True
        S^=C
    return False

def cliques(E,R,P,X):
    if not P:
        if not X: yield R
        return
    u=max(bits(P|X),key=lambda j:(E[j]&P).bit_count())
    for j in bits(P & ~E[u]):
        b=1<<j
        yield from cliques(E,R|b,P&E[j],X&E[j])
        P^=b; X|=b

def prune(F,U,k):
    ids=tuple(bits(F))
    pairs=[B[i]|B[j] for i,j in combinations(ids,2)]
    while True:
        U=comp(U,ids[0])
        if F&~U: return 0
        # A retained vertex must have k other vertices outside its closed
        # neighborhood, and cannot complete a forced dominating triple.
        W=U
        for j in bits(U):
            rem=U & ~B[j]
            if rem.bit_count()<k or any(not (rem&~p) for p in pairs):
                if F>>j&1: return 0
                W^=1<<j
        if W==U: break
        U=W
    if k and any(not large_component(U&~B[j],k) for j in ids): return 0
    return U

def exact_large(F,U,ct):
    # Disjoint branch partition. Return one concrete survivor, if any.
    ct["nodes"]+=1
    U=prune(F,U,12)
    if not U: return
    if path(F): return
    p=path(U)
    if p:
        opts=[i for i in p if not (F>>i)&1]
        for j in opts:
            z=exact_large(F,U^(1<<j),ct)
            if z: return z
            F |= 1<<j
        return
    dom=next((t for t in combinations(bits(U),3)
              if not (U & ~(B[t[0]]|B[t[1]]|B[t[2]]))),None)
    if dom:
        for j in dom:
            if (F>>j)&1: continue
            z=exact_large(F,U^(1<<j),ct)
            if z: return z
            F |= 1<<j
        return
    # The component-size test must also hold at all non-root vertices.
    j=next((j for j in bits(U) if not large_component(U&~B[j],12)),None)
    if j is not None:
        if F>>j&1: return
        return exact_large(F,U^(1<<j),ct)
    return U

start=monotonic(); total=Counter(); found=[]
for q in reps:
    F=sum(1<<i for i in q)
    opt=sum(1<<j for j in range(80) if not F&(3<<(j&~1)) and not path(F|1<<j))
    E=[0]*80
    for i,j in combinations(bits(opt),2):
        if i//2!=j//2 and not path(F|1<<i|1<<j):
            E[i]|=1<<j; E[j]|=1<<i
    ct=Counter(); maxorder=0; largest0=0; examples=[]
    for O in cliques(E,0,opt,0):
        U=O|F; ct["maxima"]+=1; maxorder=max(maxorder,U.bit_count())
        V=prune(F,U,0)
        if not V: continue
        ct["root-dom feasible"]+=1; largest0=max(largest0,V.bit_count())
        V=prune(F,V,12)
        if not V: continue
        ct["size feasible"]+=1
        if not examples:
            z=exact_large(F,V,ct)
            if z: examples.append(tuple(bits(z)))
    print(q,dict(ct),"max orders before/after root-dom",maxorder,largest0,
          "first survivor",examples,flush=True)
    total.update(ct); found+=examples
print("TOTAL",dict(total),"roots with a survivor",len(found),
      "elapsed",round(monotonic()-start,1),flush=True)
```
