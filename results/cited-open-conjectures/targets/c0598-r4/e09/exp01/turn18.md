```python
from itertools import combinations, combinations_with_replacement, permutations, product
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

def bits(m):
    while m:
        u=m&-m
        yield u.bit_length()-1
        m^=u

def add(A,m):
    return tuple(s|(((m>>i)&1)<<len(A)) for i,s in enumerate(A))+(m,)

def ecode(A,S):
    return sum(((A[b]>>a)&1)<<i for i,(a,b) in enumerate(combinations(S,2)))

bad5={}
bad4={}
for p in permutations(range(6)):
    if p[0]>p[-1]:
        continue
    A=[0]*6
    for a,b in zip(p,p[1:]):
        A[a]|=1<<b
        A[b]|=1<<a
    bad5.setdefault(ecode(A,range(5)),set()).add(A[5])
    if A[5]&16:
        bad4.setdefault(ecode(A,range(4)),set()).add((A[4]&15,A[5]&15))

@lru_cache(None)
def subsets(n,k):
    return tuple(combinations(range(n),k))

def no6(A):
    for S in combinations(range(len(A)),6):
        E=ecode(A,S[:5])
        if E in bad5 and sum(((A[S[5]]>>v)&1)<<i for i,v in enumerate(S[:5])) in bad5[E]:
            return False
    return True

def build(c,j,t):
    A=[0]*5
    for k,(a,b) in enumerate(list(product(range(2),range(2,5)))+list(combinations(range(2,5),2))):
        if (c|(j<<6))>>k&1:
            A[a]|=1<<b
            A[b]|=1<<a
    for m in (3,28,96,t):
        A=add(A,m)
    return A

def profs(B):
    t=B[8]
    opts=[m for m in range(1,32) if m!=t and no6(add(B,m))]
    F=(1<<len(opts))-1
    A=B
    for m in opts:
        A=add(A,m)
    C=[s|1<<i for i,s in enumerate(A)]
    P=[p for p in combinations_with_replacement(range(8),2) if 5 in p or 6 in p]
    I=P.index((5,6))
    mov=[[d for d,(a,b) in enumerate(P) if
          (C[u]>>a&1 and C[v]>>b&1) or (C[u]>>b&1 and C[v]>>a&1)] for u,v in P]
    cover=[C[a]|C[b] for a,b in P]
    @lru_cache(None)
    def keep(f):
        H=31|256|(f<<9)
        W=[H&~c for c in cover]
        while W[I]&256:
            T=[]
            for w in W:
                r=w
                for i in bits(w):
                    r|=C[i]
                T.append(r)
            V=W[:]
            for i,L in enumerate(mov):
                for d in L:
                    V[i]&=T[d]
            if V==W:
                return True
            W=V
        return False
    out=[]
    with Solver(name='g3') as sol:
        for i in range(len(opts)):
            sol.add_clause([i+1,-i-1])
        sol.set_phases(list(range(1,len(opts)+1)))
        while sol.solve():
            f=sum(1<<(i-1) for i in sol.get_model() if i>0)
            if not keep(f):
                sol.add_clause([i+1 for i in bits(F^f)])
                continue
            for i in list(bits(f)):
                if keep(f^(1<<i)):
                    f^=1<<i
            ms=tuple(opts[i] for i in bits(f))
            G=B
            for m in ms:
                G=add(G,m)
            assert no6(G)
            out.append(ms)
            sol.add_clause([-i-1 for i in bits(f)])
    return sorted(out)

def columns(ext,n):
    col=[0]*n
    for j,m in enumerate(ext):
        for i in bits(m):
            col[i]|=1<<j
    return col

def split(S,col,allbits):
    q=[allbits]
    for v in S:
        z=col[v]
        q=[a&~z for a in q]+[a&z for a in q]
    return q

def arena(A):
    n=len(A)
    ext=[]
    for inc,sh in product(range(32),(0,96)):
        tails=[0]
        for j in range(8,n):
            if sh or A[j]&96 or A[j]&31==inc:
                tails += [t|(1<<j) for t in tails]
        ext += [t|inc|sh for t in tails]
    col=columns(ext,n)
    good=(1<<len(ext))-1
    for S in subsets(n,5):
        pats=bad5.get(ecode(A,S))
        if pats:
            for p in pats:
                q=good
                for j,v in enumerate(S):
                    q=q&col[v] if p>>j&1 else q&~col[v]
                good&=~q
    ext=[ext[j] for j in bits(good)]
    nt=len(ext)
    col=columns(ext,n)
    outside=(1<<nt)-1
    R=[]
    same=[0]*32
    for j,m in enumerate(ext):
        if not m&96:
            same[m&31]|=1<<j
    for m in ext:
        R.append(outside if m&96 else col[5]|same[m&31])
    rectangles=set()
    for S in subsets(n,4):
        pairs=bad4.get(ecode(A,S))
        if not pairs:
            continue
        q=split(S,col,outside)
        for a,b in pairs:
            if q[a] and q[b]:
                rectangles.add((q[a],q[b]))
    for left,right in rectangles:
        for i in bits(left):
            R[i]&=~right
    H=((1<<n)-1)^224
    active=H|(outside<<n)
    C=[s|1<<j for j,s in enumerate(A)]
    cover=[s|(col[i]<<n) for i,s in enumerate(C)]
    R=[s&active for s in cover]+[(s<<n)|(1<<(i+n))|(m&H) for i,(s,m) in enumerate(zip(R,ext))]
    P=list(combinations_with_replacement(range(n),2))
    ix={p:i for i,p in enumerate(P)}
    move=[sorted({ix[min(u,v),max(u,v)] for u,v in product(bits(C[a]),bits(C[b]))})
          for a,b in P]
    W=[active&~(cover[a]|cover[b]) for a,b in P]
    hist=[]
    while True:
        hist.append(sum(s.bit_count() for s in W))
        cache={0:0}
        def dil(s):
            if s not in cache:
                q=s
                z=0
                while q and q not in cache:
                    b=q&-q
                    z|=R[b.bit_length()-1]
                    q^=b
                cache[s]=z|cache[q]
            return cache[s]
        T=[dil(w) for w in W]
        V=W[:]
        for i,L in enumerate(move):
            for d in L:
                V[i]&=T[d]
                if not V[i]:
                    break
        if W==V:
            return ext,H,R,P,ix,move,W,hist
        W=V

# Every chosen successor remains an obligation after its witness is named.
# Refuting all children refutes the parent even though the relaxation
# separately permits incompatible robber moves elsewhere.
def search(B,ms,limit,seconds):
    A=B
    for m in ms:
        A=add(A,m)
    todo=[(A,(),((5,6,8),))]
    t0=monotonic()
    count=Counter()
    opens=[]
    split_hist=Counter()
    while todo and sum(count.values())<limit and monotonic()-t0<seconds:
        A,seq,ob=todo.pop()
        ext,H,R,P,ix,mov,W,hist=arena(A)
        if any(not W[ix[a,b]]&(1<<r) for a,b,r in ob):
            count['refuted']+=1
            continue
        choices=[]
        for a,b,r in ob:
            for d in mov[ix[a,b]]:
                z=R[r]&W[d]
                assert z
                if not z&H:
                    choices.append((z.bit_count(),P[d],tuple(ext[i-len(A)] for i in bits(z)),(a,b,r)))
        if not choices or len(seq)>=4:
            count['open']+=1
            opens.append((seq,ob,min(choices)[:2] if choices else None))
            continue
        k,(u,v),masks,src=min(choices)
        count['branched']+=1
        split_hist[len(seq),k]+=1
        for m in reversed(masks):
            todo.append((add(A,m),seq+(m,),ob+((u,v,len(A)),)))
    return dict(count),len(todo),opens[:1],dict(split_hist)

patterns=[(27,0,31),(27,2,31),(31,0,31),(31,2,31),
          (63,0,15),(63,0,31),(63,1,23),(63,1,31)]
alls=[]
for key in patterns:
    B=build(*key)
    for ms in profs(B):
        alls.append((key,ms))
print("all profile obligations",alls,flush=True)
start=monotonic()
for i,(key,ms) in enumerate(alls):
    budget=min(24,max(0,(273-(monotonic()-start))/(len(alls)-i)))
    counts,left,op,splits=search(build(*key),ms,65,budget)
    print("profile",key,ms,"counts",counts,"pending",left,"open_example",op,
          "branch_sizes_by_depth",splits,flush=True)
```
