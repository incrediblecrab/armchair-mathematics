```python
from itertools import combinations as cb, combinations_with_replacement as cr, permutations, product
from functools import reduce, lru_cache
from operator import or_
from collections import defaultdict, Counter
from time import monotonic

def bits(m):
    while m:
        b=m&-m; yield b.bit_length()-1; m-=b
def union(it): return reduce(or_,it,0)
def add(A,m):
    return tuple(a|((m>>i&1)<<len(A)) for i,a in enumerate(A))+(m,)
def sig(A,I):
    return sum((A[j]>>i&1)<<k for k,(i,j) in enumerate(cb(I,2)))
@lru_cache(None)
def lifts(I):
    return [sum(1<<j for i,j in enumerate(I) if z>>i&1) for z in range(1<<len(I))]
F1,F2=defaultdict(set),defaultdict(set)
for P in permutations(range(6)):
    if P[0]>P[-1]: continue
    E=[0]*6
    for i,j in zip(P,P[1:]): E[i]|=1<<j; E[j]|=1<<i
    F1[sig(E,range(5))].add(E[5]&31)
    F2[sig(E,range(4))].add((E[4]&15,E[5]&15,E[5]>>4&1))
@lru_cache(maxsize=4096)
def masks(A):
    U=set(range(1<<len(A)))
    for I in cb(range(len(A)),5):
        S=sig(A,I)
        if S in F1:
            L=lifts(I); bad={L[z] for z in F1[S]}
            U={z for z in U if z&L[-1] not in bad}
    return sorted(U)
def badpairs(A,Z):
    bad=defaultdict(int)
    for I in cb(range(len(A)),4):
        S=sig(A,I)
        if S not in F2: continue
        L=lifts(I); d=defaultdict(list)
        for z in Z: d[z&L[-1]].append(z)
        for a,b,e in F2[S]:
            for z in d[L[a]]:
                for w in d[L[b]]: bad[z,w]|=1<<e
    return bad
def seed(q,L):
    A=tuple(1<<((i-1)%6)|1<<((i+1)%6) for i in range(6))
    for z in (51,q,*L): A=add(A,z)
    return A
seeds=[(seed(q,L),s,t) for q,L,s,t in
       [(45,(118,),4,8),(45,(104,374),8,9),(45,(120,374),8,9),(57,(124,374),8,9)]]

# Exact amalgamation of two role-labelled paired witnesses. The new
# touching exclusive p must be fresh. Replies can reuse any old vertex
# consistent with all identities and edges of the second template.
def amalgams(A,S,T,side):
    ans=Counter(); n=len(A)
    for B,S0,T0 in seeds:
        fixB=(6,1,0,3)+((7,S0,T0) if side==2 else (2,4,5))
        fixA=(6,1,0,3)+((7,S,T) if side==2 else (2,4,5))
        if sig(A,fixA)!=sig(B,fixB): continue
        roles=(2,4,5) if side==2 else (7,S0,T0)
        def walk(D,mp,k):
            if k==3:
                ans[D[mp[roles[0]]]&((1<<n)-1)]+=1
                return
            u=roles[k]
            if u in mp:
                walk(D,mp,k+1); return
            on=sum(1<<j for i,j in mp.items() if B[i]>>u&1)
            known=sum(1<<j for j in mp.values())
            if k:
                for j,a in enumerate(D):
                    if not known>>j&1 and a&known==on:
                        walk(D,{**mp,u:j},k+1)
            for z in masks(D):
                if z&known==on: walk(add(D,z),{**mp,u:len(D)},k+1)
        walk(A,dict(zip(fixB,fixA)),0)
    return ans

def check(A,S,T,allow):
    n=len(A); Z=masks(A); ban=badpairs(A,Z)
    ty=[(z,h) for z in Z for h in ((2,) if z&64 else (0,1))
        if not (h==0 and z&140)
        and not (h==1 and z&8 and z&3 in (1,2) and z not in allow[z&3])]
    N=[a|1<<j for j,a in enumerate(A)]+[1<<i for i in range(n,n+len(ty))]
    for i,(z,h) in enumerate(ty,n):
        N[i]|=z
        for j in bits(z): N[j]|=1<<i
        for j,(w,g) in enumerate(ty,n):
            if not ban[z,w]&2 and {h,g}!={0,1}: N[i]|=1<<j
    rows=list(cr(range(n),3)); ix={c:i for i,c in enumerate(rows)}
    idx=lambda c:ix[tuple(sorted(c))]
    moves=[{idx(d) for d in product(*(bits(A[j]|1<<j) for j in c))} for c in rows]
    W=[((1<<len(N))-1)&~union(N[j] for j in c) for c in rows]
    watch=[(idx(c),i) for c,i in [((6,0,1),3),((0,1,2),4),((1,2,3),5),
                                    ((1,0,7),S),((0,7,3),T)]]
    his=[]
    while True:
        his.append(sum((W[c]>>i&1)<<j for j,(c,i) in enumerate(watch)))
        dil={w:union(N[j] for j in bits(w)) for w in set(W)}
        pre=[dil[w] for w in W]
        Q=[]
        for w,M in zip(W,moves):
            for m in M:
                w&=pre[m]
                if not w: break
            Q.append(w)
        if Q==W: break
        W=Q
    return len(ty),his
clock=monotonic()
for k,(A,S,T) in enumerate(seeds):
    hit={s:amalgams(A,S,T,s) for s in (2,1)}
    print("seed",k,"new x/y-touch masks : exact labelled amalgamation counts",
          [dict(sorted(hit[s].items())) for s in (2,1)],
          "unbudgeted game (types, five watched bits per round)",check(A,S,T,hit),
          "sec",round(monotonic()-clock,1),flush=True)
```
