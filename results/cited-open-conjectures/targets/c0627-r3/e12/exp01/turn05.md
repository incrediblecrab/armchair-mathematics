```python
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np

def test(r):
    Q=3**r
    pw=3**np.arange(r)
    G=(np.arange(Q)[:,None]//pw%3).astype(np.int16)
    add=np.empty((Q,Q),np.int16)
    for x in range(Q):
        add[x]=((G+G[x])%3)@pw
    neg=((-G%3)@pw).astype(np.int16)
    U=[int(((np.eye(7,dtype=int)[i,:6]-1)%3)@pw[:6]) for i in range(7)]
    def enc(a,z=0): return int(np.array(a[:6])@pw[:6])+729*z
    reps={}
    if r==6:
        for c in combinations_with_replacement(range(9),7):
            a=tuple(x//3 for x in c); b=tuple(x%3 for x in c)
            if sum(a)%3 or sum(b)%3: continue
            key=min(tuple(sorted(3*(s*x%3)+(t*y%3) for x,y in zip(v,w)))
                    for v,w in [(a,b),(b,a)] for s in (1,-1) for t in (1,-1))
            reps.setdefault(key,(enc(a),enc(b)))
    else:
        for b in combinations_with_replacement(range(3),7):
            if sum(b)%3: continue
            for z in (0,1):
                key=(z,min(b,tuple(sorted(-x%3 for x in b))))
                reps.setdefault(key,(729,enc(b,z)))

    def bits(v):
        return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

    stats=Counter()
    for a,b in reps.values():
        M=U+[a,int(neg[a])]+U+[b,int(neg[b])]
        D=np.zeros((19,Q),np.int64); D[0,0]=1
        for x in M: D[1:]+=D[:-1][:,add[neg[x]]]
        if D[3,0]:
            stats["triple in marks"]+=1
            continue
        n=3+2*r
        if any(D[h-3].all() for h in range(3,n+1)):
            stats["full deletion layer"]+=1
            continue
        hole=D[9]==0
        H=np.flatnonzero(hole)
        # A 13-prefix can include min(13,ceil(n/2)) distinct tail
        # sites. Each single deletion must put its sum into H.
        need=min(13,(n+1)//2)
        if len(H)<need:
            stats["too few nine-layer holes"]+=1
            continue

        # Choose n-13 distinct outsiders while retaining >=need prefix
        # sites: first take one copy each from as many doubles as possible.
        # Write s for the 13-prefix sum, A={s-x} for its distinct sites,
        # and y for an outsider translated by -s. Then A is a cap in H,
        # and for all distinct u,v in A, y+u+v is in H and y != u+v.
        sums=add[np.ix_(H,H)]
        pos=np.full(Q,-1,int); pos[H]=np.arange(len(H))
        third=pos[neg[sums]]
        allbits=(1<<len(H))-1
        def clique(adj,allowed=allbits):
            def dfs(P,k,chosen):
                if k==1: return bool(P)
                if P.bit_count()<k: return False
                # Color P greedily into independent classes. At most one
                # chosen vertex can come from each class.
                left=P; order=[]; colors=[]; c=0
                while left:
                    c+=1; q=left
                    while q:
                        bit=q&-q; i=bit.bit_length()-1
                        order.append(i); colors.append(c)
                        left^=bit; q&=~(adj[i]|bit)
                if c<k: return False
                for i,c in zip(reversed(order),reversed(colors)):
                    if c<k: return False
                    Q0=P&adj[i]
                    if Q0:
                        for j in chosen:
                            h=int(third[i,j])
                            if h>=0: Q0&=~(1<<h)
                        if dfs(Q0,k-1,chosen+(i,)): return True
                    P&=~(1<<i)
                return False
            return dfs(allowed,need,())

        survivors={}
        for y in range(Q):
            mat=hole[add[y,sums]] & (sums!=y)
            np.fill_diagonal(mat,False)
            adj=[int.from_bytes(v.tobytes(),"little") for v in
                 np.packbits(mat,axis=1,bitorder="little")]
            if clique(adj):
                survivors[y]=adj
        print("rank",r,"pair",a,b,"holes",len(H),"required cap clique",need,
              "single outsider labels passing",len(survivors),flush=True)
        if len(survivors)<n-13:
            stats["single-outsider cap clique exclusion"]+=1
            continue
        # Distinct outsider labels y,z also require y+z not in A.
        # Test all pairs if small; a clique of size n-13 is needed
        # in this second compatibility graph.
        if len(survivors)<=240:
            ys=list(survivors); meet=[0]*len(ys); edges=0
            for i,y in enumerate(ys):
                for j in range(i):
                    z=ys[j]; h=int(pos[add[y,z]])
                    keep=allbits if h<0 else allbits^(1<<h)
                    if clique([p&q for p,q in zip(survivors[y],survivors[z])],keep):
                        meet[i]|=1<<j; meet[j]|=1<<i; edges+=1
            def sizek(P,k):
                if k==0: return True
                while P.bit_count()>=k:
                    t=P&-P; P^=t
                    if sizek(P&meet[t.bit_length()-1],k-1): return True
                return False
            ok=sizek((1<<len(ys))-1,n-13)
            print("  compatible outsider pairs",edges,"enough mutually compatible",ok,flush=True)
            if not ok:
                stats["multiple-outsider cap clique exclusion"]+=1
                continue
        stats["unresolved"]+=1
    print("rank",r,"exact classification of",len(reps),"models",dict(stats),flush=True)

for r in (6,7): test(r)
```
