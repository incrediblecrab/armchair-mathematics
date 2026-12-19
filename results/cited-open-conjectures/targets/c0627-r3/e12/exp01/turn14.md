```python
from itertools import combinations, combinations_with_replacement, permutations, islice
from collections import Counter
import numpy as np

def space(r):
    w=3**np.arange(r)
    g=(np.arange(3**r)[:,None]//w%3).astype(np.int16)
    neg=((-g%3)@w).astype(np.int16)
    add=np.stack([((g+x)%3)@w for x in g]).astype(np.int16)
    return w,g,neg,add

def shared_seven():
    w,g,neg,add=space(7)
    frames=[[238,239,241,242,220,184,76],[229,230,232,238,242,175,67],
            [201,202,204,210,228,242,39],[121,122,124,130,148,202,242],
            [728,726,722,710,674,566,242]]
    jobs=[(i,243,729) for i in range(4)]+[(4,729,y) for y in
          (729,1,730,4,733,14,743,40,769,125,854,1094)]
    for i,x,y in jobs:
        M=frames[i]+[x,int(neg[x])]+frames[i]+[y,int(neg[y])]
        D=np.zeros((19,len(g)),bool); D[0,0]=True
        for z in M: D[1:] |= D[:-1][:,add[neg[z]]]
        m,h=min((int((~D[h-3]).sum()),h) for h in range(3,16))
        H=np.flatnonzero(~D[h-3]); sums=add[np.ix_(H,H)]
        pos=np.full(len(g),-1,np.int16); pos[H]=np.arange(m)
        third=pos[neg[sums]]
        need=min(h+1,9)
        def cap(adj,P,k,chosen):
            if k==1: return bool(P)
            if P.bit_count()<k: return False
            left=P; order=[]; colors=[]; c=0
            while left:
                c+=1; q=left
                while q:
                    bit=q&-q; j=bit.bit_length()-1
                    order.append(j); colors.append(c)
                    left^=bit; q&=~(adj[j]|bit)
            for j,color in zip(reversed(order),reversed(colors)):
                if color<k: return False
                t=P&adj[j]
                for z in chosen:
                    b=int(third[z,j])
                    if b>=0: t&=~(1<<b)
                if t and cap(adj,t,k-1,chosen+(j,)): return True
                P&=~(1<<j)
            return False
        winners=[]
        for u in range(len(g)):
            E=(~D[h-3,add[u,sums]]) & (sums!=u)
            np.fill_diagonal(E,False)
            if E.sum(axis=1).max()<need-1: continue
            adj=[int.from_bytes(b.tobytes(),"little") for b in
                 np.packbits(E,axis=1,bitorder="little")]
            if cap(adj,(1<<m)-1,need,()): winners.append(u)
        print("shared-seven residual",i,x,y,"h/holes/need/admissible outsiders",
              h,m,need,len(winners),flush=True)

def mark_classes(a):
    w,g,neg,add=space(a); Q=len(g); base=[0]+w.tolist()
    seen=set(); out=[]
    pp=list(permutations(range(a)))
    def orbit(A):
        sites=sorted(set(A.tolist()))
        for o in sites:
            U=add[neg[o],A]
            for bs in combinations([b for b in sites if b!=o],a):
                B=(g[list(bs)]-g[o])%3
                if int(round(np.linalg.det(B)))%3==0: continue
                inv=np.empty(Q,int); inv[(g@B%3)@w]=np.arange(Q)
                C=g[inv[U]]
                for p in pp:
                    seen.add(tuple(sorted((C[:,p]@w).tolist())))
    it=combinations_with_replacement(range(Q),7-a)
    while batch:=list(islice(it,800)):
        b=np.array(batch)
        v=np.column_stack((np.broadcast_to(base,(len(b),len(base))),
                           b,((-1-g[b].sum(axis=1))%3)@w))
        ok=np.ones(len(v),bool)
        for i,j,k in combinations(range(9),3):
            ok&=(add[v[:,i],v[:,j]]!=neg[v[:,k]])
        for A in v[ok]:
            if tuple(sorted(A)) not in seen:
                orbit(A); out.append(A.tolist())
    return out

def rank_four_pairs():
    w,g,neg,add=space(4); Q=len(g)
    marks=mark_classes(4)
    print("rank-four nine representatives",marks,flush=True)
    stats=Counter(); survivors=[]; unfinished=[]
    def bitset(xs):
        return sum(1<<int(i) for i in xs)
    for tag,A in enumerate(marks):
        D=np.zeros((10,Q),bool); D[0,0]=True
        for x in A: D[1:] |= D[:-1][:,add[neg[x]]]
        cap1=~D[2,neg]
        # If t misses Sigma_6(A+B), every i-subsum of B must avoid
        # t-Sigma_(6-i)(A); the reflected (9-i)-subsum is also present.
        for t in np.flatnonzero(~D[6]):
            ok=np.ones((10,Q),bool)
            for i in range(7):
                ok[i]&=~D[6-i,add[t,neg]]
                ok[9-i]&=~D[6-i,add[t]]
            allowed=ok[1]&cap1
            X=np.flatnonzero(allowed)
            if not len(X):
                stats["empty singleton layer"]+=1; continue
            adj0=ok[2,add[np.ix_(X,X)]] & ~D[1,neg[add[np.ix_(X,X)]]]
            # One vertex per potential indexed copy. Predicates on B are
            # hereditary except its final zero sum. Impose sum at depth 8.
            copies=[int(x) for k,x in enumerate(X)
                    for _ in range(1+int(adj0[k,k] and x not in A))]
            m=len(copies); ix=np.array(copies)
            pair=ok[2,add[np.ix_(ix,ix)]] & ~D[1,neg[add[np.ix_(ix,ix)]]]
            nbr=[bitset(np.flatnonzero(v)) for v in pair]
            byval=[bitset(np.flatnonzero(ix==z)) for z in range(Q)]
            nodes=0; found=None
            def descend(P,B,s,F):
                nonlocal nodes,found
                nodes+=1
                if nodes>35000: return 2
                k=9-len(B)
                if k==1:
                    z=int(neg[s])
                    if P&byval[z] and F[1,z]:
                        # In-block triples are tested again from scratch.
                        seq=A+B+[z]
                        E=np.zeros((10,Q),bool); E[0,0]=True
                        for v in seq: E[1:] |= E[:-1][:,add[neg[v]]]
                        assert not E[3,0] and not E[6,t]
                        found=B+[z]; return 1
                    return 0
                last=-1
                while P.bit_count()>=k:
                    bit=P&-P; P^=bit; j=bit.bit_length()-1; z=copies[j]
                    if z==last or not F[1,z]: continue
                    last=z; T=P&nbr[j]
                    for b in B: T&=~byval[int(neg[add[b,z]])]
                    if T.bit_count()<k-1: continue
                    G=F[:-1]&F[1:][:,add[z]]
                    ans=descend(T,B+[z],int(add[s,z]),G)
                    if ans: return ans
                return 0
            status=descend((1<<m)-1,[],0,ok)
            stats[("no completion","actual missing six-layer","node budget")[status]]+=1
            if found is not None: survivors.append((tag,int(t),found))
            if status==2: unfinished.append((tag,int(t)))
    print("span-four pairs with a rank-four mark: target tests",dict(stats),
          "sample surviving (mark ID,missing t,B)",survivors[:8],
          "unfinished",unfinished[:25],flush=True)

shared_seven()
rank_four_pairs()
```
