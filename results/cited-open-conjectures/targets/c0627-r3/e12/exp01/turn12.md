```python
from itertools import product
from collections import Counter
import numpy as np

# The two unresolved scalar-affine pairs both span H=C3^6 in C3^7.
# Test all 969 unordered-by-position, labelled quotient fibre profiles
# of the 17 outsiders, not only those of total quotient sum zero.
w=3**np.arange(6)
G=(np.arange(729)[:,None]//w%3).astype(np.int16)
add=np.stack([((G+g)%3)@w for g in G]).astype(np.int16)
neg=((-G%3)@w).astype(np.int16)

def mask(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def cap_exists(H,k,edges=None):
    if k<=1: return len(H)>=k
    if len(H)<k: return False
    m=len(H); pos=np.full(729,-1,np.int16); pos[H]=np.arange(m)
    third=pos[neg[add[np.ix_(H,H)]]]
    if edges is None:
        edges=np.ones((m,m),bool)
    np.fill_diagonal(edges,False)
    adj=[mask(row) for row in edges]
    def visit(P,need,chosen):
        if need==1: return bool(P)
        if P.bit_count()<need: return False
        rest=P; order=[]; colors=[]; c=0
        while rest:
            c+=1; q=rest
            while q:
                bit=q&-q; i=bit.bit_length()-1
                order.append(i); colors.append(c)
                rest^=bit; q&=~(adj[i]|bit)
        for i,col in zip(reversed(order),reversed(colors)):
            if col<need: return False
            t=P&adj[i]
            for j in chosen:
                b=int(third[i,j])
                if b>=0: t&=~(1<<b)
            if visit(t,need-1,chosen+(i,)): return True
            P&=~(1<<i)
        return False
    return visit((1<<m)-1,k,())

def test(A,v):
    M=np.r_[A,add[v,A]]
    B=np.zeros((19,729),np.int64); B[0,0]=1
    for x in M: B[1:]+=B[:-1][:,add[neg[x]]]
    assert B[18,0]==1 and B[3,0]==0
    holes={h:np.flatnonzero(B[h-3]==0) for h in range(3,18)}
    print("mark",A,"translate",v,"holes h=3..17",
          [len(holes[h]) for h in holes],flush=True)

    def digitsplits(f):
        for a,b,c in product(*(range(x+1) for x in f)):
            if a+b+c>=3 and (b-c)%3==0:
                yield (a+b+c,(a,b,c))

    clique_cache={}; cap_cache={}; delta={}
    for h,H in holes.items():
        d=np.zeros(729,bool)
        if len(H): d[add[np.ix_(H,neg[H])]]=True
        delta[h]=d
    def in_holes(h,k,extra):
        H=holes[h]; k0=(h,k)
        if len(H)<k: return False
        if k<=1 or len(H)>190: return True
        if k0 not in cap_cache: cap_cache[k0]=cap_exists(H,k)
        if not cap_cache[k0] or not extra: return cap_cache[k0]
        if k0 not in clique_cache:
            hole=B[h-3]==0; sums=add[np.ix_(H,H)]
            good=False
            for y in range(729):
                edges=hole[add[y,sums]]&(sums!=y)
                if max(edges.sum(axis=1))>=k-1 and cap_exists(H,k,edges):
                    good=True; break
            clique_cache[k0]=good
        return clique_cache[k0]

    stats=Counter(); rem=[]
    for f0 in range(18):
        for f1 in range(18-f0):
            f=(f0,f1,17-f0-f1)
            splits=list(digitsplits(f))
            if any(not len(holes[h]) for h,s in splits):
                stats["full H layer hit"]+=1; continue
            ok=True
            for j,size in enumerate(f):
                if size<=2: continue
                relevant={h for h,s in splits if 0<s[j]<size}
                d=np.ones(729,bool)
                for h in relevant: d&=delta[h]
                # Translate one site to zero. All other differences belong
                # to every relevant H_h-H_h. The distinct sites form a cap.
                cand=np.flatnonzero(d)
                if len(cand)<(size+1)//2 or (len(cand)<=190 and not
                    cap_exists(cand,(size+1)//2,d[add[np.ix_(cand,neg[cand])]])):
                    ok=False; break
            if not ok:
                stats["within-fibre difference intersection"]+=1; continue
            jobs=set()
            for h,s in splits:
                for size,t in zip(f,s):
                    if 0<t<size:
                        # Complementation within a fibre replaces its holes
                        # by a reflected translate, preserving both tests.
                        for j in (t,size-t):
                            jobs.add((h,min(j+1,(size+1)//2),j+2<=size))
            for h,k,extra in sorted(jobs,key=lambda p:(len(holes[p[0]]),-p[1],-p[2])):
                if not in_holes(h,k,extra):
                    ok=False; break
            if ok: rem.append(f)
            else: stats["one-fibre cap/prefix clique"]+=1
    print("exact quotient classification",dict(stats),"survivors",len(rem),rem,
          "cached extra-outsider tests",clique_cache,flush=True)

test([211,178,1,132,3,9,27,81,0],243)
test([332,1,3,396,9,27,81,243,0],0)
```
