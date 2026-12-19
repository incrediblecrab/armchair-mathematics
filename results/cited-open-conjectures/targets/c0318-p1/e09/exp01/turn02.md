```python
from functools import cache
from math import comb, factorial
from time import monotonic

def test(w, budget):
    start = monotonic()
    chords = [(a,b) for a in range(w) for b in range(a+2,w)]
    bit = {c:1<<i for i,c in enumerate(chords)}
    @cache
    def tri(a,b):
        if b-a <= 1:
            return (0,)
        return tuple(x|y|bit.get((a,k),0)|bit.get((k,b),0)
                     for k in range(a+1,b) for x in tri(a,k) for y in tri(k,b))
    masks = sorted(set(tri(0,w))-{0}, key=lambda m:(m.bit_count(),m))
    N = len(masks)
    assert N+1 == comb(2*w-2,w-1)//w
    K = w-2
    ALL = (1<<N)-1
    cols = [0]*len(chords)
    layers = [0]*(K+1)
    sizes = [m.bit_count() for m in masks]
    for i,m in enumerate(masks):
        layers[sizes[i]] |= 1<<i
        while m:
            x=m&-m
            cols[x.bit_length()-1] |= 1<<i
            m-=x
    adj = []
    for m in masks:
        s=0
        while m:
            x=m&-m
            s |= cols[x.bit_length()-1]
            m-=x
        adj.append(s)
    def row(k):
        a=15-w
        r=w-1-k
        p=[r+1]
        for c,d in ([(2*a+j,2) for j in range(r-1)]+
                    [(a+j,1) for j in range(r+1,w)]):
            p=[c*x+d*y for x,y in zip(p+[0],[0]+p)]
        return [(r+1)*2**r]+p
    weights = [row(k) for k in range(1,K+1)]
    ear=cols[bit[(0,2)].bit_length()-1]
    def hist(P):
        return [(P&s).bit_count() for s in layers[1:]]
    H=hist(ear)
    objectives=list(zip(*weights))
    target=[sum(x*y for x,y in zip(H,c)) for c in objectives]
    assert target[0]==4**K
    for n in (15,16,24):
        q=n-w
        assert (sum(c*(n-15)**j for j,c in enumerate(target[1:]))*factorial(2*q-1)
                ==factorial(q-1)*factorial(n-1)*comb(2*n-6,n-3)//(n-2))
    print("w",w,"N",N,"layers",hist(ALL),"ear",H,"targets",target,flush=True)
    # Checking prefix dominance first often avoids all polynomial arithmetic.
    def bounded(h):
        s=0
        for x,y in zip(h,H):
            s+=x-y
            if s>0:
                break
        else:
            return True
        return all(sum(x*y for x,y in zip(h,c))<=t for c,t in zip(objectives,target))
    for c in objectives:
        assert all(x>=y for x,y in zip(c,c[1:]))
    stats=[0,0,0,0,0]
    def indices(P):
        while P:
            b=P&-P
            yield b.bit_length()-1
            P-=b
    def dfs(P,forced):
        stats[0]+=1
        if stats[0]%128==0 and monotonic()-start>budget:
            raise TimeoutError
        U=P|forced
        if bounded(hist(U)):
            stats[1]+=1
            return
        # Branch on the first member outside a heavy chord star, rather
        # than enumerating prefixes of the star (all subsets are cliques).
        S=max(cols,key=lambda c:(c&P).bit_count()) & P
        if not bounded(hist(S|forced)):
            return S|forced
        if not S:
            raise AssertionError
        # Assign shortest traces first to classes whose members are disjoint.
        h=hist(forced)
        rem=P
        while rem:
            D=rem
            i=(D&-D).bit_length()-1
            h[sizes[i]-1]+=1
            while D:
                b=D&-D
                rem^=b
                D &= ~adj[b.bit_length()-1]
        if bounded(h):
            stats[2]+=1
            return
        outside=P&~S
        for i in indices(outside):
            b=1<<i
            P^=b
            U=P|forced|b
            if bounded(hist(U)):
                stats[3]+=1
                break
            # A universal vertex can be added to any completion.
            if not (P&~adj[i]):
                forced|=b
                if not bounded(hist(S|forced)):
                    return S|forced
                continue
            ans=dfs(P&adj[i],forced|b)
            if ans is not None:
                return ans
        stats[4]+=1
    try:
        witness=dfs(ALL,0)
        if witness is None:
            print("ALL OBJECTIVES CERTIFIED",w,stats,flush=True)
        else:
            M=[masks[i] for i in indices(witness)]
            assert all(x&y for i,x in enumerate(M) for y in M[:i])
            h=hist(witness)
            vals=[sum(x*y for x,y in zip(h,c)) for c in objectives]
            print("EXCESS",w,"hist",h,"values",vals,"masks",M,flush=True)
            if vals[0]>target[0]:
                n=15
                while True:
                    q=n-w
                    v=sum(h[k-1]*(w-k)*factorial(2*q+w-3-k)//
                          (factorial(q-1)*factorial(q+w-1-k)) for k in range(1,K+1))
                    benchmark=comb(2*n-6,n-3)//(n-2)
                    if v>benchmark:
                        print("FINITE",n,v,benchmark,flush=True)
                        break
                    n*=2
    except TimeoutError:
        print("INCOMPLETE",w,stats,flush=True)

test(8,15)
test(9,35)
```
