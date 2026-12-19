```python
from math import comb
from functools import lru_cache
from collections import Counter

def ci(*ds):
    h=(1,)
    for d in ds:
        h=tuple(sum(h[max(0,i-d+1):i+1]) for i in range(len(h)+d-1))
    return h

@lru_cache(None)
def mac(i,n):
    if not n: return 0
    if not i: return 4
    left=n; v=0
    for j in range(i,0,-1):
        if not left: break
        k=j
        while comb(k+1,j)<=left: k+=1
        left-=comb(k,j); v+=comb(k+1,j+1)
    return v-int(i>=3)

@lru_cache(None)
def table(C):
    s=len(C)-1
    return tuple(tuple(max(y for y in range(C[i+1]+1)
                      if y<=mac(i,x) and C[i]-x<=mac(s-i-1,C[i+1]-y))
                  for x in range(n+1)) for i,n in enumerate(C[:-1]))

E=ci(3,4,4,4); C=ci(2,3,4,4); L=ci(3,4,4)
D=ci(2,2,4,4); P=ci(4,4)
def at(p,i): return p[i] if 0<=i<len(p) else 0
def ref(p,G): return tuple(n-at(p,len(G)-1-i) for i,n in enumerate(G))
def inside(p,G):
    if any(n>at(G,i) for i,n in enumerate(p)): return False
    return all(at(p,i+1)<=t[at(p,i)] for i,t in enumerate(table(G)))

def splits(h,A,B,d):
    # Return all viable trace choices per degree, with transition masks.
    layers=[]; good=1
    for i in reversed(range(len(h))):
        nxt=at(h,i+1); yindex=i-d
        e=[]
        for x in range(at(A,i)+1):
            y=h[i]-x
            if not 0<=y<=at(B,yindex):
                e.append(0); continue
            u=table(A)[i][x] if i<len(A)-1 else 0
            v=table(B)[yindex][y] if 0<=yindex<len(B)-1 else int(yindex==-1)
            lo=max(0,nxt-v); hi=min(nxt,u)
            e.append(((((1<<(hi-lo+1))-1)<<lo)&good) if lo<=hi else 0)
        good=sum(1<<j for j,t in enumerate(e) if t)
        if not good: return None
        layers.append(e)
    return list(reversed(layers))

def extreme(h,edges,B,d):
    x=h[0]; a=[]
    for e in edges:
        a.append(x); x=e[x].bit_length()-1
    return tuple(a),tuple(at(h,i+d)-at(a,i+d) for i in range(len(B)))

def precedes(p,q):
    return all(v<=at(q,i) for i,v in enumerate(p))

@lru_cache(None)
def newtests(p):
    # All four original factor quotients and their linked partners contain F.
    e=p[1]
    if e<4:
        # In embedding dimension 3 the irreducible F is nonzero modulo
        # the one linear equation. In smaller dimensions use quartics only.
        if not inside(p,L if e==3 else ci(*([4]*e))): return False
    n=10-p[2]
    if n<2: return True
    # If all n quadrics share a linear factor, its colon kills n linears.
    # Otherwise we can link by (2,2,4,4).
    if not inside(p,D):
        if n>4: return False
        small=ci(*([4]*(4-n)))
        if splits(p,L,small,1) is None: return False
    # P(I_2) meets the rank-at-most-two locus when n >= 4.
    # Link this split quadric together with the same irreducible F.
    if n>=4:
        ed=splits(p,L,L,1)
        if ed is None: return False
        a,b=extreme(p,ed,L,1)
        if not precedes(b,a): return False
    return True

def candidates(h):
    ed=splits(h,C,C,2)
    if ed is None: return []
    maxa,minb=extreme(h,ed,C,2)
    if not precedes(minb,maxa): return []
    out=[]
    def walk(a):
        i=len(a)-1; x=a[-1]
        if x<at(minb,i) or h[i]-x>at(maxa,i-2): return
        if i==len(h)-1:
            t=a[:len(C)]
            b=tuple(h[j+2]-a[j+2] for j in range(len(C)))
            if all(newtests(p) for p in (t,b,ref(t,C),ref(b,C))):
                out.append((t,b))
            return
        mask=ed[i][x]
        while mask:
            z=mask & -mask; mask-=z
            walk(a+(z.bit_length()-1,))
    walk((1,))
    return out

def full(h):
    i=len(h)-1; rem=101-sum(h)
    if i==11:
        if rem==0: yield h
        return
    for n in range(min(rem,table(E)[i][h[-1]],16 if i==3 else E[i+1])+1):
        yield from full(h+(n,))

stats=Counter(); dist=Counter(); examples=[]
for h in full((1,4,10,19)):
    stats['full']+=1
    opts=candidates(h)
    if not opts: continue
    stats['one viable order']+=1
    same=next(((a,b) for a,b in opts if precedes(b,a)),None)
    both=((same,same) if same else
          next((((a,b),(c,d)) for i,(a,b) in enumerate(opts) for c,d in opts[:i]
                if precedes(b,c) and precedes(d,a)),None))
    if both:
        stats['two viable orders']+=1; dist[h[4]]+=1
        if len(examples)<10: examples.append((h,ref(h,E),both))
print("profile counts with auxiliary quadric links:",stats,dist)
print("independent side profiles tested:",newtests.cache_info())
for row in examples: print(*row)
```
