```python
from itertools import product, combinations_with_replacement
from collections import Counter, defaultdict

# Independently verify the q=4 base classification by enumerating selected
# multiplicities, not by shifting residue bitsets.
q = 4
pools = [defaultdict(list), defaultdict(list)]
axis_cache = {}
def profile(a, side):
    zero, *rest = a
    axes, diag = tuple(rest[:4]), rest[4]
    key = (axes, diag, side)
    if key not in axis_cache:
        bucket = [0]*(sum(axes)+diag+1)
        for x in product(*(range(c+1) for c in axes)):
            sx = sum(x)
            for d in range(diag+1):
                # Negate all low tags for intersection with high residues.
                r = sum(((xi + (-d if side and i<2 else d)) % 4) << (2*i)
                        for i,xi in enumerate(x))
                bucket[sx+d] |= 1 << r
        axis_cache[key] = bucket
    b = axis_cache[key]
    p = []
    for t in (0,8,16,24):
        mask = 0
        for u in range(max(0,t-zero), min(t+1,len(b))):
            mask |= b[u]
        p.append(mask)
    return p

for a in product(range(8),repeat=6):
    s = sum(a)
    if not (15<=s<=22 and sum(x>=4 for x in a)<=1):
        continue
    for side in range(2):
        p = profile(a,side)
        if not (p[1]&1):
            pools[side][s].append((a,p))

def slopes(i):
    return tuple(1+(k==i) for k in range(5))
def control(Q,i):
    return tuple(Q*v-1 for v in slopes(i))+(0,)

controls = {control(4,i)+control(4,j) for i,j in product(range(5),repeat=2)}
downs = {tuple(x-(k==u) for k,x in enumerate(c))
         for c in controls for u in range(12) if c[u]}
for total,expected in [(39,set()),(38,controls),(37,downs)]:
    got=set()
    trials=0
    for s,aa in pools[0].items():
        for a,p in aa:
            for b,r in pools[1][total-s]:
                trials+=1
                if not any(p[3-j]&r[j] for j in range(4)):
                    got.add(a+b)
    print("q=4 total,trials,exceptions,missing-from-prediction,extra:",
          total,trials,len(got),len(expected-got),len(got-expected),flush=True)
    assert got==expected

# Can the affine 3-deletion certificates start at Q=4 rather than 8?
# An admissible carry has a unit witness fitting the linear capacity slopes.
def bysum(bounds,s):
    return [v for v in product(*(range(b+1) for b in bounds)) if sum(v)==s]

def carries(A,B):
    for j in (1,2):
        seen={}
        for v in bysum(A,6-2*j):
            for w in bysum(B,2*j):
                k=tuple(vi-wi for vi,wi in zip(v[1:],w[1:]))
                seen[k]=(v+(0,),w+(0,))
        for k,(v,w) in seen.items():
            yield j,k,v,w

def verify(Q,c,j,k,x,y):
    assert all(0<=a<=b for a,b in zip(x+y,c))
    assert (sum(x),sum(y))==((6-2*j)*Q,2*j*Q)
    assert all(x[i]-y[i]+x[5]+s*y[5]==Q*ki
               for i,s,ki in zip(range(1,5),(1,1,-1,-1),k))

def cert(Q,c,patterns):
    H,L=c[:6],c[6:]
    for j,k,v,w in patterns:
        for d,e in product(range(H[5]+1),range(L[5]+1)):
            t=[Q*ki-d-sign*e for ki,sign in zip(k,(1,1,-1,-1))]
            lo=[max(0,-a) for a in t]
            hi=[min(l,h-a) for a,h,l in zip(t,H[1:5],L[1:5])]
            if any(u>v_ for u,v_ in zip(lo,hi)):
                continue
            X,Y=(6-2*j)*Q-d-sum(t),2*j*Q-e
            W=max(sum(lo),X-H[0],Y-L[0])
            if W>min(sum(hi),X,Y):
                continue
            r=W-sum(lo)
            for i in range(4):
                inc=min(r,hi[i]-lo[i])
                lo[i]+=inc
                r-=inc
            x=(X-W,*(u+a for u,a in zip(lo,t)),d)
            y=(Y-W,*lo,e)
            verify(Q,c,j,k,x,y)
            return j,k,v,w

for Q in (4,):
    hist=Counter()
    for i,j in product(range(5),repeat=2):
        A,B=slopes(i),slopes(j)
        patterns=list(carries(A,B))
        base=control(Q,i)[:5]+(1,)+control(Q,j)[:5]+(1,)
        for I in combinations_with_replacement(range(12),3):
            c=list(base)
            for u in I:
                c[u]-=1
            if min(c)<0 or not(c[5]+c[11]):
                continue
            t=cert(Q,c,patterns)
            if t:
                h,k,v,w=t
                verify(1,A+(0,)+B+(0,),h,k,v,w)
            hist[(c[5]+c[11],bool(t))]+=1
    print("affine certificates starting Q=4: (diagonals,found) -> tables:",sorted(hist.items()))
```
