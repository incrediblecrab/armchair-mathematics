```python
from functools import lru_cache
from collections import Counter
from itertools import product

# q=2, arbitrary d: the P endpoint uses only 1,2, so every column
# has height <=2. The Q endpoint and the mixed test each have one 3.
# Test whether deleting that 3 reduces the problem to SL2 exactly,
# and whether each possible row of the 3 contributes in a fixed ratio.

@lru_cache(None)
def spins(fs):
    if not fs:
        return (1,)
    x = fs[-1]
    prev = spins(fs[:-1])
    v = [0]*(len(prev)+x)
    for a,m in enumerate(prev):
        if m:
            for b in range(abs(x-a),x+a+1,2):
                v[b] += m
    return tuple(v)

def mult(fs,k):
    v = spins(tuple(sorted(x for x in fs if x)))
    return v[k] if k<len(v) else 0

def deleted(f,h,i,M):
    # h[i] = overlap with previous row, h[0]=0.
    # The single 3 must terminate a row at an outer corner.
    if not (h[i] or f[i]):
        return 0
    x = [M*a for a in f]
    if h[i]:
        x[i-1] += 1
    else:
        x[i] -= 1
    total = mult(x,M-1)
    if not any(h[:i]):
        # A 3 read before the first 2 is forbidden. When no earlier
        # overlap forces a 2, an all-1 prefix selects the top spin.
        total -= mult([sum(x[:i])]+x[i:],M-1)
    assert total>=0
    return total

def oracle(r,h,cap):
    # Independent LR word enumeration, cell by cell, recording row of 3.
    offsets = [0]*len(r)
    for i in reversed(range(1,len(r))):
        offsets[i-1] = offsets[i]+r[i]-h[i]
    cells = [(i,j) for i in range(len(r))
             for j in reversed(range(offsets[i],offsets[i]+r[i]))]
    tab,used,out = {},[0]*len(cap),Counter()
    def fill(t,row3):
        if t==len(cells):
            out[row3] += 1
            return
        i,j=cells[t]
        for c in range(tab.get((i-1,j),-1)+1,tab.get((i,j+1),len(cap)-1)+1):
            if used[c]==cap[c] or (c and used[c]==used[c-1]):
                continue
            used[c]+=1
            tab[i,j]=c
            fill(t+1,i if c==2 else row3)
            used[c]-=1
            del tab[i,j]
    fill(0,-1)
    return out

def shapes(left,r,h,d):
    if not left:
        yield r,h
        return
    for t in range(1,min(d,left)+1):
        for k in range(min(t,r[-1]-h[-1] if r else 0)+1):
            yield from shapes(left-t,r+(t,),h+(k,),d)

hist=Counter()
for d in range(1,6):
    checked=mixed=0
    for r,h in shapes(2*d+1,(),(),d):
        f=tuple(x-y-z for x,y,z in zip(r,h,h[1:]+(0,)))
        P=mult(f,1)
        if P not in (1,2):
            continue
        Q=[deleted(f,h,i,1) for i in range(len(f))]
        L=[deleted(f,h,i,2) for i in range(len(f))]
        assert L==[P*x for x in Q],(d,r,h,f,P,Q,L)
        checked+=1
        if sorted((P,sum(Q)))==[1,2]:
            hist[d,P,sum(Q),sum(L)]+=1
            # Exhaustive independent cell checks through d=4, then a sample.
            if d<=4 or mixed%31==0:
                assert oracle(r,h,(d+1,d))==Counter({-1:P})
                assert oracle(r,h,(d,d,1))==Counter(dict(enumerate(Q)))
                assert oracle(tuple(2*x for x in r),tuple(2*x for x in h),
                              (2*d+1,2*d,1))==Counter(dict(enumerate(L)))
            mixed+=1
    print("d",d,"P=1 or 2:",checked,"endpoint hits:",mixed,flush=True)
print("histogram (d,P,Q,L)",sorted(hist.items()),flush=True)

# Magnitudes of overlaps disappear from deleted(). Test the local identity
# on larger free-length vectors, including degenerate polygons with many
# positive sides; independently test the prefix correction at every split.
def perturbed(f,j,sgn,M):
    x=[M*t for t in f]
    x[j]+=sgn
    return mult(x,M-1)

local=Counter()
for n in range(1,7):
    for f in product(range(5),repeat=n):
        if sum(f)%2!=1:
            continue
        P=mult(f,1)
        if P not in (1,2):
            continue
        p=tuple(x for x in f if x)
        if P==1:
            assert 2*max(p)==sum(p)+1
        else:
            assert len(p)==3 and 2*max(p)<sum(p)
        for i in range(n):
            for j,sgn in ((i,-1),(i-1,1)):
                if j<0 or (sgn<0 and not f[j]):
                    continue
                collapsed=(sum(f[:i]),)+f[i:]
                jj=0 if sgn==1 else 1
                for vec,k,mode in ((f,j,"full"),(collapsed,jj,"prefix")):
                    a=perturbed(vec,k,sgn,1)
                    b=perturbed(vec,k,sgn,2)
                    assert b==P*a,(f,i,j,sgn,mode,P,a,b)
                    local[P,mode]+=1
print("independent local ratio checks",sorted(local.items()))
```
