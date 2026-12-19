```python
import itertools as it
from collections import Counter
from functools import lru_cache

M = [x for x in range(256) if x.bit_count() == 3]
def coord(t):
    x,y,z=t
    return ((x&y).bit_count(),(x&z).bit_count(),(y&z).bit_count(),(x&y&z).bit_count())
rep={}
for y,z in it.product(M,repeat=2):
    t=(M[0],y,z)
    rep.setdefault(coord(t),t)
points=sorted(rep)
idx={p:i for i,p in enumerate(points)}

groups={
    (0,0,0): [3,72,8389120,176,16780288,33820672,16985522176,111470608384,
              115769638912,6848503856,6848506880,11416461456,11416727552,
              106251248640,106268028928,223207440384,223211503616,257567047680],
    (0,0,1): [4,141734051840], (0,1,0): [256,146033082368],
    (1,0,0): [17179869184,240518168576], (1,1,1): [137438953472]
}
pattern={v:p for p,vs in groups.items() for v in vs}
B=sorted(pattern)
swap_index=[idx[coord((rep[p][0],rep[p][2],rep[p][1]))] for p in points]
def swap(b):
    return sum(1<<j for i,j in enumerate(swap_index) if b>>i&1)
assert all(swap(b) in pattern for b in B)

# At each outer block the port order is (to 0, to predecessor, to successor)
# in the directed outer cycle 1->2->3->1. D' uses (4,6,6) towards (1,2,3).
def legal(v):
    a,b,c=map(pattern.get,v)
    return not (a[2] and b[2] and c[2]) and not (b[1] and c[0])
def mirror(v):
    a,b,c=v
    return (swap(a),swap(c),swap(b))

def indices(x):
    while x:
        bit=x&-x
        yield bit.bit_length()-1
        x-=bit
dis=[[i for i,x in enumerate(M) if not (x&s)] for s in M]
@lru_cache(None)
def tables(u):
    # L[x,y] is the set of laws realizable with incoming port x, outgoing
    # port y, and the port towards D' disjoint from its fixed mask u.
    L=[[0]*56 for _ in M]
    for x,y in it.product(range(56),repeat=2):
        for z in dis[M.index(u)]:
            L[x][y] |= 1<<idx[coord((M[z],M[x],M[y]))]
    ans={}
    for b in B:
        T=[sum(1<<y for y in range(56) if L[x][y]&b) for x in range(56)]
        row=[]
        for s in range(56):
            dest=0
            for x in dis[s]:
                dest|=T[x]
            row.append(dest)
        ans[b]=tuple(row)
    return ans
@lru_cache(None)
def product(R,S):
    out=[]
    for r in R:
        dest=0
        for j in indices(r):
            dest|=S[j]
        out.append(dest)
    return tuple(out)
@lru_cache(None)
def transpose(R):
    return tuple(sum(1<<s for s,r in enumerate(R) if r>>t&1) for t in range(56))

dpoints=[rep[p] for i,p in enumerate(points) if 131076>>i&1]
def passes(v,d):
    x,y,z=d
    U=product(tables(x)[v[0]],tables(y)[v[1]])
    V=transpose(tables(z)[v[2]])
    return any(s&t for s,t in zip(U,V))

def witness(v,d):
    # Return actual 8-color port masks, not just the boolean matrix product.
    E=[tables(u)[b] for u,b in zip(d,v)]
    for s in range(56):
        for t in indices(E[0][s]):
            for h in indices(E[1][t]):
                if E[2][h]>>s&1:
                    result=[]
                    for b,u,incoming,outgoing in zip(v,d,(s,t,h),(t,h,s)):
                        triple=next((M[z],M[x],M[outgoing])
                                    for x in dis[incoming] for z in dis[M.index(u)]
                                    if b>>idx[coord((M[z],M[x],M[outgoing]))]&1)
                        result.append(triple)
                    assert all(not (d[i]&result[i][0]) and
                               not (result[i][2]&result[(i+1)%3][1]) for i in range(3))
                    return [d]+result
    raise AssertionError("matrix-product witness reconstruction failed")

all_counts=Counter()
orbit_counts=Counter()
examples={}
fail=[]
for v in it.product(B,repeat=3):
    if not legal(v):
        all_counts["triangle"]+=1
        if v<=mirror(v):
            orbit_counts["triangle"]+=1
        continue
    sig=tuple(int(passes(v,d)) for d in dpoints)
    all_counts[sig]+=1
    if v<=mirror(v):
        orbit_counts[sig]+=1
        if not any(sig):
            fail.append(v)
        elif sig not in examples or len(set(v))>len(set(examples[sig])):
            examples[sig]=v
print("fixed D' 8-color masks:",dpoints)
print("labeled counts, signatures in that order:",dict(all_counts))
print("orbit counts:",dict(orbit_counts))
for sig,v in examples.items():
    print("sample",v,sig,"certifying port masks",witness(v,dpoints[sig.index(1)]))
print("8-sample failures:",len(fail),fail[:30])
```
