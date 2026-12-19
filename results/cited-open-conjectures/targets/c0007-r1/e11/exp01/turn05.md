```python
from itertools import combinations
from collections import Counter
import hashlib
import numpy as np

# Test whether the two-end inequality can ever cut a pair already allowed
# by the disjoint, locally determined slots of the rowmin/colmax peeling.
h = np.arange(32768, dtype=np.uint32)
pc = np.array([i.bit_count() for i in range(512)], dtype=np.int16)
free = {p: 1 << j for j,p in enumerate(combinations(range(6),2))}

def ap(q):
    a,b,c,d,e,f = q
    return ((a,f),(b,f),(b,e),(c,e),(c,d))

def data(n):
    E = {p:(h & bit)!=0 for p,bit in free.items()}
    if n==7:
        for i in range(6):
            E[i,6] = np.ones(h.size,bool)
    ok = np.ones(h.size,bool)
    for Q in combinations(range(n),6):
        ok &= ~np.logical_and.reduce([E[p] for p in ap(Q)])
    return E,ok

def direct_gain(n,left,ok):
    # Old vertices have IDs 0,...,n-1, and x,y are the first and second
    # new vertices. Enumerate the required edges on every ordered six-set.
    x,y = n,n+1
    order = [y,x,*range(n)] if left else [*range(n),x,y]
    first,second = {},{}
    for Q in combinations(order,6):
        if x not in Q and y not in Q: continue
        old = firstbits = 0
        for a,b in ap(Q):
            if y in (a,b): continue
            if x in (a,b):
                firstbits |= 1 << (b if a==x else a)
            else:
                p=tuple(sorted((a,b)))
                old |= free.get(p,0)  # all nonfree old edges are blue fan edges
        if y not in Q:
            first[old,firstbits]=True
        else:
            # At the left, Q forbids choosing f. At the right, a witnessed
            # start b forbids choosing b together with ANY smaller vertex.
            v=Q[-1] if left else Q[1]
            second[old,firstbits]=second.get((old,firstbits),0) | (1<<v)
    first=[(w,(h&o)==o) for o,w in first]
    second=[(w,np.where((h&o)==o,z,0).astype(np.uint16))
            for (o,w),z in second.items()]
    D=np.zeros(h.size,np.int16)
    for q in range(1<<n):
        eligible=ok.copy()
        for w,z in first:
            if q&w==w: eligible &= ~z
        forb=np.zeros(h.size,np.uint16)
        for w,z in second:
            if q&w==w: forb |= z
        # The maximum second degree is n+1-|forb| in either direction:
        # on the right, take vertex 0 and all nonforbidden vertices. Any
        # neighbourhood can have at most one forbidden vertex, its minimum;
        # replacing it by 0 never decreases its size.
        best=np.maximum(q.bit_count()-4,q.bit_count()+n+1-pc[forb]-8)
        D=np.maximum(D,np.where(eligible,best,0))
    return np.where(ok,D,-1).astype(np.int8)

def local_deficits(E,n,ok):
    H=dict(E)
    rowdef=np.zeros(h.size,np.int16)
    coldef=rowdef.copy()
    for step,(axis,reverse) in enumerate(((0,False),(1,True),(0,False),(1,False))):
        H2={}
        for i in range(n):
            seen=np.zeros(h.size,bool)
            for p in sorted((p for p in H if p[axis]==i),reverse=reverse):
                H2[p]=seen&H[p]
                seen=seen|H[p]
            possible=(i<n-1-step if axis==0 else i>=step+1)
            if possible:
                if axis==0: rowdef += ~seen
                else: coldef += ~seen
            else: assert not seen.any()
        H=H2
    assert not np.logical_or.reduce(list(H.values()))[ok].any()
    assert np.all((rowdef+coldef)[ok] ==
                  4*n-10-np.sum(list(E.values()),axis=0)[ok])
    return coldef,rowdef

def local_red_ok(E,k):
    a=np.ones(len(h),bool)
    for q in combinations(range(6),k):
        a &= np.logical_or.reduce([E[p] for p in combinations(q,2)])
    return a

E,ok=data(6)
L=direct_gain(6,True,ok); R=direct_gain(6,False,ok)
lc,rr=local_deficits(E,6,ok)
G,ok7=data(7)
J=direct_gain(7,False,ok7)
_,rc=local_deficits(G,7,ok7)
digest=hashlib.sha256(L.tobytes()+R.tobytes()+J.tobytes()).hexdigest()
print("independent direct six-set table digest",digest)
assert digest=="dbbebfe65b8bce65df72bcc559f1721221481a558ef54bb44578e4632b69c3f1"
for label,g,d,valid in (("left6",L,lc,ok),("right6",R,rr,ok),("fan-right7",J,rc,ok7)):
    gap=(d-g)[valid]
    print(label,"peeling deficit minus gain:",sorted(Counter(map(int,gap)).items()))
    assert np.min(gap)>=0
assert np.array_equal(J[ok7]==0,G[4,5][ok7])
assert np.array_equal(J[ok7]<=1,(G[3,4]|G[3,5]|G[4,5])[ok7])

A=ok & local_red_ok(E,4)
def pairs(a,b,l,r,slack):
    return sum(int(np.sum(a&(l==i)))*int(np.sum(b&(r<=slack-i)))
               for i in range(slack+1))

for k in (5,3):
    B=ok7 & local_red_ok(G,k)
    for budget in (89,90):
        s=90-budget
        p=pairs(A,B,L,J,s)
        q=pairs(A,B,lc,rc,s)
        both=0
        for i in range(s+1):
            for j in range(s-i+1):
                both+=pairs(A&(lc==i),B&(rc==j),L,J,s)
        print("right red clique forbidden, budget, passing gain, passing local slots, passing both:",
              k,budget,p,q,both)
        assert q==both
print("fixed zero-gain pair local column/row deficits:",int(lc[0x70ff]),int(rc[0x572e]))
```
