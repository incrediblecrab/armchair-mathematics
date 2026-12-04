```python
from collections import Counter
from itertools import combinations_with_replacement, product
from math import gcd, lcm
from functools import reduce

orders = (1, 2, 3, 4, 6, 12)
D = {1:(1,-1), 2:(1,1), 3:(1,1,1), 4:(1,0,1),
     6:(1,-1,1), 12:(1,0,-1,0,1)}
deg = {d:len(v)-1 for d,v in D.items()}

def multiply(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return tuple(out)

def det(w):
    return reduce(multiply, (D[d] for d in w), (1,))

def power(w,e):
    return tuple(sorted(j for d in w for j in [d//gcd(d,e)]*(deg[d]//deg[d//gcd(d,e)])))

def values(w,k):
    return det(w)[k] if 0 <= k <= sum(deg[d] for d in w) else 0

def raysets(w,cap):
    lens = [s for s in orders if s>1 and lcm(*(d for d in w if s%d==0))==s]
    def visit(i,room,ls):
        if i==len(lens):
            if sum(ls)>=9 and all(sum(s%d==0 for s in ls)>=w.count(d) for d in set(w)):
                yield ls
            return
        s=lens[i]
        for n in range(room//s+1):
            yield from visit(i+1,room-n*s,ls+(s,)*n)
    yield from visit(0,cap,())

def bad_facet_profiles(w,ls,k):
    # Counts in each distinct ray orbit. Independence bounds the count
    # from one orbit by the dimension of its largest cyclic submodule.
    limits = [sum(deg[d] for d in set(w) if s%d==0) for s in ls]
    def visit(i,room,sums,used):
        if (sums>>k)&1:
            return
        if room==0:
            yield used
            return
        if i==len(ls) or sum(limits[i:])<room:
            return
        for n in range(min(limits[i],room)+1):
            yield from visit(i+1,room-n,sums|(sums<<n),used|((n>0)<<i))
    masks=list(visit(0,8,1,0))
    return len(masks), reduce(int.__or__,masks,0)==(1<<len(ls))-1

# Cross-check the only mixed fixed-slice row without enumerating graded
# representation profiles. g^2 and g^4 fix the same plane pointwise.
w0=(2,2,3,12)
v6,v3=power(w0,2),power(w0,4)
assert v6.count(1)==v3.count(1)==2
modes=[]
for a,b in combinations_with_replacement((1,2,3,6),2):
    consumed=Counter(d for s in (a,b) for d in orders if s%d==0)
    if consumed-Counter(v6):
        continue
    # The g^2 cycles have odd length here, so squaring preserves them.
    assert a%2 and b%2
    rest=tuple((Counter(v3)-consumed).elements())
    modes.append(((a,b),tuple(min(values(rest,4-shift) for shift in shifts)
                              for shifts in ((0,),(a,b),(a+b,)))))
print("shared fixed plane: W(g^2), W(g^4), carrier lengths and order-3 bounds:",v6,v3,modes)
lo=[min(vals[j] for _,vals in modes) for j in range(3)]
# The induced generator is -I on this plane: >=4 rays, hence h_1>=2.
plane3=lo[0]+2*lo[1]+lo[2]

print("k W c raysets after-facet-orbit-cover bad-count-profiles witness lower-bound-on-trace-sum")
for k in (3,4):
    for w in sorted(w for n in range(1,9) for w in combinations_with_replacement(orders[1:],n)
                    if sum(deg[d] for d in w)==8 and lcm(*w)==12):
        c=values(w,k)
        if c>=0:
            continue
        lslist=list(raysets(w,8-4*c))
        scans=[bad_facet_profiles(w,ls,k) for ls in lslist]
        if k==3:
            v=power(w,2)
            assert 1 not in v
            o,val=6,values(v,k)
            # Other nongenerator terms have prime-power order.
        elif w==(2,2,2,2,12):
            v=power(w,3)
            assert 1 not in v
            o,val=4,values(v,k)
        elif w==w0:
            o,val=3,plane3
        else:
            v=power(w,4)
            assert 1 not in v
            o,val=3,values(v,k)
        # For o=3 or 4 use H_2+2H_6>=0. For each row h_k>=1.
        bound=1+2*val+4*c
        assert bound>0
        print(k,w,c,len(lslist),sum(b for _,b in scans),sum(a for a,_ in scans),
              (o,val),bound)
```
