```python
from itertools import product
from functools import lru_cache
import numpy as np

# Is there a triangulated polygon core for which core-validity ALONE
# forces a conflict at a shared rim supplier? Test the stronger demand
# that the SAME color (3) can help EVERY ear, not just the ears in one
# fan. Thus each degree-2 vertex must see two distinct colors in 0,1,2;
# every vertex of degree >=3 must already see three colors in the core.
bit = [1 << i for i in range(4)]
cap = lambda m: 15 if m.bit_count() >= 3 else m
M = [m for m in range(1,16) if cap(m)==m]
S = [(a,b,m,n) for a,b in product(range(4),repeat=2)
     for m in M if m&bit[b] for n in M if n&bit[a]]
idx = {s:i for i,s in enumerate(S)}
N = len(S)
weak = [[idx[a,b,l,k] for l in M if l&bit[b] and l&m==l
                     for k in M if k&bit[a] and k&n==k] for a,b,m,n in S]
def passes(d,m):
    return m==15 if d>=3 else m.bit_count()==2 and not m&8

# Interval with base edge ab. Join ac and cb using triangle acb.
# At c the two side neighborhoods are disjoint. At a and b the new
# opposite endpoint is precisely the one additional neighbor.
arcs = {}
for d in (2,3):
    u,v,z = [],[],[]
    for i,(a,c,m,n) in enumerate(S):
        for j,(cc,b,k,l) in enumerate(S):
            if c==cc and passes(d,cap(n|k)):
                u.append(i); v.append(j)
                z.append(idx[a,b,cap(m|bit[b]),cap(l|bit[a])])
    arcs[d]=tuple(np.array(x,dtype=np.intp) for x in (u,v,z))
D = np.zeros((N,N),bool)
for i,ls in enumerate(weak): D[i,ls]=True
def pack(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")
@lru_cache(None)
def unpack(k):
    return np.unpackbits(np.frombuffer(k.to_bytes((N+7)//8,"little"),np.uint8),
                         bitorder="little")[:N].astype(bool)
@lru_cache(None)
def join(i,j,d):
    u,v,z=arcs[d]
    active=np.zeros(N,bool)
    active[z[unpack(i)[u]&unpack(j)[v]]]=True
    return pack(D[active].any(axis=0))

base=pack(np.array([m==bit[b] and n==bit[a] for a,b,m,n in S]))
# Bucket by the two endpoint degrees, capped at three. A subset profile
# suffices for proving existence for a superset in every further join.
B={(1,1):{base:"."}}
def add(b,k,w):
    if any((e&k)==e for e in b): return False
    for e in [e for e in b if e&k==k]: del b[e]
    b[k]=w
    return True
end={(a,b):pack(np.array([passes(a,m) and passes(b,n) for _,_,m,n in S]))
     for a,b in product((2,3),repeat=2)}
for depth in range(30):
    old={g:set(rows) for g,rows in B.items()}
    snapshot=[(a,b,k,w) for (a,b),rows in B.items() for k,w in rows.items()]
    for a,c,i,s in snapshot:
        for cc,b,j,t in snapshot:
            g=min(3,a+1),min(3,b+1)
            k=join(i,j,min(3,c+cc))
            add(B.setdefault(g,{}),k,"("+s+t+")")
    fail=[(g,w) for g,rows in B.items() if g in end
          for k,w in rows.items() if not k&end[g]]
    counts={g:len(v) for g,v in sorted(B.items())}
    print("depth",depth+1,"minimal interval profiles",counts,
          "incompatible whole cores",len(fail),flush=True)
    if fail:
        print("first cores (dot=edge, parentheses=triangle join):",
              sorted(fail,key=lambda t:len(t[1]))[:5])
        break
    if old=={g:set(rows) for g,rows in B.items()}:
        print("all polygon sizes closed; joins evaluated:",join.cache_info().misses)
        for g,rows in sorted(B.items()):
            if g in end:
                print("endpoint degrees",g,"minimal profile sizes",
                      sorted(k.bit_count() for k in rows),"terminal witness states",
                      sorted((k&end[g]).bit_count() for k in rows))
        break
    if sum(counts.values())>400:
        print("size guard; only the displayed finite join depths have been checked")
        break
```
