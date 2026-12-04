```python
from collections import Counter
from functools import lru_cache
from time import monotonic

# Close the fan test under gluing disks along boundary edges. In addition
# to triangle blocks, allow a wheel of any circumference, with any subset
# of its hub triangles marked. No properness is imposed on internal edges.
start = monotonic()
cap = tuple(15 if x.bit_count() >= 3 else x for x in range(16))
down = [1]
for n in range(1,4096):
    k = n & -n
    down.append(down[n-k] | (down[n-k] << k))

@lru_cache(maxsize=60000)
def maximal(T):
    a = []
    while T:
        i = T.bit_length()-1
        a.append(i)
        T &= ~down[i]
    return tuple(a)

# D(a,b): ordered root edge. W(a,b,h): open chain of rim sectors about
# h. Store achievable joint masks, ordered by usefulness for reaching 3.
# Mask 15 means "already sees >=3", not "literally sees all four".
# A path terminal can discard its own mask, but not its color.
def leaf(s,t):
    T = []
    for x in range(4):
        for y in range(4):
            ok = not ((s and x==3) or (t and y==3) or (s and t and x==y))
            a = 0 if s else 1<<y
            b = 0 if t else 1<<x
            T.append(down[a+16*b] if ok else 0)
    return (0,s,t,1,1,tuple(T))

def tri(A,B):
    _,s,j,d,e,L = A
    _,_,t,g,k,R = B
    need = 0 if j else min(3,e+g)
    out = [0]*16
    for x in range(4):
        for y in range(4):
            ll = maximal(L[4*x+y])
            if not ll: continue
            for z in range(4):
                rr = maximal(R[4*y+z])
                if not rr: continue
                val = 0
                for l in ll:
                    a = 0 if s else cap[(l&15)|(1<<z)]
                    for r in rr:
                        if ((l>>4)|(r&15)).bit_count() >= need:
                            b = 0 if t else cap[(r>>4)|(1<<x)]
                            val |= down[a+16*b]
                out[4*x+z] |= val
    return (0,s,t,min(3,d+1),min(3,k+1),tuple(out))

def wedge(A,mark):
    _,s,t,d,e,T = A
    out = [0]*64
    for x in range(4):
        for y in range(4):
            for h in range(4):
                if mark and len({x,y,h})!=3: continue
                H = 15 if mark else (1<<x)|(1<<y)
                val = 0
                for r in maximal(T[4*x+y]):
                    a = 0 if s else 15 if mark else cap[(r&15)|(1<<h)]
                    b = 0 if t else 15 if mark else cap[(r>>4)|(1<<h)]
                    val |= down[a+16*b+256*H]
                out[16*x+4*y+h] = val
    return (1,s,t,min(3,d+1+mark),min(3,e+1+mark),tuple(out))

@lru_cache(maxsize=120000)
def glue_masks(ll,rr,need):
    val = 0
    for l in maximal(ll):
        a = l&15; y=(l>>4)&15; h=l>>8
        for r in maximal(rr):
            if (y|(r&15)).bit_count()>=need:
                val |= down[a+(r&240)+256*cap[h|(r>>8)]]
    return val

def append_sector(A,B):
    _,s,j,d,e,L = A
    _,_,t,g,k,R = B
    # The two pieces share exactly v,h. Their neighborhoods at v
    # overlap in h; each supplies at least one other, distinct neighbor.
    need = 0 if j else 3
    assert min(e,g)>=2
    out = [0]*64
    for x in range(4):
        for z in range(4):
            for h in range(4):
                val=0
                for y in range(4):
                    l=L[16*x+4*y+h]; r=R[16*y+4*z+h]
                    if l and r:
                        val |= glue_masks(l,r,need)
                out[16*x+4*z+h]=val
    return (2,s,t,d,k,tuple(out))

def close_wheel(A,mark):
    stage,s,t,d,e,T=A
    assert stage==2  # at least two sectors, hence no pre-existing root edge
    out=[0]*16
    for x in range(4):
        for z in range(4):
            for h in range(4):
                if mark and len({x,z,h})!=3: continue
                for r in maximal(T[16*x+4*z+h]):
                    if not mark and r>>8!=15: continue
                    a=0 if s else 15 if mark else cap[(r&15)|(1<<z)]
                    b=0 if t else 15 if mark else cap[((r>>4)&15)|(1<<x)]
                    out[4*x+z] |= down[a+16*b]
    return (0,s,t,min(3,d+1+mark),min(3,e+1+mark),tuple(out))

def accepts(A):
    _,s,t,d,e,T=A
    return any((s or (r&15).bit_count()>=d) and (t or (r>>4).bit_count()>=e)
               for q in T for r in maximal(q))

groups={}
ids={}
shapes=[]
def insert(A,shape):
    group=groups.setdefault(A[:-1],{})
    T=A[-1]
    def sub(U,V):
        return all(a&b==a for a,b in zip(U,V))
    if any(sub(U,T) for U in group):
        return 0
    if A[0]==0 and not accepts(A):
        print("Rejecting state; derivation (not yet a full-graph certificate):",shape,flush=True)
        for i,desc in enumerate(shapes): print(i,desc)
        raise SystemExit
    for U in [U for U in group if sub(T,U)]:
        del group[U]
    assert A not in ids
    ids[A]=len(shapes)
    shapes.append(shape)
    group[T]=ids[A]
    return 1

for s,t in ((0,0),(1,0),(1,1)):
    insert(leaf(s,t),("boundary_edge",s,t))

done=set()
ops=Counter()
def perform(op,A,B=None,mark=None):
    a=ids[A]; b=None if B is None else ids[B]
    key=(op,a,b,mark)
    if key in done: return 0
    done.add(key)
    ops[op]+=1
    if len(done)%256==0 and monotonic()-start>215:
        print("Time stop, no fixed-point claim:",dict(ops),
              "active",dict(Counter({i:sum(len(g) for k,g in groups.items() if k[0]==i)
                                     for i in range(3)})),flush=True)
        raise SystemExit
    if op=="triangle": S=tri(A,B)
    elif op=="sector": S=wedge(A,mark)
    elif op=="append": S=append_sector(A,B)
    else: S=close_wheel(A,mark)
    return insert(S,key)

for rnd in range(100):
    X=[k+(T,) for k,g in groups.items() for T in g]
    D=[A for A in X if A[0]==0]
    W=[A for A in X if A[0]>0]
    one=[A for A in W if A[0]==1]
    add=0
    for A in D:
        for B in D:
            if A[2]==B[1]:
                add+=perform("triangle",A,B)
        for m in (0,1):
            add+=perform("sector",A,mark=m)
    for A in W:
        if A[0]==2:
            for m in (0,1):
                add+=perform("close",A,mark=m)
        for B in one:
            if A[2]==B[1]:
                add+=perform("append",A,B)
    print("round",rnd+1,"disk / single-sector / longer-chain",len(D),len(one),
          len(W)-len(one),"new minima",add,"transitions",len(done),
          "seconds",round(monotonic()-start,2),flush=True)
    if add==0:
        print("FIXED POINT",dict(ops),"disk groups",
              [(k[1:],len(g)) for k,g in sorted(groups.items()) if k[0]==0],
              flush=True)
        break
```
