```python
from collections import Counter, defaultdict
from functools import lru_cache
from time import monotonic

# Extend the boundary-path test to arbitrarily many adjacent interior
# vertices. An open fan W(a,b;h) can be transferred to a fresh hub k
# by adding the two triangles ahk,bhk, independently marked. Hub h is
# then internal and must meet its threshold. These transfers and fan
# concatenations allow branching trees of interior hubs, not just wheels.
start=monotonic()
cap=[15 if m.bit_count()>=3 else m for m in range(16)]
down=[1]
for i in range(1,4096):
    b=i&-i
    down.append(down[i-b]|(down[i-b]<<b))

@lru_cache(maxsize=60000)
def maxima(T):
    out=[]
    while T:
        i=T.bit_length()-1
        out.append(i)
        T &= ~down[i]
    return tuple(out)

# Types: 0 disk rooted at edge ab; 1 open fan containing edge ab;
# 2 open fan without edge ab. Only type 2 can be closed by adding ab.
# Boundary labels on the exposed arc read 1*0*: exactly the vertices in
# P have label 1. The root edge is chosen outside the path's edge set.
def leaf(s,t):
    T=[]
    for x in range(4):
        for y in range(4):
            ok=not ((s and x==3) or (t and y==3) or (s and t and x==y))
            i=(0 if s else 1<<y)+16*(0 if t else 1<<x)
            T.append(down[i] if ok else 0)
    return 0,s,t,1,1,tuple(T)

def tri(A,B,m):
    _,s,j,d,e,L=A
    _,_,t,g,k,R=B
    need=0 if j or m else min(3,e+g)
    out=[0]*16
    for x in range(4):
        for y in range(4):
            ll=maxima(L[4*x+y])
            if not ll: continue
            for z in range(4):
                if m and len({x,y,z})!=3: continue
                rr=maxima(R[4*y+z])
                for l in ll:
                    a=0 if s else 15 if m else cap[(l&15)|(1<<z)]
                    for r in rr:
                        if ((l>>4)|(r&15)).bit_count()>=need:
                            b=0 if t else 15 if m else cap[(r>>4)|(1<<x)]
                            out[4*x+z] |= down[a+16*b]
    return 0,s,t,min(3,d+1+m),min(3,k+1+m),tuple(out)

def sector(A,m):
    _,s,t,d,e,T=A
    out=[0]*64
    for x in range(4):
        for y in range(4):
            for h in range(4):
                if m and len({x,y,h})!=3: continue
                H=15 if m else (1<<x)|(1<<y)
                for r in maxima(T[4*x+y]):
                    a=0 if s else 15 if m else cap[(r&15)|(1<<h)]
                    b=0 if t else 15 if m else cap[(r>>4)|(1<<h)]
                    out[16*x+4*y+h] |= down[a+16*b+256*H]
    return 1,s,t,min(3,d+1+m),min(3,e+1+m),tuple(out)

def transfer(A,m):
    stage,s,t,d,e,T=A
    ml=m&1; mr=m>>1
    out=[0]*64
    for x in range(4):
        for y in range(4):
            for h in range(4):
                rs=maxima(T[16*x+4*y+h])
                if not rs: continue
                for k in range(4):
                    if ml and len({x,h,k})!=3: continue
                    if mr and len({y,h,k})!=3: continue
                    K=15 if m else cap[(1<<x)|(1<<y)|(1<<h)]
                    for r in rs:
                        if not m and ((r>>8)|(1<<k)).bit_count()<3: continue
                        a=0 if s else 15 if ml else cap[(r&15)|(1<<k)]
                        b=0 if t else 15 if mr else cap[((r>>4)&15)|(1<<k)]
                        out[16*x+4*y+k] |= down[a+16*b+256*K]
    return stage,s,t,min(3,d+1+ml),min(3,e+1+mr),tuple(out)

@lru_cache(maxsize=120000)
def joint(l,r,need):
    v=0
    for a in maxima(l):
        for b in maxima(r):
            if (((a>>4)&15)|(b&15)).bit_count()>=need:
                v |= down[(a&15)+(b&240)+256*cap[(a>>8)|(b>>8)]]
    return v

def append(A,B):
    _,s,j,d,e,L=A
    _,_,t,g,k,R=B
    assert min(e,g)>=2
    # The common rim vertex has one shared neighbor h and at least
    # one private neighbor in each piece. Its actual degree is >=3.
    need=0 if j else 3
    out=[0]*64
    for x in range(4):
        for z in range(4):
            for h in range(4):
                val=0
                for y in range(4):
                    l=L[16*x+4*y+h]; r=R[16*y+4*z+h]
                    if l and r: val |= joint(l,r,need)
                out[16*x+4*z+h]=val
    return 2,s,t,d,k,tuple(out)

def close(A,m):
    stage,s,t,d,e,T=A
    assert stage==2
    out=[0]*16
    for x in range(4):
        for z in range(4):
            for h in range(4):
                if m and len({x,z,h})!=3: continue
                for r in maxima(T[16*x+4*z+h]):
                    if not m and r>>8!=15: continue
                    a=0 if s else 15 if m else cap[(r&15)|(1<<z)]
                    b=0 if t else 15 if m else cap[((r>>4)&15)|(1<<x)]
                    out[4*x+z] |= down[a+16*b]
    return 0,s,t,min(3,d+1+m),min(3,e+1+m),tuple(out)

def accepts(A):
    _,s,t,d,e,T=A
    return any((s or (r&15).bit_count()>=d) and (t or (r>>4).bit_count()>=e)
               for q in T for r in maxima(q))

groups=defaultdict(set)
ids={}
shapes=[]
def insert(A,shape):
    group=groups[A[:-1]]; T=A[-1]
    def sub(U,V):
        return all(a&b==a for a,b in zip(U,V))
    if any(sub(U,T) for U in group): return 0
    if A[0]==0 and not accepts(A):
        print("Rejecting derivation; requires independent assembled-graph check:",shape,flush=True)
        for i,desc in enumerate(shapes): print(i,desc)
        raise SystemExit
    group.difference_update([U for U in group if sub(T,U)])
    assert A not in ids
    ids[A]=len(shapes); shapes.append(shape); group.add(T)
    return 1

for s,t in ((0,0),(1,0),(1,1)):
    insert(leaf(s,t),("boundary edge",s,t))
done=set(); ops=Counter()
def act(fun,A,B=None,m=None):
    key=(fun.__name__,ids[A],None if B is None else ids[B],m)
    if key in done: return 0
    done.add(key); ops[fun.__name__]+=1
    args=(A,) if B is None else (A,B)
    S=fun(*args) if m is None else fun(*args,m)
    return insert(S,key)

for rnd in range(100):
    X=[k+(T,) for k,g in groups.items() for T in g]
    D=[A for A in X if A[0]==0]; W=[A for A in X if A[0]!=0]
    add=0
    for A in D:
        for B in D:
            if A[2]==B[1]:
                for m in (0,1): add+=act(tri,A,B,m)
        for m in (0,1): add+=act(sector,A,m=m)
    for A in W:
        for m in range(4): add+=act(transfer,A,m=m)
        if A[0]==2:
            for m in (0,1): add+=act(close,A,m=m)
        for B in W:
            if A[2]==B[1]: add+=act(append,A,B)
        if monotonic()-start>215:
            print("Time stop, no closure claim",dict(ops),flush=True)
            raise SystemExit
    print("round",rnd+1,"active by type",dict(Counter(A[0] for A in X)),
          "new minima",add,"transitions",len(done),"elapsed",round(monotonic()-start,2),flush=True)
    if not add:
        print("FIXED POINT",dict(ops),"all active disk states accept:",all(map(accepts,D)))
        print("disk minima by (on-left,on-right,degree-left,degree-right)",
              [(k[1:],len(g)) for k,g in sorted(groups.items()) if k[0]==0])
        break
```
