```python
from time import monotonic
import numpy as np
from sympy import prevprime

n = 8224
groups = [(231,238,7963),(435,438,7759),(831,833,7369),(941,944,7253),
          (1121,1121,7079),(1277,1280,6917),(1703,1710,6491),
          (1803,1803,6397),(2027,2027,6173),(2245,2249,5953),
          (2445,2448,5749)]
individual = [(231,238),(435,438),(585,587),(773,774),(813,813),(831,838),
              (941,944),(1121,1121),(1277,1280),(1703,1710),(1803,1803),
              (2027,2027),(2243,2255),(2445,2448),(2601,2611),(2615,2615),
              (3077,3078)]
possible_first = {i for a,b in individual for i in range(a,b+1)}

def signed(d):
    v = [1]
    for i in range(1,4073):
        v.append(-v[-1]*(d+1-i)//i)
    return v

B = signed(n)
H = [0] + [-x for x in signed(n-2)[:-1]]
C = signed(n-3)
U32, U64 = np.uint32, np.uint64
LO = U64(0xffffffff)
ONE = 65537

def add2(a,b,p):
    z = a+b
    return z-(((z+U32((32768-p)*ONE)) & U32(0x80008000)) >> U32(15))*U32(p)

def ternary_parts(I,p,odd,sgn):
    cols = [(sgn*(n-2*i if odd else 1)*B[i] % p,
             sgn*(n-2*i if odd else 1)*H[i] % p) for i in I]
    x = -sum(b for b,h in cols)%p if odd else 0
    y = -sum(h for b,h in cols)%p if odd else 0
    v = np.array([(x<<16)|y],dtype=np.uint32)
    for x,y in cols:
        w = add2(v,U32((x<<16)|y),p)
        v = np.concatenate((v,w,add2(w,U32((x<<16)|y),p)))
    return v

def chunks(I,p,odd,sgn):
    cut = min(9,len(I))
    low = ternary_parts(I[:cut],p,odd,sgn)
    for j,c in enumerate(ternary_parts(I[cut:],p,odd,sgn)):
        yield j*len(low),add2(low,c,p)

def packed(keys,offset):
    v = keys.astype(np.uint64)
    v <<= U64(32)
    v |= np.arange(offset,offset+len(keys),dtype=np.uint64)
    return v

A = 3**8
lut1 = np.zeros(A,dtype=np.uint32)
lut2 = lut1.copy()
w = np.arange(A,dtype=np.uint32)
for j in range(8):
    lut1 |= ((w%3==1).astype(np.uint32)<<U32(j))
    lut2 |= ((w%3==2).astype(np.uint32)<<U32(j))
    w //= 3

def decode(v,tab):
    return tab[v%A] | (tab[v//A]<<U32(8))

def matches(lo,hi):
    take = np.flatnonzero(hi>lo)
    count = hi[take]-lo[take]
    rep = np.repeat(take,count)
    idx = np.repeat(lo[take]-(np.cumsum(count)-count),count)+np.arange(len(rep))
    return rep,idx

# Even tests 1,k(n-k) act on S=L+R. The two odd tests are these
# times n-2k and act on D=L-R. Encode each separately as a ternary
# MITM, then enforce the exact Boolean coupling: |D|=1 iff S=1.
def folded(I,p,odd):
    k = len(I)//2
    J,K = I[:k],I[k:]
    assert max(len(J),len(K))<=16
    right = np.empty(3**len(K),dtype=np.uint64)
    for a,v in chunks(K,p,odd,-1):
        right[a:a+len(v)] = packed(v,a)
    right.sort()
    full = U32((1<<len(I))-1)
    out = []
    for a,v in chunks(J,p,odd,1):
        left = packed(v,a)
        left.sort()
        lower = left & ~LO
        lo = np.searchsorted(right,lower)
        hi = np.searchsorted(right,lower|LO,"right")
        u,z = matches(lo,hi)
        if not len(u):
            continue
        i = left[u].astype(np.uint32)
        j = right[z].astype(np.uint32)
        mid = decode(i,lut1) | (decode(j,lut1)<<U32(k))
        twos = decode(i,lut2) | (decode(j,lut2)<<U32(k))
        support = full^mid if odd else mid
        out.append((support.astype(np.uint64)<<U64(32))|twos.astype(np.uint64))
    return np.concatenate(out)

def first(x):
    return (x & -x).bit_length()-1

def root(t0,t1,p):
    I = tuple(range(t0+1,n-p+1))
    e = folded(I,p,False)
    d = folded(I,p,True)
    d.sort()
    full = (1<<len(I))-1
    states = []
    all_pairs = 0
    for a in range(0,len(e),65536):
        v = e[a:a+65536]
        lower = v & ~LO
        lo = np.searchsorted(d,lower)
        hi = np.searchsorted(d,lower|LO,"right")
        u,z = matches(lo,hi)
        all_pairs += len(u)
        for ev,od in zip(v[u].tolist(),d[z].tolist()):
            s1,s2 = ev>>32,ev&0xffffffff
            pos = od&0xffffffff
            L,R = s2|pos,s2|(s1^pos)
            if not (L|R) or L<R:
                continue
            t = t0+first(L|R)
            if t>t1:
                continue
            a0,a1 = ((L<<1)^R)&full,(L^(R<<1))&full
            if any(x and t0+first(x) not in possible_first for x in (a0,a1)):
                continue
            states.append((L,R))
    return I,states,(len(e),len(d),all_pairs)

one = sum(1<<(16*j) for j in range(4))
def add4(a,b,p):
    z = a+b
    return z-(((z+U64((32768-p)*one)) & U64(32768*one))>>U64(15))*U64(p)

def col(p,i,rev,sgn):
    c = [sgn*C[i-j]%p for j in range(4)]
    if rev:
        c.reverse()
    return U64(sum(x<<(16*j) for j,x in enumerate(c)))

def words(p,I,rev):
    v = np.zeros(1,dtype=np.uint64)
    for i in I:
        v = np.concatenate((v,add4(v,col(p,i,rev,1),p)))
    return v

def residual(p,I,L,R):
    v = U64(0)
    for j,i in enumerate(I):
        if (L>>j)&1: v = add4(v,col(p,i,False,-1),p)
        if (R>>j)&1: v = add4(v,col(p,i,True,1),p)
    return v

def extend(q,I,states,E):
    l,r = words(q,E,False),words(q,E,True)
    order = np.argsort(l)
    sr = l[order]
    out = []
    for L,R in states:
        v = add4(r,residual(q,I,L,R),q)
        lo = np.searchsorted(sr,v)
        keep = np.flatnonzero(sr[np.minimum(lo,len(sr)-1)]==v)
        for j in keep.tolist():
            hi = np.searchsorted(sr,v[j],"right")
            for h in order[lo[j]:hi].tolist():
                out.append((L|(h<<len(I)),R|(j<<len(I))))
    return out

start = monotonic()
done = set()
all_remaining = {i for a,b,p in groups for i in range(a,b+1)}
for a,b,p in sorted(groups,key=lambda g:(n-g[2]-g[0],g[0])):
    if monotonic()-start > 215:
        break
    I,states,counts = root(a,b,p)
    assert all(residual(p,I,L,R)==0 for L,R in states)
    trace = [(p,len(states))]
    for step in range(4):
        if not states:
            break
        q = int(prevprime(p))
        E = tuple(range(I[-1]+1,n-q+1))
        if len(E)>19 or len(states)*(1<<len(E))>90000000:
            break
        states = extend(q,I,states,E)
        I += E
        p = q
        trace.append((p,len(states)))
        if monotonic()-start>245:
            break
    keep = {a+first(L|R) for L,R in states}
    all_remaining -= set(range(a,b+1))-keep
    done.update(range(a,b+1))
    print("group",a,b,"even/odd ternary,joined ordered Boolean",counts,
          "normalized & extended",trace,"first indices left",sorted(keep),
          "elapsed",round(monotonic()-start,1),flush=True)
print("processed",len(done),"of 43; unexcluded including unprocessed",sorted(all_remaining))
```
