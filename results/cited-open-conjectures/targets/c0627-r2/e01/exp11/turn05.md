```python
from itertools import product
from functools import lru_cache
from math import comb
import numpy as np

p, D, stride = 9, 36, 37
U = (1, 2, 4, 5, 7, 8)
cols = list(product(range(p), repeat=2))
frames = [(L,R) for L,R in product(cols, repeat=2)
          if (L[0]*R[1]-L[1]*R[0]) % 3]
outer = {}
for L,R in frames:
    if L == min(tuple(u*z % p for z in L) for u in U):
        outer.setdefault(L,R)
outer = list(outer.items())
nf = len(frames)
n = len(outer)*nf

@lru_cache(None)
def tables(H):
    triples = [(x+2*h,y+h,x+y+h) for x,y,h in
               product(range(9),range(5),range(H+1))]
    starts, fwd, rev = [], [], []
    for L,R in outer:
        A = [set() for _ in range(p)]
        for X,Y,d in triples:
            a = -(L[0]*X+L[1]*Y) % p
            b = (R[0]*X+R[1]*Y) % p
            A[a].add((b,d))
        starts.append(A)
    for L,R in frames:
        A,B = [0]*p,[0]*p
        for X,Y,d in triples:
            a = -(L[0]*X+L[1]*Y) % p
            b = (R[0]*X+R[1]*Y) % p
            A[a] |= 1 << (stride*b+d)
            B[a] |= 1 << (stride*b+D-d)
        fwd.append(A)
        rev.append(B)
    return starts,fwd,rev

# A physical outer frame has columns alpha*L, beta*R0+gamma*L.
# Internal coordinate scaling absorbs beta into the second frame.
# At canonical input a, using R0+s*L changes intermediate b to b-s*a.
def profile(idx,a,s,reverse,H):
    oi,fi = divmod(idx,nf)
    starts,fwd,rev = tables(H)
    rows = (rev if reverse else fwd)[fi]
    v = 0
    if reverse:
        for b,d in starts[oi][a]:
            v |= rows[(b-s*a)%p] >> d
    else:
        for b,d in starts[oi][a]:
            v |= rows[(b-s*a)%p] << d
    return v

@lru_cache(40000)
def shears(idx,a,reverse,H):
    if a == 0:
        return (profile(idx,0,0,reverse,H),)*p
    return tuple(profile(idx,a,s,reverse,H) for s in range(p))

# First recover ALL ordered failures at canonical input zero.
width = (p*stride+7)//8
forward0 = [profile(i,0,0,False,4) for i in range(n)]
packed = b''.join(profile(i,0,0,True,4).to_bytes(width,'little') for i in range(n))
arr = np.frombuffer(packed,np.uint8).reshape(n,width)
bits = np.unpackbits(arr,axis=1,bitorder='little')[:,:p*stride]
inv = [int.from_bytes(row.tobytes(),'little') for row in
       np.packbits(bits.T,axis=1,bitorder='little')]
full = (1<<n)-1
keys = sorted(range(len(inv)),key=lambda i:inv[i].bit_count(),reverse=True)
tests = [(1<<i,full^inv[i]) for i in keys if inv[i]]
hard = []
for i,v in enumerate(forward0):
    rem = full
    for bit,absent in tests:
        if v & bit:
            rem &= absent
            if not rem:
                break
    while rem:
        low = rem & -rem
        hard.append((i,low.bit_length()-1))
        rem ^= low
assert len(hard) == 17406
variants = list(product(range(p),range(p),U))
print("prefix pairs, zero-boundary failures, relative variants per pair:",
      n*n,len(hard),len(variants),flush=True)

def real_frames(i,j,s,t,u):
    def prefix(idx,s,alpha):
        oi,fi = divmod(idx,nf)
        L,R = outer[oi]
        return ((tuple(alpha*z%p for z in L),
                 tuple((y+s*x)%p for x,y in zip(L,R))),frames[fi])
    def undo(F):
        L,R = F
        return tuple(-z%p for z in R),tuple(-z%p for z in L)
    A,B = prefix(i,s,1),prefix(j,t,pow(u,-1,p))
    return A+(undo(B[1]),undo(B[0]))

def independent_indexed_count(fs):
    W = 69
    M = []
    for L,R in fs:
        A = [[0]*p for _ in range(p)]
        for x,y,h in product(range(9),range(5),range(6)):
            X,Y = x+2*h,y+h
            a,b = -(L[0]*X+L[1]*Y)%p,(R[0]*X+R[1]*Y)%p
            A[a][b] += comb(8,x)*comb(4,y)*comb(5,h) << (W*(x+y+h))
        M.append(A)
    def mul(A,B):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
    A,B = mul(M[0],M[1]),mul(M[2],M[3])
    return (sum(A[a][b]*B[b][a] for a,b in product(range(p),repeat=2))
            >> (W*D)) & ((1<<W)-1)

hits = [0]*p
hits[0] = (n*n-len(hard))*len(variants)
rescued = 0
for i,j in hard:
    pending = variants
    for a in range(1,p):
        A = shears(i,a,False,4)
        # Reversed-negated path has the same physical incoming residue,
        # but its independently normalized input is u*a for some unit u.
        B = {u:shears(j,u*a%p,True,4) for u in U}
        remain = [(s,t,u) for s,t,u in pending if not (A[s]&B[u][t])]
        hits[a] += len(pending)-len(remain)
        pending = remain
        if not pending:
            break
    for s,t,u in pending:
        if any(shears(i,a,False,5)[s] & shears(j,u*a%p,True,5)[t] for a in range(p)):
            rescued += 1
        else:
            fs = real_frames(i,j,s,t,u)
            count = independent_indexed_count(fs)
            assert count == 0
            print("COUNTEREXAMPLE q=r multiplier data: q=9,r=k=4,length=68",
                  "frames (L,R), rows are u_i,v_i:",fs,"indexed N36:",count,flush=True)
            raise SystemExit
assert sum(hits)+rescued == n*n*len(variants)
print("reduced-cap variants by first successful starting residue 0..8:",hits)
print("needed original h cap:",rescued,"original-cap failures:",0)
print("raw four-frame cycles covered:",nf**4,flush=True)
```
