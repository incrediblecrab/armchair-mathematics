```python
from math import comb
from fractions import Fraction
import numpy as np

n, m = 8281, 8278
def band(a,b):
    return set(range(a,b+1))
known = band(0,288) | band(4001,4280) | band(7993,8281)
states = [frozenset()]
rep = 0x0001000100010001
def pack(v):
    return sum(int(z) << (16*i) for i,z in enumerate(v))
def add(x,y,p):
    z = x+y
    flags = ((z+np.uint64((32768-p)*rep)) & np.uint64(32768*rep)) >> np.uint64(15)
    return z-flags*np.uint64(p)
def subs(keys,p):
    v = np.empty(1 << len(keys),np.uint64)
    v[0] = 0
    for j,key in enumerate(keys):
        d = 1 << j
        v[d:2*d] = add(v[:d],np.uint64(key),p)
    return v
def ranges(xs):
    ans = []
    for k in sorted(xs):
        if ans and k==ans[-1][1]+1:
            ans[-1]=(ans[-1][0],k)
        else:
            ans.append((k,k))
    return ans

# Generate A+B only in the requested first-coordinate bucket. Labels are
# the unpermuted subset ranks in A and B; repeated residues stay distinct.
def bucket_setup(A,B,p):
    a0 = (A & np.uint64(65535)).astype(np.int32)
    b0 = (B & np.uint64(65535)).astype(np.int32)
    ix = np.argsort(b0,kind="stable").astype(np.int32)
    starts = np.searchsorted(b0[ix],np.arange(p+1)).astype(np.int32)
    B = B[ix]
    ar = np.arange(len(A),dtype=np.int32)
    def get(e):
        v = (e-a0)%p
        begin = starts[v]
        counts = starts[v+1]-begin
        ends = counts.cumsum(dtype=np.int32)
        ai = np.repeat(ar,counts)
        bi = np.arange(len(ai),dtype=np.int32)+(begin+counts-ends)[ai]
        return add(A[ai],B[bi],p),ai,ix[bi]
    return get

def join(p):
    global states,known
    a,r = divmod(m,p)
    low = [(-1)**i * comb(r,i) % p for i in range(r+1)]
    high = [(-1)**i * comb(a,i) % p for i in range(a+1)]
    def coeff(i):
        j,u = divmod(i,p)
        return high[j]*low[u]%p if 0<=j<=a and u<=r else 0
    cols = {k:tuple(coeff(k-t) for t in range(4))
            for j in range(a+1) for k in range(j*p,j*p+r+4)}
    new = sorted(cols.keys()-known)
    g = (len(states)-1).bit_length()
    h = len(new)+g
    lens = [h//4+(i<h%4) for i in range(4)]
    lens.sort()
    lens[-1] -= g
    assert min(lens)>=0 and sum(lens)==len(new)
    cuts = [0]
    for v in lens:
        cuts.append(cuts[-1]+v)
    groups = []
    for i in range(4):
        sign = 1 if i<2 else -1
        groups.append(subs([pack(tuple(sign*z%p for z in cols[k]))
                            for k in new[cuts[i]:cuts[i+1]]],p))
    offsets = np.array([pack(tuple(-sum(cols[k][t] for k in st if k in cols)%p
                                   for t in range(4))) for st in states],dtype=np.uint64)
    groups[3] = add(offsets[:,None],groups[3][None,:],p).ravel()
    left = bucket_setup(*groups[:2],p)
    right = bucket_setup(*groups[2:],p)
    result = []
    seenL = seenR = 0
    for e in range(p):
        lk,la,lb = left(e)
        rk,ra,rb = right(e)
        seenL += len(lk)
        seenR += len(rk)
        if not len(lk) or not len(rk):
            continue
        ordL = np.argsort(lk)
        ordered = lk[ordL]
        ordR = np.argsort(rk)
        queried = rk[ordR]
        pos = np.searchsorted(ordered,queried)
        for ii in np.flatnonzero(ordered[np.minimum(pos,len(ordered)-1)]==queried):
            ir = ordR[ii]
            ix = int(pos[ii])
            while ix<len(ordered) and ordered[ix]==queried[ii]:
                il = ordL[ix]
                stid,last = divmod(int(rb[ir]),1<<lens[3])
                mask = (int(la[il]) | (int(lb[il])<<cuts[1]) |
                        (int(ra[ir])<<cuts[2]) | (last<<cuts[3]))
                st = states[stid] | frozenset(k for j,k in enumerate(new) if mask>>j&1)
                assert all(sum(cols[k][t] for k in st if k in cols)%p==0 for t in range(4))
                result.append(st)
                ix += 1
    assert seenL*seenR == (1<<len(new))*len(states)
    assert frozenset() in result and len(result)==len(set(result))
    states,known = result,known | cols.keys()
    print(p,"new",len(new),"enumerated half-labels",seenL,seenR,
          "labeled matches",len(states),"nonempty",sum(bool(st) for st in states),flush=True)

join(3989)
join(7963)
print("assigned intervals:",ranges(known))
print("possible occupied folded indices:",ranges({min(k,n-k) for st in states for k in st}))
print("surviving labels:",[sorted(st) for st in states][:24])
```
