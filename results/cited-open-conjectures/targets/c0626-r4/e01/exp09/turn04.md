```python
from itertools import combinations_with_replacement
from collections import Counter
import numpy as np

# Exhaust opposite flags in C2 + C4^3. In forward order the three
# ordinary layers consist of three arbitrary terms of e_i+<e_j:j<i>.
# Add a cap (1,c) with arbitrary c in C4^3 and close with minus the
# total. Reverse the long-coordinate order for the other flag.
q, D, target = 4, 11, 12
v = np.arange(64)
def pack(x,y,z):
    return x%4 + 4*(y%4) + 16*(z%4)
x,y,z = v%4,(v//4)%4,v//16
def outer(a):
    return a[:,None]+a[None,:]
add = pack(outer(x),outer(y),outer(z))
neg = pack(-x,-y,-z)
rev = pack(z,y,x)
idx = np.arange(8)
sub = ((idx[:,None]>>np.arange(3))&1)
def layers(choices):
    triples = np.array(list(combinations_with_replacement(choices,3)))
    vals = pack(x[triples]@sub.T, y[triples]@sub.T, z[triples]@sub.T)
    return triples,vals
p2,s2 = layers(range(4,8))
p3,s3 = layers(range(16,32))
n = len(p2)*len(p3)
L = (np.arange(4)[:,None,None]+sub.sum(axis=1)[None,:,None]+sub.sum(axis=1)[None,None,:])
assert n == 16320
ordinary = np.zeros((n,D+1,64),dtype=bool)
sums = np.zeros(n,dtype=int)
for i,labels in enumerate(s2):
    block = slice(i*len(p3),(i+1)*len(p3))
    short = add[np.arange(4)[:,None],labels]
    total = add[short[None,:,:,None],s3[:,None,None,:]]
    ordinary[block][np.arange(len(p3))[:,None,None,None],L,total] = True
    sums[block] = total[:,-1,-1,-1]
even = ordinary | ordinary[:,::-1,:][:,:,neg]
full = (1<<n)-1

def index(B):
    # At (t,g), mask of reverse profiles supplying (target-t,-g).
    C = np.zeros((D+1,64,n),dtype=bool)
    for t in range(1,D+1):
        C[t] = B[:,target-t,:][:,rev[neg]].T
    chunks = np.packbits(C.reshape(-1,n),axis=1,bitorder='little')
    masks = [int.from_bytes(row.tobytes(),'little') for row in chunks]
    order = np.array(sorted(range(len(masks)),key=lambda k:-masks[k].bit_count()))
    return order, [full^masks[k] for k in order]

def search(A,B,previous=None):
    order,missing = index(B)
    A = np.ascontiguousarray(A.reshape(n,-1)[:,order])
    result = []
    for i,row in enumerate(A):
        mask = full if previous is None else previous[i]
        if mask:
            for k in np.flatnonzero(row):
                mask &= missing[k]
                if not mask:
                    break
        result.append(mask)
    return result

hard0 = search(ordinary,ordinary)
hard = search(even,even,hard0)
n0 = sum(k.bit_count() for k in hard0)
nh = sum(k.bit_count() for k in hard)
print("D, target, pairs of ordinary profiles, cap choices per pair:",D,target,n*n,64**2)
print("pairs needing specials:",n0,"pairs not covered by even selections in each flag:",nh,flush=True)

# For each remaining pair, compute the exact allowed cap sums after
# taking ten ordinary terms; a target must use one special per flag.
def loose(i,j):
    allowed = np.zeros(64,dtype=bool)
    for t in range(1,10):
        a = np.flatnonzero(ordinary[i,t])
        b = rev[np.flatnonzero(ordinary[j,10-t])]
        allowed[neg[add[a[:,None],b]]] = True
        if allowed.all(): break
    if allowed.all(): return 0,None
    ac = add[neg[sums[i]],neg]
    bc = add[rev[neg[sums[j]]],neg]
    ok = allowed[add] | allowed[add[ac,:]] | allowed[add[:,bc]] | allowed[add[ac,:][:,bc]]
    misses = np.argwhere(~ok)
    return len(misses), (misses[0].tolist() if len(misses) else None)
def sequence(i,c,reverse):
    i2,i3 = divmod(i,len(p3))
    a = [1]*3 + p2[i2].tolist() + p3[i3].tolist()
    a = [(0,int(rev[t] if reverse else t)) for t in a]
    a += [(1,c),(1,int(add[neg[c],rev[neg[sums[i]]] if reverse else neg[sums[i]]]))]
    return a
if nh <= 200000:
    fail = 0
    example = None
    for i,mask in enumerate(hard):
        while mask:
            bit = mask & -mask
            j = bit.bit_length()-1
            mask ^= bit
            cnt,cap = loose(i,j)
            fail += cnt
            if cnt and example is None:
                S = sequence(i,cap[0],False) + sequence(j,cap[1],True)
                dp = np.zeros((target+1,2,64),dtype=np.int64)
                dp[0,0,0] = 1
                for a,g in S:
                    dp[1:] += dp[:-1][:,np.arange(2)^a,:][:,:,add[v,neg[g]]]
                assert dp[target,0,0] == 0
                example = [(a,g%4,(g//4)%4,g//16) for a,g in S]
    print("ordered capped profile pairs:",n*n*64**2,"N12=0:",fail,"first example:",example)
else:
    print("cap-dependent pairs left for a batched test:",nh)
```
