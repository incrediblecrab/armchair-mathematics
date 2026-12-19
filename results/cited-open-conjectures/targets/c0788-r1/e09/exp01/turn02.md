```python
from pathlib import Path
from itertools import permutations, product
from functools import cache, lru_cache
from collections import Counter
from math import prod, comb
import hashlib, json
import numpy as np

raw = Path("/tmp/harborth14-residual-pzh0g3g3.json").read_bytes()
assert hashlib.sha256(raw).hexdigest() == "d93bf691098f13b7652874b8c7b2be1103555020a8e8707bb8c11e87185a44eb"
shapes = [tuple(map(tuple, rows)) for rows in json.loads(raw)]
assert len(shapes) == len(set(shapes)) == 490

# The only quotient symmetry used below is ONE common affine map.
# Its action on a 14-point quotient sum is q -> u*q + 14*v = u*q.
maps = [tuple((u*b+v) % 7 for b in range(7)) for u in range(1,7) for v in range(7)]
assert len(set(maps)) == 42 and all(len(set(p)) == 7 for p in maps)
BAD = -1000

@cache
def row(z):
    labs = sorted(set(permutations(z)))
    index = {x:i for i,x in enumerate(labs)}
    seen, reps, weights = set(), [], []
    for i,x in enumerate(labs):
        if i not in seen:
            orbit = {index[tuple(x[b] for b in p)] for p in maps}
            assert i in orbit and seen.isdisjoint(orbit)
            seen.update(orbit)
            reps.append(i)
            weights.append(len(orbit))
    assert len(seen) == sum(weights) == len(labs)

    # Maximum slack at each (length, quotient sum), for every actual row labeling.
    caps = np.asarray(labs, dtype=np.int16)
    d = np.full((len(labs),15,7), BAD, dtype=np.int16)
    d[:,0,0] = 0
    for b in range(7):
        c = caps[:,b,None,None]
        old, d = d, d.copy()
        for k in range(1, int(c.max())+1):
            v = np.roll(old[:,:-k], k*b, axis=2) + k*(c-k)
            np.maximum(d[:,k:], np.where(c >= k, v, BAD), out=d[:,k:])
        d[d < 0] = BAD
    return labs, np.asarray(reps), np.asarray(weights,dtype=np.int64), d

@lru_cache(maxsize=32)
def half(z, w, anchored):
    _, reps, _, X = row(z)
    Y = row(w)[3]
    if anchored:
        X = X[reps]
    # At even length, zero F_2^2 sum means all four row totals have
    # equal parity. Store their required parity and half the pair length.
    M = np.full((len(X),len(Y),2,8,7), BAD, dtype=np.int16)
    for t in range(min(14,sum(z))+1):
        for u in range(t % 2, min(14-t,sum(w))+1, 2):
            dest = M[:,:,t%2,(t+u)//2,:]
            for q in range(7):
                if np.any(X[:,t,q] >= 0):
                    v = X[:,t,q,None,None] + np.roll(Y[:,u,:],q,axis=1)[None,:,:]
                    np.maximum(dest,v,out=dest)
    M[M < 0] = BAD
    return M.reshape(-1,2,8,7)

def full_dp(rows):
    # Independent unsplit cell DP, used to check the reported minimum witness.
    d = np.full((15,4,7),BAD,dtype=np.int16)
    d[0,0,0] = 0
    for a,z in enumerate(rows):
        for b,c in enumerate(z):
            old, d = d, d.copy()
            for k in range(1,c+1):
                prev = old[:-k][:,np.arange(4) ^ (a*(k%2)),:]
                v = np.roll(prev,k*b,axis=2) + k*(c-k)
                np.maximum(d[k:],v,out=d[k:])
            d[d < 0] = BAD
    return max(-1,int(d[14,0,0]))

minima = []
global_min = 100
evaluations = covered = failed = 0
for Z in shapes:
    sizes = [len(row(z)[0]) for z in Z]
    options = []
    for a,b in permutations(range(4),2):
        c,e = sorted(set(range(4))-{a,b})
        l = len(row(Z[a])[1])*sizes[b]
        r = sizes[c]*sizes[e]
        options.append((l*r+30*(l+r),max(l,r),a,b,c,e))
    _,_,a,b,c,e = min(options)
    # Anchor row a only. Every labeling of b,c,e remains present, in the
    # SAME coordinates; the anchor's orbit size restores original counts.
    L = half(Z[a],Z[b],True).reshape(-1,112)
    R0 = half(Z[c],Z[e],False)
    R = np.take(R0[:,:,::-1,:],(-np.arange(7))%7,axis=3).reshape(-1,112)
    weights = np.repeat(row(Z[a])[2],sizes[b])
    assert len(L) == len(weights)
    assert int(weights.sum())*len(R) == prod(sizes)
    covered += prod(sizes)
    evaluations += len(L)*len(R)
    local_min = 100
    step = max(1,16384//len(R))
    for start in range(0,len(L),step):
        # Complementary half-states: same parity, lengths adding to 14,
        # opposite quotient residues. This computes the actual maximum,
        # not a lower bound or a truncated slack.
        best = (L[start:start+step,None,:]+R[None,:,:]).max(axis=2)
        best[best < 0] = -1
        failed += int((best < 6).sum(axis=1) @ weights[start:start+len(best)])
        m = int(best.min())
        local_min = min(local_min,m)
        if m < global_min:
            global_min = m
            il,ir = np.unravel_index(best.argmin(),best.shape)
            ia,ib = divmod(int(il)+start,sizes[b])
            ic,ie = divmod(int(ir),sizes[e])
            witness = [None]*4
            witness[a] = row(Z[a])[0][row(Z[a])[1][ia]]
            for j,h in ((b,ib),(c,ic),(e,ie)):
                witness[j] = row(Z[j])[0][h]
            assert full_dp(witness) == global_min
    minima.append(local_min)

assert covered == 431327645
print("regenerated residual shapes:",len(shapes))
print("common-affine anchor representatives evaluated:",evaluations)
print("labeled arrays covered, before anchor normalization:",covered)
print("labeled arrays with terminal maximum < 6:",failed)
print("histogram of minimum terminal maximum per shape:",sorted(Counter(minima).items()))
print("global residual minimum, also checked by unsplit DP:",global_min)
print("capacity rows attaining it (columns b=0,...,6):",witness)
print("SHA256 of residual-order minima (offset by 1):",hashlib.sha256(bytes(x+1 for x in minima)).hexdigest())

# Independently verify the lift inequalities in F_7 using actual sumsets.
bits = [tuple(i for i in range(7) if m>>i&1) for m in range(128)]
for m,A in enumerate(bits):
    sums = [set() for _ in range(len(A)+1)]
    s = m
    while True:
        sums[len(bits[s])].add(sum(bits[s]) % 7)
        if not s:
            break
        s = (s-1)&m
    assert all(len(S) >= min(7,1+k*(len(A)-k)) for k,S in enumerate(sums))
for A,B in product(bits[1:], repeat=2):
    assert len({(a+b)%7 for a in A for b in B}) >= min(7,len(A)+len(B)-1)
print("lift checks:",sum(len(A)+1 for A in bits),"restricted-sum cases;",127**2,"sumset pairs")

# Direct certificate for the lower bound in the n=14 instance.
d = np.zeros((15,14,14),dtype=np.int64)
d[0,0,0] = 1
for x,y in product(range(14),range(2)):
    for j in range(14,0,-1):
        d[j] += np.roll(d[j-1],(x,y),axis=(0,1))
assert int(d[14].sum()) == comb(28,14)
print("C14 x {0,1}: D14(0) =",int(d[14,0,0]),"; all 14-subsets =",int(d[14].sum()))
```
