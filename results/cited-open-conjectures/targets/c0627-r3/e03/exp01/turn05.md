```python
import itertools as it
import math
from collections import Counter
import numpy as np

# Batch the even-shift projections, without sampling. For each disjoint
# same-residue pair, its sum is 2*(u,w), with u in F2^4 fixed by the
# projection and w=b_i+t_i+t_j completely free. A projected zero sum
# of 2 or 10 complete pairs gives precisely a 4- or 20-term lift cut:
# XOR of the selected w's must be 1. Three equal u's force a 4-zero.
# Thirteen pairs suffice to cover ALL 35-term tables with <=9 odd classes
# if every 13-pair projection is inconsistent. Inspect 12 pairs as well.

def binary_rank_insert(basis,x):
    while x:
        p = x.bit_length()-1
        if p not in basis:
            basis[p] = x
            return True
        x ^= basis[p]
    return False

# The full affine group on the first four divided coordinates acts on
# pair projections. Translation is valid since both cut lengths are even.
cols = []
for basis in it.permutations(range(1,16),4):
    piv = {}
    if all(binary_rank_insert(piv,x) for x in basis):
        cols.append(basis)
cols = np.asarray(cols,dtype=np.uint8)
linear = np.zeros((len(cols),16),dtype=np.uint8)
for j in range(4):
    z = 1 << j
    linear[:,z:2*z] = linear[:,:z] ^ cols[:,j,None]
aff = (linear[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
assert len(aff) == 322560
del linear,cols

def bits(m):
    return [i for i in range(16) if m >> i & 1]

bit = np.array([1 << i for i in range(16)],dtype=np.uint16)
def images(group,mask):
    out = np.zeros(len(group),dtype=np.uint16)
    for i in bits(mask):
        out |= bit[group[:,i]]
    return out

def projected_tables(n):
    for d in range(n//2+1):
        s = n-2*d
        seenD = set()
        for dd in it.combinations(range(16),d):
            D = sum(1 << x for x in dd)
            if D in seenD:
                continue
            o = images(aff,D)
            seenD.update(map(int,np.unique(o)))
            gd = aff[o == D]
            wD = len(aff)//len(gd)
            seenS = set()
            for ss in it.combinations(bits(65535^D),s):
                S = sum(1 << x for x in ss)
                if S in seenS:
                    continue
                orbit = np.unique(images(gd,S))
                seenS.update(map(int,orbit))
                yield dd,ss,wD*len(orbit)

def cut_space(U):
    basis, equations = {}, []
    for k in (2,10):
        for I in it.combinations(range(len(U)),k):
            u = m = 0
            for i in I:
                u ^= U[i]
                m |= 1 << i
            if u:
                continue
            row,d,trace = m,1,1 << len(equations)
            equations.append(m)
            while row and (p := row.bit_length()-1) in basis:
                a,e,c = basis[p]
                row ^= a
                d ^= e
                trace ^= c
            if row:
                basis[row.bit_length()-1] = row,d,trace
            elif d:
                cert = [a for j,a in enumerate(equations) if trace >> j & 1]
                xor = 0
                for a in cert:
                    assert a.bit_count() in (2,10)
                    assert all(sum((U[i]>>j)&1 for i in range(len(U)) if a>>i&1)%2 == 0
                               for j in range(4))
                    xor ^= a
                assert not xor and len(cert)%2 == 1
                return None,cert
    return basis,[]

def solutions(basis,n):
    free = [i for i in range(n) if i not in basis]
    piv = sorted(basis.items())
    for z in range(1 << len(free)):
        t = sum(((z>>j)&1) << i for j,i in enumerate(free))
        for p,(row,d,_) in piv:
            t |= (d ^ ((row&t).bit_count()&1)) << p
        yield t

def xor_layer(A,k):
    dp = [{0}] + [set() for _ in range(k)]
    for i,a in enumerate(A):
        for j in range(min(i+1,k),0,-1):
            dp[j].update(x^a for x in dp[j-1])
    return dp[k]

for n in (13,12):
    counts,weights,sizes,holes = Counter(),Counter(),Counter(),Counter()
    examples = {}
    for dd,ss,w in projected_tables(n):
        U = tuple(x for x in dd for _ in range(2)) + ss
        basis,cert = cut_space(U)
        key = "excluded" if basis is None else "survives pair cuts"
        counts[key] += 1
        weights[key] += w
        if basis is None:
            sizes[len(cert)] += 1
            if "conflict" not in examples or len(cert) < len(examples["conflict"][1]):
                examples["conflict"] = U,[hex(a) for a in cert]
            continue
        sz = len(basis)
        # Fix the order 0,1 at double sites. At independent single sites
        # fix w=0 by an affine shear w -> w+f(u). This acts freely on
        # the singleton bits with orbit size 2^gauge; double sites stay
        # unchanged as sets. No orbit of actual divided sums is lost.
        def fix(i):
            row,d = 1 << i,0
            while row and (p := row.bit_length()-1) in basis:
                a,e,_ = basis[p]
                row ^= a
                d ^= e
            assert row
            basis[row.bit_length()-1] = row,d,0
        for j in range(len(dd)):
            fix(2*j)
        piv = {}
        for j,x in enumerate(ss):
            if binary_rank_insert(piv,x|16):
                fix(2*len(dd)+j)
        gauge = len(piv)
        assert len(basis) == sz+len(dd)+gauge
        for t in solutions(basis,n):
            B = tuple(u + 16*((t>>i)&1) for i,u in enumerate(U))
            assert len(set(B)) == n and 0 not in xor_layer(B,10)
            h = 32-len(xor_layer(B,8))
            holes[h] += w*(1 << gauge)
            examples.setdefault(("survivor, missing 8-targets",h),B)
    expected = sum(math.comb(16,d)*math.comb(16-d,n-2*d) for d in range(n//2+1))
    assert sum(weights.values()) == expected
    print("Pairs",n,"projected orbits",dict(counts),"labelled cap-two tables",dict(weights),
          "conflict sizes",sorted(sizes.items()),flush=True)
    print("All labelled squarefree divided-sum sets avoiding 10, by number of missing 8-sums:",
          sorted(holes.items()),"examples:",examples,flush=True)
```
