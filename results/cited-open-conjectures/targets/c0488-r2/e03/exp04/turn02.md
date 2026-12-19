```python
from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from math import comb
import numpy as np

A = np.arange(5)
weights = [(0,1)+s for s in combinations(range(2,7),3)]
assert all(any({(u*i+v)%7 for i in A} == set(B)
               for u in range(1,7) for v in range(7)) for B in weights)

# Index a center [1,w^i,w^j,w^k,w^l] by its four base-three digits.
D = np.array(list(product(range(3), repeat=4)), dtype=np.int16)
base = np.array([27,9,3,1])
diff = ((D[:,None,:]-D[None,:,:])%3) @ base
places = np.array([1<<21,1<<14,1<<7,1], dtype=np.uint32)
def code(X):
    return X[:,1:].astype(np.uint32) @ places
def translate_code(X, i):
    return code(np.sort(diff[X,X[:,i,None]], axis=1))

C = np.fromiter(combinations(range(1,81),4), dtype=(np.uint8,4), count=comb(80,4))
X = np.column_stack((np.zeros(len(C),dtype=np.uint8), C))
del C
for i in range(1,5):
    X = X[code(X) <= translate_code(X,i)]
assert len(X)*5 == comb(80,4)
# Negating all center exponents and reversing the five coordinates both
# preserve ranks and cubic base dimension. Recover orbit sizes explicitly.
key = code(X)
D5 = np.column_stack((np.zeros(81,dtype=np.int16),D))
rev = (D5[:,::-1][:,1:] - D[:,3,None]) % 3
for T in [-D, rev, -rev]:
    Y = ((T%3) @ base)[X]
    for i in range(5):
        key = np.minimum(key, translate_code(Y,i))
key, mul = np.unique(key,return_counts=True)
X = np.column_stack((np.zeros(len(key),dtype=np.uint8),
                     ((key[:,None]//places)%128).astype(np.uint8)))
mul *= 5*len(weights)
assert sum(mul.tolist()) == len(weights)*comb(80,4)

def blocks(d):
    M = np.array([tuple(s.count(i) for i in range(5))
                  for s in combinations_with_replacement(range(5),d)])
    out = []
    for t in range(7):
        U = M[(M@A)%7 == t]
        assert len(U)<=16
        phase = (D @ U[:,1:].T)%3
        bits = np.left_shift(np.uint32(1), np.arange(len(U),dtype=np.uint32))
        # w^2 = 1+w in F4. The Fourier transform uses an order-seven
        # root in F64, but its resulting center blocks are over F4.
        words = ((phase!=1).astype(np.uint32)@bits) | (((phase!=0).astype(np.uint32)@bits)<<16)
        supp = (U>0) @ np.array([1,2,4,8,16])
        out.append((words,supp))
    return out

def times_w(p):
    return (p>>16) | (((p ^ (p>>16)) & 65535)<<16)

def ranks(words,X,mask=65535):
    R = (words[X] & np.uint32(mask | (mask<<16))).copy()
    h = np.zeros(len(X),dtype=np.int16)
    for i in range(5):
        p = R[:,i]
        nz = (p | (p>>16)) & 65535
        h += nz!=0
        if i==4:
            break
        b = nz & (np.uint32(0)-nz)
        wp = times_w(p)
        # Normalize the first nonzero entry to 1.
        p = np.where(((p>>16)&b)==0, p, np.where((p&b)!=0, wp, wp^p))
        wp = times_w(p)
        for j in range(i+1,5):
            q = R[:,j]
            R[:,j] = q ^ np.where((q&b)!=0,p,np.uint32(0)) ^ np.where(((q>>16)&b)!=0,wp,np.uint32(0))
    return h

def hist(h,m):
    return {int(i):int(m[h==i].sum()) for i in np.unique(h)}

B4,B3 = blocks(4),blocks(3)
h = sum(ranks(w,X) for w,s in B4)
print("order 7: weights, symmetry representatives, normalized cases:",len(weights),len(X),int(mul.sum()))
print("quartic rank histogram:",hist(h,mul))
ok = h<=30
X,mul,h = X[ok],mul[ok],h[ok]
H3 = sum(ranks(w,X) for w,s in B3)
print("rank-qualified reps:",len(X),"normalized cases:",int(mul.sum()),
      "cubic kernel dimension histogram:",hist(35-H3,mul))
why = np.where(35-H3<4,1,0)
for k in range(2,5):
    for ids in combinations(range(5),k):
        S = sum(1<<j for j in ids)
        restricted = -H3.copy()
        for w,s in B3:
            outside = (s & ~S)!=0
            mask = sum(1<<i for i in np.flatnonzero(outside).tolist())
            restricted += int((~outside).sum()) + ranks(w,X,mask)
        why[(why==0)&(restricted<k-1)] = k
print("first obstruction (1=kernel dimension, 2/3/4=coordinate subspace size, 0=survives):",hist(why,mul))
surv = np.flatnonzero(why==0)
print("survivor representatives:",len(surv),"first 20 (center indices,h4,h3,multiplicity):",
      [(X[i].tolist(),int(h[i]),int(H3[i]),int(mul[i])) for i in surv[:20]])
```
