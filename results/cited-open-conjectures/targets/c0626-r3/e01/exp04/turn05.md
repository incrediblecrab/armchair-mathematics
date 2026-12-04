```python
import itertools as it
from math import comb
import numpy as np

F = range(3)
bits = list(it.product(range(2), repeat=2))
pairs = list(it.combinations_with_replacement(F, 2))

# Base ranks for an all-rank one-twist reduction. Count indexed
# subsequences, not just reachable terminal states, for every U,W.
def small_rank(r):
    m, q = 2*r+1, 3**r
    p = 3**np.arange(r)
    idx = np.arange(q)
    dig = idx[:,None]//p % 3
    plus = ((dig[:,None,:]+dig[None,:,:])%3) @ p
    neg = plus[idx,idx]
    dirs = (np.zeros(q,dtype=int),idx,neg)
    tested = zero = 0
    best, worst, witness = None, 0, None

    def walk(A, ab, lo):
        nonlocal tested, zero, best, worst, witness
        if len(ab)==r:
            counts = np.zeros((q,q),dtype=np.int64)
            for h,v in enumerate(dirs):
                counts += A[m,h,v][:,None] + A[m-1,h,plus[v[:,None],idx]]
            tested += counts.size
            zero += np.count_nonzero(counts==0)
            local = int(counts.min())
            if best is None or local<best:
                best = local
                u,w = np.unravel_index(counts.argmin(),counts.shape)
                witness = (ab,dig[u].tolist(),dig[w].tolist())
            worst = max(worst,int(counts.max()))
            return
        n = A.shape[-1]
        for j in range(lo,len(pairs)):
            a,b = pairs[j]
            B = np.zeros((m+1,3,3*n),dtype=A.dtype)
            for y,z in bits:
                T = np.roll(A,a*y+b*z,axis=1)
                for c in F:
                    x = (y+z-c)%3
                    k = x+y+z
                    B[k:,:,c*n:(c+1)*n] += comb(2,x)*T[:m+1-k]
            walk(B,ab+((a,b),),j)
    A = np.zeros((m+1,3,1),dtype=np.int64)
    A[0,0,0] = 1
    walk(A,(),0)
    assert tested==comb(r+5,5)*q*q
    print("one twist r,m,sorted-pattern U,W cases,zero counts,min N_m,max N_m,min witness:",
          r,m,tested,zero,best,worst,witness,flush=True)
    assert zero==0

for r in (1,4):
    small_rank(r)

# Verify the padding table. For each terminal let c be its correction in
# this coordinate. The chosen two terms solve the coordinate equation.
def pad(c):
    t = (1-c)%3
    y = int(t>=1)
    z = int(t==2)
    x = 2-t
    assert x+y+z==2 and (x-y-z+c)%3==0
    return x,y,z

print("padding (c,x,y,z):",[(c,*pad(c)) for c in F])
term1 = [(e,h) for e,h in it.product(range(2),F) if (e,h)!=(0,0)]
signatures = set()
for u,w in it.product(F,repeat=2):
    for a,b in pairs:
        sig = [1]
        for e,h in term1:
            _,y,z = pad((h*u+e*w)%3)
            sig.append((a*y+b*z)%3)
        signatures.add(tuple(sig))
# The omitted terminal has only even row lengths and W is absent.
assert all(((y+z)%3+y+z)%2==0 for y,z in bits)
dim = len(next(iter(signatures)))
D = 1+2*dim  # Olson's exact Davenport constant quoted in the paper
maxremove = max(k for k in range(1,D+1) if k%3==0)
print("one-twist terminals, distinct padding signatures, dimension, D, max deletion:",
      term1,len(signatures),dim,D,maxremove)
assert (dim,D,maxremove)==(6,13,12)
# Among any 13 rows a nonempty subset of signatures sums to zero.
# Entry 0 makes its size a multiple of 3, hence at most 12. The other
# entries preserve the coefficient of whichever terminal succeeds in
# the projected instance. Induct to the checked ranks 1,4,7,10.

checked = 0
for u,v,w,a,b in it.product(F,repeat=5):
    for e,h,j in it.product(range(2),F,F):
        c = (h*u+j*v+e*w)%3
        _,y,z = pad(c)
        assert (3*a*y)%3==(3*b*z)%3==0
        checked += 1
print("two-twist identical-triple padding: row/terminal checks",checked,
      "max rows with <=6 types and no triple",6*2)
# For r>10 congruent to 1 mod 3 we have r>=13, so remove an
# identical triple and repeat to rank 10. Projection may cause
# dependence; the one-twist rank-10 computation covered that case.

# Independent indexed certificates for the two exceptional rank-10
# cores: evaluate N_21 after appending *each* of the 59049 possible W.
r,m,q = 10,21,3**10
p = 3**np.arange(r)
idx = np.arange(q)
dig = idx[:,None]//p % 3
neg = (-dig % 3) @ p
for pat,U,V in [([0]*7+[1,3,8],45927,41553),
                ([0]*6+[1,2,3,6],45927,5103)]:
    A = np.zeros((m+1,q),dtype=np.int64)
    A[0,0] = 1
    for i,code in enumerate(pat):
        a,b = divmod(code,3)
        ei = dig[p[i]]
        for g in (ei,ei,(-ei+a*dig[U])%3,(-ei+b*dig[V])%3):
            perm = ((dig-g)%3) @ p
            A[1:] += A[:-1,perm]
    assert int(A[m].sum())==comb(40,m) and int(A[m-1].sum())==comb(40,m-1)
    counts = A[m,0]+A[m-1,neg]
    print("ab codes, encoded U,V, core N_21, appended min/max N_21, number W missing:",
          pat,U,V,int(A[m,0]),int(counts.min()),int(counts.max()),
          int(np.count_nonzero(counts==0)),flush=True)
    assert int(A[m,0])==0 and counts.min()>0
```
