```python
from functools import lru_cache
from math import comb

# Quadratic window: close the unique m=19 profile missed in turn 7.
# Its 2 visible leaves, 6 bits and 11 binary gates give 4 excess wires.
# If some visible leaf cannot reach some fork, it has at most 2^3 paths
# to the root (multiply the fanouts reachable from that leaf). Its degree
# is then <=8. There are <=144 bivariate monomials of total degree <=19
# and first degree <=8, so dense Horner costs <=432 gates.
low = 2 + 3*sum(20-i for i in range(9)) - 2
assert low == 432

# Otherwise both visible leaves reach the first fork H. Its entire input
# cone is a read-once tree whose only exit is H. Compute the largest
# number of distinct values H(x,y,b) over Boolean assignments to s bits,
# for ANY such tree, before reducing its integer coefficients in K.
zero = (0,0,0,0)
one = (1,0,0,0)
X = (0,1,0,0)
Y = (0,0,1,0)

@lru_cache(None)
def combine(a,b,op):
    if not op:
        return tuple(i+j for i,j in zip(a,b))
    # The two subtrees have disjoint visible scopes.
    u,v,w,t = a
    U,V,W,T = b
    return (u*U, u*V+v*U, u*W+w*U, u*T+t*U+v*W+w*V)

@lru_cache(None)
def spectra(mask,s):
    if mask.bit_count()+s==1:
        return {frozenset((zero,one)) if not mask else
                frozenset((X if mask==1 else Y,))}
    out=set()
    for a in range(4):
        if a & ~mask:
            continue
        b=mask^a
        for i in range(s+1):
            j=s-i
            if (a,i)>(b,j) or not (a or i) or not (b or j):
                continue
            for A in spectra(a,i):
                for B in spectra(b,j):
                    for op in (0,1):
                        out.add(frozenset(combine(f,g,op) for f in A for g in B))
    return out

high=[]
for s in range(7):
    B=max(map(len,spectra(3,s)))
    I=s+1                          # binary gates in the tree H
    J=11-I
    E=2**(6-s)
    # Choose one representative assignment per distinct value; computing
    # these B values costs <=B*I gates, sharing the x,y,0,1 leaves.
    # The outside Boolean sum is a univariate polynomial A(H) of degree
    # <=16 (path bound). Either use its 17 coefficients and Horner, or
    # compute it explicitly for each representative. Each representative
    # has its own multiplicity. Two final gates cover unused bits.
    cost=4+B*I+min(17+32*B, B*(J*E+E-1))+3*B-1+2
    high.append(cost)
    print("m=19 fork: internal bits, max distinct values, gate bound",s,B,cost)
assert max(high+[low]) <= 441

# A separate improvement for the quadratic window over ACF_2. With no
# scalar leaves, every output coefficient lies in F_2, even though the
# field is infinite. Partition the exponent simplex into rectangular
# blocks. Precompute every F_2 subset sum of the K monomials of one
# block. Horner on the translated blocks then uses only two gates per
# block after the first. Repeated coefficients are shared exactly.
@lru_cache(None)
def blocks(v, cap, first=1):
    if v==0:
        return ((),)
    return tuple((w,)+tail for w in range(first,cap+1)
                 for tail in blocks(v-1,cap//w,w))

@lru_cache(None)
def count_boxes(ws,D,b):
    if not ws:
        return 1
    w=ws[0]
    return sum(count_boxes(ws[1:],D-w*j,b)
               for j in range(min(b,D)//w+1))

@lru_cache(None)
def dense_count(v,D,b):
    return sum((-1)**i * comb(v,i)*comb(D-i*(b+1)+v,v)
               for i in range(min(v,D//(b+1))+1))

def bound(m,v,r,c,I,prime_field):
    L=v+r+c
    delta=I+1-L
    if not v: return 1
    if not r: return L+I  # unused bits give zero in characteristic two
    D=m-r
    b=2**delta
    N=dense_count(v,D,b)
    estimates=[v+3*N-2,
               v+c+2+sum(2**min(r,j+1) for j in range(1,I+1))+2**r-1]
    if delta==0:
        estimates.append(L+I+1)  # disjoint products; missing bits kill summands
    if delta==1:
        estimates.append(2*(L+2)+11*I+6)  # turn 7 moment bound
    base=min(estimates)
    if base <= (m+2)**2 or (c and not prime_field):
        return base
    for ws in blocks(v,((m+2)**2).bit_length()-1):
        K=1
        for w in ws: K*=w
        # v+2 leaf gates; <=K-1 multiplications for the box monomials
        # AND strides (each nontrivial axis already has its variable);
        # at most 2^K-K-1 further additions make the subset-sum table.
        n=count_boxes(ws,D,b)
        base=min(base,v+2**K+2*(n-1))
    return base

for prime_field in (False,True):
    for m in range(1,51):
        misses=[]
        for L in range(1,(m+1)//2+1):
            for I in range(L-1,m-L+1):
                for v in range(L+1):
                    for r in range(L-v+1):
                        c=L-v-r
                        u=bound(m,v,r,c,I,prime_field)
                        if u>(m+2)**2:
                            misses.append((v,r,c,I,u))
        if misses:
            print("F_2" if prime_field else "ACF_2",
                  "quadratic window certified through",m-1,
                  "first uncovered profiles",misses[:8])
            break
```
