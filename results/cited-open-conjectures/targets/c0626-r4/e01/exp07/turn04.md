```python
from itertools import product, combinations_with_replacement
from collections import Counter
from math import factorial, comb
import numpy as np

# Ternary grid. Use the zero residue vector first: a selection all of whose
# cell counts are multiples of 3 annihilates EVERY possible pair of tags.
# After quantization it suffices to find a table X <= B of total 5b with
# all three row sums and all four column sums divisible by b.
def margins(b):
    return [b*np.array(c) for c in product(range(3), repeat=4) if sum(c)==5]

def feasible(B,b):
    # B is a batch of 3x4 capacity matrices. For a fixed column margin C,
    # singleton row cuts give hi and complementary singleton cuts give lo.
    # These exhaust the nontrivial row subsets since there are three rows.
    totals=B.sum(axis=1)
    left=np.arange(len(B))
    for C in margins(b):
        ix=left[np.all(totals[left]>=C,axis=1)]
        if not len(ix):
            continue
        A=B[ix]
        lo=(np.maximum(0,C-(totals[ix,None,:]-A)).sum(axis=2)+b-1)//b
        hi=np.minimum(A,C).sum(axis=2)//b
        ok=np.all(lo<=hi,axis=1)&(lo.sum(axis=1)<=5)&(hi.sum(axis=1)>=5)
        if ok.any():
            mask=np.ones(len(B),dtype=bool)
            mask[ix[ok]]=False
            left=left[mask[left]]
            if not len(left):
                break
    return left

def boundary(b,total):
    cap=b-1
    deficit=12*cap-total
    bysum=[[] for _ in range(3*cap+1)]
    for v in product(range(cap+1),repeat=3):
        bysum[sum(v)].append(v)
    # Enumerate exactly once up to column permutation; keep rows labeled.
    for d in combinations_with_replacement(range(min(deficit,3*cap)+1),4):
        if sum(d)!=deficit:
            continue
        for cols in product(*(bysum[t] for t in d)):
            if any(d[j]==d[j+1] and cols[j]>cols[j+1] for j in range(3)):
                continue
            weight=24
            for n in Counter(cols).values():
                weight//=factorial(n)
            yield cols,weight

def check_boundary(b,total):
    reps=labeled=badrep=badlab=0
    example=None
    buf=[]
    weights=[]
    def consume():
        nonlocal reps,labeled,badrep,badlab,example
        B=b-1-np.array(buf,dtype=np.int16).transpose(0,2,1)
        ix=feasible(B,b)
        reps+=len(buf)
        labeled+=sum(weights)
        badrep+=len(ix)
        badlab+=sum(weights[i] for i in ix)
        if example is None and len(ix):
            example=B[ix[0]].tolist()
        buf.clear()
        weights.clear()
    for cols,w in boundary(b,total):
        buf.append(cols)
        weights.append(w)
        if len(buf)==4096:
            consume()
    if buf:
        consume()
    deficit=12*(b-1)-total
    expected=sum((-1)**j*comb(12,j)*comb(deficit-b*j+11,11)
                 for j in range(min(12,deficit//b)+1))
    assert labeled==expected
    print("b, boundary total:",b,total,"column orbits:",reps,"labeled:",labeled,
          "no target (orbits,labeled):",(badrep,badlab),"first failure:",example,
          flush=True)
    return example

# At q=9 take d=3, b=q/d=3. For all q=3^a >=27 take d=q/9, b=9.
# B=floor(M/d) has entries <=b-1 and sum at least
# ceil((10q-1-12(d-1))/d)=10b-12+ceil(11/d). Trim B to the boundary.
# If X is feasible, d*X has length 5q, q-divisible margins and zero tags.
check_boundary(3,22)
first=check_boundary(9,79)
if first is not None:
    for total in (80,81,82):
        if check_boundary(9,total) is None:
            break

# A failure of quantization is NOT a failure in the original group.
# If needed, lift one failed coarse table back to q=243, then test all
# 81 tag-kernel residues for a specified rank-two choice of tags.
if first is not None:
    q,d=243,27
    M=d*np.array(first,dtype=int)
    extra=10*q-1-int(M.sum())
    for i,j in product(range(3),range(4)):
        t=min(extra,d-1)
        M[i,j]+=t
        extra-=t
    assert extra==0 and M.max()<q
    tag=np.zeros((3,4,2),dtype=int)
    tag[:2,:3]=[[(1,0),(0,1),(1,1)],[(1,2),(2,0),(0,2)]]
    checked=good=0
    example=None
    for free in product(range(3),repeat=4):
        P=np.zeros((3,4),dtype=int)
        P[0,2],P[1,0],P[1,1],P[1,2]=free
        P[0,:2]=(-(P[:,:,None]*tag).sum(axis=(0,1)))%3
        P[:2,3]=(-P[:2,:3].sum(axis=1))%3
        P[2,:]=(-P[:2,:].sum(axis=0))%3
        assert not ((P[:,:,None]*tag).sum(axis=(0,1))%3).any()
        assert not (P.sum(axis=0)%3).any() and not (P.sum(axis=1)%3).any()
        checked+=1
        if np.any(P>M):
            continue
        A=(M-P)//3
        rt=P.sum(axis=1)//3
        ct=P.sum(axis=0)//3
        for h in product(range(3),repeat=4):
            if sum(h)!=5:
                continue
            C=q//3*np.array(h)-ct
            if (C<0).any() or (C>A.sum(axis=0)).any():
                continue
            lo=np.maximum(0,C-(A.sum(axis=0)-A)).sum(axis=1)
            hi=np.minimum(A,C).sum(axis=1)
            s=q//3
            lo=(lo+rt+s-1)//s
            hi=(hi+rt)//s
            if (lo<=hi).all() and lo.sum()<=5<=hi.sum():
                good+=1
                if example is None:
                    example=(P.tolist(),h,lo.tolist(),hi.tolist())
                break
    print("lifted q=243 M:",M.tolist(),"tag kernels checked:",checked,
          "feasible residue patterns:",good,"first P,h,row intervals:",example)
```
