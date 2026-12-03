```python
from collections import Counter
from functools import reduce
from itertools import combinations_with_replacement
from math import isqrt
from operator import and_, or_
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 245
L = [tuple((i-q) % 7 for q in (0,1,3)) for i in range(7)]
assert L[0] == (0,6,4) and L[1] == (1,0,5)
free = (2,3)
through = next(i for i,l in enumerate(L) if set(l) == {0,*free})
sides = [[l for l in L if k in l and 0 not in l] for k in free]
assert all(len(s) == 2 for s in sides)
coef = Counter()
for s in range(1,128):
    j = reduce(or_,(sum(1<<k for k in L[i]) for i in range(7) if s>>i&1))
    coef[j] += 1 if s.bit_count()&1 else -1
terms = [(tuple(k for k in range(7) if j>>k&1),z) for j,z in coef.items() if z]
def rot(x,k,n):
    return ((x<<k)|(x>>(n-k))) & ((1<<n)-1)
def pos(x):
    return [i for i in range(x.bit_length()) if x>>i&1]
def necklace(x,n):
    return min(rot(x,j,n) for j in range(n))

def representatives(n):
    # A nonconstant largest branch of deficit <=2 supplies a nonzero
    # shift with pair deficit <=2. For prime n, dilate that gap to 1:
    # C now consists of at most two cyclic runs.
    seen = set()
    for c in range(1,n):
        for a in range(1,c+1):
            for b in (range(1,n-c) if a<c else [n-c]):
                C = ((1<<a)-1) | (((1<<(c-a))-1)<<(a+b))
                C = necklace(C,n)
                if C in seen: continue
                X = pos(C)
                for k in range(1,n):
                    if (C & ~rot(C,k,n)).bit_count() <= 2:
                        u = pow(k,-1,n)
                        seen.add(necklace(sum(1<<(u*x%n) for x in X),n))
                yield C

def certify(n,C,t):
    A = [rot(C,k,n) for k in t]
    H = [reduce(and_,(A[k] for k in l)) for l in L]
    pieces = Counter()
    for J,z in terms:
        pieces[len(J)] += z*(1<<reduce(and_,(A[k] for k in J)).bit_count())
    N = sum(pieces.values())
    direct = sum((1 if s.bit_count()&1 else -1) *
                 (1<<reduce(and_,(H[i] for i in range(7) if s>>i&1)).bit_count())
                 for s in range(1,128))
    assert N == direct
    assert all(any(((u|v)&~a)==0 for a in A) for u in H for v in H)
    if N > 1<<C.bit_count():
        print("COUNTEREXAMPLE",dict(n=n,C=pos(C),B=pos(((1<<n)-1)^C),t=t,
              H=list(map(pos,H)),N=N,target=1<<C.bit_count(),IE=dict(pieces)),flush=True)
        raise SystemExit
    return N

def run(n):
    classes = anchors = surviving = ties = 0
    bestnum,bestden,example = 0,1,None
    for C in representatives(n):
        if monotonic()>deadline:
            print("PARTIAL prime",n,"completed classes",classes,flush=True)
            return False
        c = C.bit_count()
        target = 1<<c
        full = (1<<n)-1
        R = [rot(C,k,n) for k in range(n)]
        pairs = {}
        def sizes(m):
            if m not in pairs:
                pairs[m] = np.array([1<<(m&r).bit_count() for r in R],dtype=np.int64)
            return pairs[m]
        near = [k for k,r in enumerate(R) if (C&~r).bit_count()<=3]
        options = []
        for a,b in combinations_with_replacement(near,2):
            h = C&R[a]&R[b]
            d = c-h.bit_count()
            if 1<=d<=3:
                options.append((d,a,b,h))
        pencil = np.stack([sizes(C&r) for r in R])
        # Normalize the common label of the two largest lines to shift 0.
        # The stabilizer of the ordered lines swaps the two noncommon
        # labels of either independently (also permuting the free labels).
        for d,a,b,h in options:
            if d>2: continue
            p0 = 1<<(c-d)
            for e,f,g,h1 in options:
                if not d<=e<=4-d: continue
                p1 = 1<<(c-e)
                # If d=1 and e>=4, or d=2 and e>=3, even summing
                # all seven powerset sizes cannot give a strict win.
                if d==e and (a,b)>(f,g): continue
                T = {0:0,6:a,4:b,1:f,5:g}
                mats = []
                side_masks = []
                for k,ls in zip(free,sides):
                    mm = [reduce(and_,(R[T[j]] for j in l if j!=k)) for l in ls]
                    side_masks.extend(mm)
                    mats.append([sizes(m) for m in mm])
                if not (reduce(or_,side_masks)&~C): continue
                anchors += 1
                (v,w),(x,y) = mats
                rows = (v<=p1)&(w<=p1)
                cols = (x<=p1)&(y<=p1)
                if not rows.any() or not cols.any(): continue
                # Subtract exact overlap of the two anchors; each of the
                # five remaining branches at least shares the empty hole.
                base = p0+p1-(1<<(h&h1).bit_count())-5
                if base+int((v+w)[rows].max())+int((x+y)[cols].max())+p1<=target:
                    continue
                ub = base + (v+w)[:,None] + (x+y)[None,:] + pencil
                I,J = np.nonzero(rows[:,None]&cols[None,:]&(pencil<=p1)&(ub>target))
                for i,j in zip(I.tolist(),J.tolist()):
                    t = [0]*7
                    for k,u in T.items(): t[k]=u
                    t[2],t[3]=i,j
                    H = [reduce(and_,(R[t[k]] for k in l)) for l in L]
                    if reduce(or_,H).bit_count()<=c: continue
                    # A second upper bound charges only the part of each
                    # new cube outside its largest overlap with a prior cube.
                    HH = sorted(set(H),key=int.bit_count,reverse=True)
                    u = 1<<HH[0].bit_count()
                    for z,m in enumerate(HH[1:],1):
                        u += (1<<m.bit_count())-(1<<max((m&o).bit_count() for o in HH[:z]))
                    if u<=target: continue
                    surviving += 1
                    N = certify(n,C,t)
                    ties += (N==target)
                    if N*bestden>bestnum*target:
                        bestnum,bestden,example=N,target,(pos(C),t)
            if monotonic()>deadline:
                print("PARTIAL prime",n,"completed classes",classes,
                      "anchors",anchors,"IE",surviving,flush=True)
                return False
        classes += 1
    print("COMPLETE prime",n,"affine classes with min nonzero pair deficit <=2",classes,
          "anchor configurations after support screen",anchors,
          "strict-upper-bound survivors evaluated by IE",surviving,"ties there",ties,
          "best there",(bestnum,bestden,example) if example else None,
          "sec",round(monotonic()-start,1),flush=True)
    return True

# If a largest branch has deficit zero, every other branch lies in it:
# its three equal translates meet every line. Empty/full C are trivial.
# The largest and second-largest lines can be any ordered pair, since
# Fano automorphisms act transitively on such pairs. All integer upper
# bounds below fit in int64 for the tested primes (n <= 59).
for n in range(19,60):
    if all(n%p for p in range(2,isqrt(n)+1)):
        if not run(n): break
```
