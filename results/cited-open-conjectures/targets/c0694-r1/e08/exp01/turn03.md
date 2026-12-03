```python
from itertools import combinations, permutations, product
from collections import Counter
import random

# A small simultaneous test of *all* labeled divisibility cuts. Do not
# freeze any four-cycle row in an impossibility argument: these are witnesses.
I = bytes(range(16))
def perm(*cs):
    p = bytearray(I)
    for c in cs:
        for i,j in zip(c,c[1:]+c[:1]):
            p[i] = j
    return bytes(p)
def mul(p,q):
    return bytes(q[i] for i in p)
def inv(p):
    q = bytearray(16)
    for i,j in enumerate(p):
        q[j] = i
    return bytes(q)
TT = [perm(e) for e in combinations(I,2)]
def cycles(p):
    seen = set()
    out = []
    for i in I:
        if i not in seen:
            c = []
            while i not in seen:
                c.append(i)
                seen.add(i)
                i = p[i]
            if len(c)>1:
                out.append(tuple(c))
    return sorted(out, key=lambda c: -len(c))
def typ(p):
    return tuple(map(len,cycles(p)))
def dist(p,q):
    return sum(a!=b for a,b in zip(p,q))
def hits(C):
    H = {mul(t,c) for c in C for t in TT}
    assert len(H)==120*len(C)
    return H

A = (0,1,2,3)
def facts(D):
    a,b,c,d = D
    ms = [((a,b),(c,d)),((a,c),(b,d)),((a,d),(b,c))]
    # A four-cycle splits into exactly the two matchings other than its diagonals.
    order = [(a,c,b,d),(a,b,c,d),(a,b,d,c)]
    for m,s in zip(ms,order):
        assert {frozenset((s[i],s[i+2])) for i in (0,1)}==set(map(frozenset,m))
    return ms,order

def patch(B, pi, bits):
    # The six four-matchings with i != pi[j] on A and B have 24
    # distinct three-edge faces. Twelve (4,2) centers cover those faces.
    ma,oa = facts(A)
    mb,ob = facts(B)
    S = set()
    for j in range(3):
        i = pi[j]
        for k in (0,1):
            al = oa[i][::-1] if (bits>>j & 1)^k else oa[i]
            be = ob[j][::-1] if (bits>>(3+i) & 1)^k else ob[j]
            S.add(perm(al,mb[j][k]))
            S.add(perm(ma[i][k],be))
    faces = {perm(*(list(ma[i]+mb[j])[:k]+list(ma[i]+mb[j])[k+1:]))
             for i in range(3) for j in range(3) if i!=pi[j] for k in range(4)}
    assert len(S)==12 and len(faces)==24
    return S,faces

def verify(C,q):
    H = hits(C)
    for root in (I,q):
        r = inv(root)
        Z = [mul(c,r) for c in C]
        pre = [c for c in Z if typ(c) in ((4,2),(3,2,2))]
        H3 = [s for c in pre for t in TT if typ(s:=mul(t,c))==(2,2,2)]
        assert len(H3)==len(set(H3))
        m = [tuple(sorted(cycles(s))) for s in H3]
        print("root", "I" if root==I else "q", "relative columns",
              sorted(Counter(map(typ,Z)).items()), "pre-hits",len(m))
        for j,mod,base in [(0,4,120120),(1,3,3003),(2,2,66)]:
            v = Counter(u for M in m for u in combinations(M,j))
            assert base%mod==0 and all((base-x)%mod==0 for x in v.values())
            print("  j",j,"nonzero hit multiplicities",sorted(Counter(v.values()).items()))
        print("  shell hits",sorted(Counter(typ(mul(s,r)) for s in H
                         if typ(mul(s,r)) in ((4,),(3,2),(2,2,2))).items()))

q0 = perm((0,1,2,3,4))
verify({I,q0},q0)
q = perm(A,(4,5))
def options(B, target):
    out=[]
    for pi in permutations(range(3)):
        for bits in range(64):
            S,F=patch(B,pi,bits)
            if target not in S: continue
            assert hits(S).intersection(F)==F
            out.append((pi,bits,S))
    return out

R = options((4,5,6,7),q)
S = options((4,5,8,9),inv(q))
print("patch options at the two roots",len(R),len(S),flush=True)
rng=random.Random(16)
rng.shuffle(R)
rng.shuffle(S)
best=10000
for pi,i,X in R:
    for pj,j,Y in S:
        C = {I,q}|X|{mul(y,q) for y in Y}
        bad = sum(dist(c,d)<5 for c,d in combinations(C,2))
        if bad<best:
            best=bad
            print("best conflicts",bad,"parameters",pi,i,pj,j,"size",len(C),flush=True)
        if bad==0:
            verify(C,q)
            break
    if best==0: break
print("minimum observed conflicts",best)
```
