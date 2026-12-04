```python
from itertools import product, combinations, combinations_with_replacement
from fractions import Fraction as R
from collections import Counter
import numpy as np

P = [p for p in product(range(3), repeat=4) if next((x for x in p if x), 0) == 1]
O, E = frozenset(), frozenset(range(len(P)))
H = [frozenset(j for j,p in enumerate(P) if sum(x*y for x,y in zip(p,n)) % 3 == 0) for n in P]
L = sorted({h & k for h,k in combinations(H,2)}, key=lambda f: tuple(sorted(f)))
S = [frozenset(j for j,p in enumerate(P) if p[i] == 0) for i in range(4)]
levels = [[O], [frozenset([j]) for j in E], L, H, [E]]
flats = sum(levels, [])
rk = {F:i for i,level in enumerate(levels) for F in level}
supp2 = {j for j,p in enumerate(P) if sum(x != 0 for x in p) == 2}
assert list(map(len,levels)) == [1,40,130,40,1]

def f(F,T): return R(max(0,len(F & T)-1),3)
def g(F): return R(max(0,len(F)-4),9)
def alpha(F): return R(F == E)
def minus(F): return f(F,E)-f(F,S[0])+g(F)
def plus(F): return sum(f(F,T) for T in S)-g(F)

# Check rational primal witnesses, including both endpoints of every interval.
intervals = [(A,B,[U for U in flats if A < U < B]) for A in flats for B in flats if A < B]
for label,z in [('f_E',lambda F:f(F,E)), ('f_S',lambda F:f(F,S[0])),
                ('g',g), ('alpha',alpha), ('minus',minus), ('plus',plus)]:
    heights = {F:z(F) for F in flats}
    assert all(v.denominator == 1 for v in heights.values())
    maxden = 1
    for A,B,mid in intervals:
        T = B-A
        gap = rk[B]-rk[A]
        budget = heights[B]-heights[A]
        if label not in ('minus','plus'):
            # These four heights extend to convex cardinality functions.
            U, m = A, {}
            for j in sorted(T):
                U1 = U | {j}
                m[j] = z(U1)-z(U)
                U = U1
        elif gap == 1:
            m = {min(T):budget}
        elif gap == 2 or A:
            # For [p,E], share the surplus equally over its thirteen line atoms.
            atoms = [U for U in mid if rk[U] == rk[A]+1]
            assert gap == 2 or (rk[A],rk[B]) == (1,4)
            base = [heights[U]-heights[A] for U in atoms]
            extra = (budget-sum(base))/len(atoms)
            assert extra >= 0
            m = {min(U-A):x+extra for U,x in zip(atoms,base)}
        else:
            support = T if label == 'minus' else T & supp2
            assert support
            m = {j:budget/len(support) for j in support}
        assert set(m) <= T and sum(m.values()) == budget
        assert all(sum(m.get(j,0) for j in U-A) >= heights[U]-heights[A] for U in mid), (label,A,B)
        maxden = max(maxden,*(x.denominator for x in m.values()))
    print(label, "certified intervals",len(intervals),"max witness denominator",maxden)

# Write each passing tuple as a nonnegative integral sum of these generators
# and their coordinate permutations. Verify the decomposition coefficientwise.
def decompose(u,v,s,t):
    q = [max(0,-x) for x in v]       # multiplicities of f_E-f_{S_i}+g
    k = max(0,-s)                    # multiplicity of sum_i f_{S_i}-g
    U = u-sum(q)
    W = [x+y-k for x,y in zip(v,q)]
    G = s+k-sum(q)
    assert (U+sum(q),tuple(w-y+k for w,y in zip(W,q)),G+sum(q)-k,t) == (u,v,s,t)
    return min(U,*W,G,t) >= 0

SC = np.array([[int(f(l,T)) for T in S] for l in L], dtype=np.int64)
SB = np.array([[int(f(h,T)) for T in S] for h in H], dtype=np.int64)
LH = np.array([[l <= h for h in H] for l in L], dtype=np.int64)
PH = [(j,i) for i,h in enumerate(H) for j in sorted(h)]
pencil = np.array([[k for k,l in enumerate(L) if j in l and l <= H[i]] for j,i in PH])
planeidx = np.array([i for j,i in PH])
def C2(n): return n*(n-1)//2
def C3(n): return n*(n-1)*(n-2)//6
stats, big = Counter(), []
for u in range(3):
    for v in combinations_with_replacement(range(-2,3),4):
        c = u+SC@v
        for s in range(-2,3):
            b = 4*u+SB@v+s
            B = LH@b
            for t in range(-2,3):
                a = 13*u+4*sum(v)+4*s+t
                passes = min(c.min(),(b[planeidx]-c[pencil].sum(axis=1)).min(),(a-B+3*c).min()) >= 0
                assert passes == decompose(u,v,s,t), (u,v,s,t)
                V = int(a**3-(b**3).sum()-(3*(a-B)*c**2+6*c**3).sum())
                Q = int(C3(a-1)-C3(b).sum()+((1-a+B)*C2(c)-6*C3(c+1)).sum())
                stats['tested'] += 1
                if passes:
                    assert V >= 0
                    stats['nef'] += 1
                    if V:
                        big.append((Q,V,(u,*v,s,t)))
                    else:
                        stats['nef V=0'] += 1
                        stats['nef V=0 Q<0'] += int(Q<0)
print("classification:",dict(stats))
for name,pred in [
    ('all', lambda p:True),
    ('some negative coefficient', lambda p:min(p)<0),
    ('some negative v_i', lambda p:min(p[1:5])<0),
    ('both signs among v_i', lambda p:min(p[1:5])<0<max(p[1:5]))]:
    group = sorted(x for x in big if pred(x[2]))
    print(name, "big nef count",len(group), "all minimizers (Q,V,parameters)",
          [x for x in group if x[0]==group[0][0]])
```
