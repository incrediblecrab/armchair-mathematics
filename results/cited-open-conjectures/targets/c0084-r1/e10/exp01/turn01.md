```python
from itertools import combinations, product
from collections import Counter

# Coordinates are multiplied by D. The mirror is v_i - sign*v_j = k
# in unscaled coordinates; s_0 is the affine highest-root reflection.
S = ((0, 1, -1, 1), (0, 1, 1, 0), (1, 2, 1, 0),
     (2, 3, 1, 0), (2, 3, -1, 0))
C, P = (3, 2, 1, 0), (1, 1, 0, 0)
ij = tuple(combinations(range(4), 2))

def refl(v, t, D):
    i, j, sign, k = t
    a = list(v)
    a[i], a[j] = sign*v[j] + D*k, sign*v[i] - sign*D*k
    return tuple(a)

def act(word, v, D):
    for s in reversed(word):
        v = refl(v, S[int(s)], D)
    return v

def length(c):
    return sum(abs((c[i] + sign*c[j]) // 6)
               for i, j in ij for sign in (-1, 1))

def interval(word):
    # The interior point distinguishes group elements. P distinguishes cosets.
    A = {(C, P)}
    for s in reversed(word):
        t = S[int(s)]
        A |= {(refl(c,t,6), refl(p,t,2)) for c,p in A}
    return A

X, Z, W = '4231020134', '402321020134', '21024321024321020134'
Y = '3' + X
assert act(X,C,6) in {c for c,p in interval(Z)}
assert act(Z,C,6) in {c for c,p in interval(W)}
old = None
for word in (W, '3'+W):
    A = interval(word)
    I = {c for c,p in A}
    assert len(I) == len(A) and length(act(word,C,6)) == len(word)
    fibers = Counter(p for c,p in A)
    assert set(fibers.values()) == {16}
    maximal = {}
    for c,p in A:
        if p not in maximal or length(c) > length(maximal[p]):
            maximal[p] = c
    M = set(maximal.values())
    if old is not None:
        assert I == old | {refl(c,S[3],6) for c in old}
    B = max(abs(a) for c in I for a in c)
    # A hit needs |6k| = |c'_i - sign*c_j| <= 2B.
    K = 2*B//6
    T = [(i,j,s,k) for i,j in ij for s,k in product((-1,1),range(-K,K+1))]
    def neighbors(c):
        return [(t,b) for t in T if (b := refl(c,t,6)) in I]
    def degree(c):
        return len(neighbors(c))
    x,z,y = [act(a,C,6) for a in (X,Z,Y)]
    assert {x,z,y,act(word,C,6)} <= M
    print('top',word,'length',len(word),'full interval',len(I),'cosets',len(M))
    for name,c in [('x',x),('z',z),('s3x',y)]:
        print(name,'center*6',c,'length',length(c),'degree',degree(c),
              'defect',degree(c)-len(word))
    print('all upward maximal neighbors of x: (i,j,sign,k), length, degree, new')
    for l,t,b in sorted((length(b),t,b) for t,b in neighbors(x)
                        if b in M and length(b)>length(x)):
        print(t,l,degree(b),old is not None and b not in old)
    old = I
```
