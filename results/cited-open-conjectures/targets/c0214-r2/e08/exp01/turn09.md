```python
from collections import defaultdict, Counter
from itertools import product
import sympy as sp

# Check closure for arbitrary gaps, not just bounded representatives.
I, J, K = sp.symbols("I J K", integer=True, nonnegative=True)
p = sp.symbols("p")
q = 1-p

def nn(x):
    answer = sp.sympify(x).is_nonnegative
    assert answer is not None, ("undecided gap inequality", x)
    return answer

def boundary(j):
    if j == 0:
        return True
    assert nn(j-1), ("undecided middle boundary", j)
    return False

def add(v, s, w):
    v[s] = sp.expand(v[s] + w)
    if not v[s]:
        del v[s]

# L_ijk = Q_ij Z_k, R_ijk = Z_i Q_jk.
# S_h is ordinary containment with allowed initial gap h+1.
def D(i,j,k):
    v = defaultdict(int)
    add(v, ('L',i,j,k), q)
    add(v, ('R',i,j,k), p)
    if boundary(j):
        add(v, ('S',i+k), -1)
    else:
        add(v, ('L',i+1,j-1,k), -p)
        add(v, ('R',i,j-1,k+1), -q)
    return v

def read(s,a,c):
    v = defaultdict(int)
    if s[0] == 'S':
        h = s[1]+c-a
        if nn(h+1):
            add(v, ('S',h), 1)
        return v
    side,i,j,k = s
    for z in (0,1):
        if not nn(k+c-z if side=='L' else i+z-a):
            continue
        legal = []
        for g in (0,1):
            gaps = ((i+g-a,j+z-g,k+c-z) if side=='L'
                    else (i+z-a,j+g-z,k+c-g))
            if all(nn(x) for x in gaps):
                legal.append((g,gaps))
        if not legal:
            add(v, ('S',i+j+k+c-a), 1)
        for g,gaps in legal:
            add(v, (side,*gaps), p*q if len(legal)==2 else (p if g else q))
    return v

# A single stencil reproduces the action on D. When j>0 the next
# middle gap must stay strictly positive. When j=0 it may stay at
# zero (00 or 11) or open (01).
def stencil(i,j,k,a,c):
    for u,v in product((0,1),repeat=2):
        ii,jj,kk = i+u-a,j+v-u,k+c-v
        if not (nn(ii) and nn(kk)):
            continue
        if boundary(j):
            if u>v:
                continue
            weight = p*q if u!=v else (p if u else q)
        else:
            if not nn(jj-1):
                continue
            weight = p*q
        yield (ii,jj,kk),weight

sizes = Counter()
for i,j,k in product((0,1+I),(0,1,2+J),(0,1+K)):
    start = D(i,j,k)
    assert sp.expand(sum(start.values())) == 0  # empty suffix
    for a,c in product((0,1),repeat=2):
        residual = defaultdict(int)
        for s,w in start.items():
            for t,y in read(s,a,c).items():
                add(residual,t,w*y)
        terms = list(stencil(i,j,k,a,c))
        for gaps,w in terms:
            for t,y in D(*gaps).items():
                add(residual,t,-w*y)
        assert not residual, (i,j,k,a,c,dict(residual))
        sizes[len(terms)] += 1
print("Arbitrary-gap polynomial identities verified:", sum(sizes.values()))
print("Number of cases by terms in the D recurrence:", sorted(sizes.items()))
print("All terminal residuals zero; indeterminates p,I,J,K, q=1-p.")
```
