```python
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial
import sympy as sp

I = tuple(range(5))
t = sp.symbols("t")

# A[i,j]=+1 means i -> j. A vertex is (class, sign, clone),
# with t clones per sign. The lift has arc (i,s,a) -> (j,u,b)
# exactly when s*u*A[i,j] == 1.
def template(reversals=()):
    A = [[(j > i) - (j < i) for j in I] for i in I]
    for i, j in reversals:
        A[i][j], A[j][i] = A[j][i], A[i][j]
    return A

def minors(A):
    return tuple(int(sp.Matrix([[A[i][j] for j in I if j != h]
                                for i in I if i != h]).det()) for h in I)

# Root at class 1. Given the starting sign, the class word forces all signs.
# The two starting signs cancel the two class-1 root choices in the count.
def rooted_words(prefix=(0,), counts=(1, 0, 0, 0, 0)):
    if len(prefix) == 10:
        if prefix[-1] != prefix[0]:
            yield prefix
        return
    for j in I:
        if j != prefix[-1] and counts[j] < 2:
            new = list(counts)
            new[j] += 1
            yield from rooted_words(prefix + (j,), tuple(new))

words = list(rooted_words())
unsigned = sum(comb(5,j)*(-2)**j*factorial(9-j) for j in range(6))
assert unsigned == 32 * (len(words)//2)
print("rooted words (any class); |W|/10:", 5*len(words), len(words)//2)

def word_histogram(A):
    H = [0]*6
    for w in words:
        signs = [1]
        for i,j in zip(w, w[1:]):
            signs.append(signs[-1]*A[i][j])
        if signs[-1]*A[w[-1]][w[0]] != signs[0]:
            continue
        first = {}
        h = 0
        for i,s in zip(w, signs):
            if i in first:
                h += first[i] == s
            else:
                first[i] = s
        H[h] += 1
    return H

# Independent count from the paper's definition: choose two actual vertices
# per class and count Hamilton cycles of that induced ten-vertex digraph.
# Group equivalent choices by the number of positive vertices in each class.
def induced_set_histogram(A):
    D = [0]*6
    for positives in product(range(3), repeat=5):
        V = [(i, 1 if a < positives[i] else -1) for i in I for a in range(2)]
        out = [sum(1 << v for v,(j,u) in enumerate(V) if s*u*A[i][j] == 1)
               for i,s in V]

        @cache
        def extend(v, remaining):
            if not remaining:
                return out[v] & 1  # closing edge to the fixed root, vertex 0
            choices = remaining & out[v]
            total = 0
            while choices:
                b = choices & -choices
                choices -= b
                total += extend(b.bit_length()-1, remaining ^ b)
            return total

        D[sum(p != 1 for p in positives)] += extend(0, (1 << 10)-2)
        extend.cache_clear()
    return D

for name,A in [("transitive reference", template()),
               ("requested triangle dominating 4,5", template([(0,2)]))]:
    q = minors(A)
    H = word_histogram(A)
    D = induced_set_histogram(A)
    # A same-sign class contributes t(t-1) ordered choices in the word
    # count, or binom(t,2) unordered choices in the induced-set count.
    assert D == [2**h * n for h,n in enumerate(H)]
    P = sp.Poly(sum(n*t**(10-h)*(t-1)**h for h,n in enumerate(H)), t)
    signed = -408 + 36*sum(q) - sum(q[i]*q[j] for i in I for j in I if i != j)
    assert P.LC() == sum(H) == len(words)//2 + signed

    # Check regularity and opposite-sign common-outneighbor fibres at r=4.
    V = [(i,s,a) for i in I for s in (-1,1) for a in range(2)]
    def arc(x,y):
        return x[1]*y[1]*A[x[0]][y[0]] == 1
    assert all(sum(arc(x,y) for y in V if y[0] == j) ==
               sum(arc(y,x) for y in V if y[0] == j) == 2
               for x in V for j in I if j != x[0])
    assert not any(arc((i,1,0),y) and arc((i,-1,0),y) for i in I for y in V)
    print(name, "q =", q, "signed term =", signed)
    print("H[0..5] =", H, "N2(t) =", P.as_expr())
    print("N2 at t=1,2,3:", [P.eval(a) for a in (1,2,3)])

# After switching a vertex to be a source, its four remaining vertices
# have these four tournament types, up to relabeling (zero-based indices).
for name,rev in [("transitive", []), ("source+triangle", [(2,4)]),
                 ("triangle+sink", [(1,3)]), ("strong", [(1,4)])]:
    q = minors(template(rev))
    print("source-normalized", name, "minor profile", sorted(q))
```
