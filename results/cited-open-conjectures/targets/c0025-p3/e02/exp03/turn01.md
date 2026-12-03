```python
from collections import Counter, deque
from fractions import Fraction as F
from functools import lru_cache
from math import gcd, prod
import shutil
import subprocess
import numpy as np
from sympy import Matrix
from sympy.matrices.normalforms import hermite_normal_form

gap = shutil.which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") = true then
  t := CharacterTable("F4(2)");;
  if t <> fail and Maxes(t) <> fail then
    for name in Set(Maxes(t)) do
      h := CharacterTable(name);;
      if h <> fail and Size(t) = 69615*Size(h) then
        f := GetFusionMap(h,t);;
        if f <> fail then
          miss := Difference([1..NrConjugacyClasses(t)],Set(f));;
          sizes := SizesConjugacyClasses(t){miss};;
          Print("fusion ",name," ",ClassNames(t){miss}," ",sizes,
                " D=",Sum(sizes)," delta=",Sum(sizes)/Size(t),"\n");
        fi;
      fi;
    od;
  fi;
fi;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                            capture_output=True, timeout=60)
    print("GAP:", result.stdout, result.stderr[:400], flush=True)
else:
    print("No GAP executable; using independent explicit torus enumeration at q=2.", flush=True)

I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]], dtype=np.int64)
S = []
for i in range(4):
    s = I.copy()
    s[i] -= A[i]
    S.append(s)

def closure(gens):
    d = {I.tobytes(): I}
    todo = [I]
    while todo:
        a = todo.pop()
        for s in gens:
            b = s @ a
            k = b.tobytes()
            if k not in d:
                d[k] = b
                todo.append(b)
    return d

W = closure(S)
L = closure(S[1:])
assert (len(W), len(L)) == (1152, 48)
seen, V, reps = set(), [], []
for k, w in W.items():
    if k in seen:
        continue
    orbit = {k}
    todo = [w]
    while todo:
        z = todo.pop()
        for s in S:
            b = s @ z @ s
            kb = b.tobytes()
            if kb not in orbit:
                orbit.add(kb)
                todo.append(b)
    seen.update(orbit)
    if orbit.intersection(L):
        V.extend(W[key] for key in orbit)
    else:
        reps.append((len(orbit), w))
assert len(V) + sum(n for n, _ in reps) == 1152
Vs = np.stack(V)
weyl_der = F(1152-len(V), 1152)
print("Weyl derangement fraction:", weyl_der, "non-Levi classes:", len(reps), flush=True)

def hnf(m):
    return tuple(map(int, hermite_normal_form(m)))

@lru_cache(maxsize=10000)
def matrix(k):
    return Matrix(4, len(k)//4, k)

def index(h):
    return prod(h[::5])

def join(h, k):
    return hnf(matrix(h).row_join(matrix(k)))

def sublattice(h, k):
    # Is each column of h in the upper triangular column lattice k?
    for j in range(4):
        col = list(h[j::4])
        for i in range(3,-1,-1):
            t, r = divmod(col[i], k[5*i])
            if r:
                return False
            for b in range(i):
                col[b] -= t*k[4*b+i]
    return True

def missed(base, differences):
    # Intersecting kernels adds their annihilator lattices.
    cuts = {join(base, k) for k in differences}
    if base in cuts:
        return 0
    maximal = []
    for h in sorted(cuts, key=index, reverse=True):
        if not any(index(k) % index(h) == 0 and sublattice(k, h) for k in maximal):
            maximal.append(h)
    terms = {base: 1}
    for h in maximal:
        new = Counter(terms)
        for k, c in terms.items():
            b = h if k == base else join(k, h)
            new[b] -= c
        terms = {k: c for k, c in new.items() if c}
    return sum(c*index(k) for k, c in terms.items())

def direct_q2(w, N):
    adj = np.array(Matrix((2*w-I).tolist()).adjugate().tolist(), dtype=np.int64)
    zero = (0,0,0,0)
    pts = {zero}
    todo = [zero]
    while todo:
        x = todo.pop()
        for col in adj.T:
            y = tuple(map(int, (x+col) % N))
            if y not in pts:
                pts.add(y)
                todo.append(y)
    assert len(pts) == N
    out = Counter()
    for x in pts:
        if not np.any(np.all(((2*Vs-I) @ x) % N == 0, axis=1)):
            out[N//gcd(N,*x)] += 1
    return out

cases = []
for n, w in reps:
    differences = {hnf(Matrix((v-w).T.tolist())) for v in V}
    cases.append((n, w, differences))

for q in (2,4,8,16,32,64):
    delta = F(0)
    order_mass = Counter()
    for n, w, differences in cases:
        base = hnf(Matrix((q*w-I).T.tolist()))
        N = index(base)
        m = missed(base, differences)
        assert 0 <= m <= N and N % 2 == 1
        delta += F(n*m, 1152*N)
        if q == 2:
            by_order = direct_q2(w, N)
            assert m == sum(by_order.values())
            for d, count in by_order.items():
                order_mass[d] += F(n*count, 1152*N)
    size = q**24 * prod(q**d-1 for d in (2,6,8,12))
    D = delta*size
    assert D.denominator == 1
    print("q=",q,"delta=",delta,"D=",D,"margin=",delta-F(89,325),flush=True)
    if q == 2:
        print("q=2 mass by semisimple order:", {d:str(m) for d,m in sorted(order_mass.items())},
              "group order:", size, flush=True)
print("q>=128 lower bound:", weyl_der*(1-F(48,127)), flush=True)
```
