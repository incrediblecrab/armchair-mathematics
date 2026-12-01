```python
from collections import Counter
from fractions import Fraction as Q
from math import comb, lcm, sqrt, frexp
import gzip, json, pickle, tempfile
import numpy as np

class WeightsReader(pickle.Unpickler):
    def find_class(self, module, name):
        raise ValueError("unexpected non-integer weight data")

with open("/tmp/rank4weights-a3cbt5ex.pickle","rb") as f:
    tables = WeightsReader(f).load()

def gamma(n, N):
    bits, den, weights = tables[n]
    value, rem = divmod(sum(weights[k]*v for k,v in N.items() if v), den)
    assert rem == 0
    mask = (1<<bits)-1
    h = []
    for _ in range(n-4):
        h.append(value & mask)
        value >>= bits
    assert value == 0 and h == h[::-1]
    d = n-5
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return tuple(g)

def single(n,l,p):
    # One p-point plane containing one l-point line (ordinary if l=2).
    # All other points generic. Complete uncovered independent triples.
    N = Counter()
    N[l,p] += 1
    N[2,p] += comb(p,2)-comb(l,2)
    rem = comb(n,3)-comb(p,3)
    if l>2:
        N[l,l+1] += n-p
        N[2,l+1] += l*(n-p)
        rem -= comb(l,2)*(n-p)
    N[2,3] += 3*rem
    return +N

def cuts_for(g):
    roots = np.roots(np.array(g[::-1],dtype=float)/max(g))
    assert all(v.imag == 0 and v.real < 0 for v in roots)
    a = sorted(-v.real for v in roots)
    out = []
    for lo,hi in zip(a,a[1:]):
        v = sqrt(lo*hi)
        step = 2.0**(frexp(v)[1]-5)
        out.append(-Q.from_float(round(v/step)*step))
    return out

def ev(g,t):
    b = 0
    for v in reversed(g):
        b = b*t+v
    return b

data = {}
for n in range(14,31):
    # Recover the *polynomial* weight R[l,p] per incidence by exact
    # triangular inversion on actual single-line/single-plane matroids.
    # This avoids interpreting a signed rational column as packed digits.
    R = {}
    for l in range(2,n-2):
        for p in range(l+1,n-1):
            N = single(n,l,p)
            g = gamma(n,N)
            a = N.pop((l,p))
            R[l,p] = tuple(Q(v-sum(k*R[key][j] for key,k in N.items()),a)
                           for j,v in enumerate(g))
    U = gamma(n,{(2,3):3*comb(n,3)})
    cuts = cuts_for(U)
    den = lcm(*(x.denominator for v in R.values() for x in v))
    cols = {k:tuple(int(c*den) for c in v) for k,v in R.items()}
    def signed_integer_eval(g,t,j):
        return (-1)**j * int(ev(g,t)*t.denominator**(len(g)-1))
    vals = [{k:signed_integer_eval(v,t,j) for k,v in cols.items()}
            for j,t in enumerate(cuts,1)]
    assert all(signed_integer_eval(U,t,j)>0 for j,t in enumerate(cuts,1))
    bad = [sum(x<=0 for x in v.values()) for v in vals]
    print(n,"incidence columns",len(R),"nonpositive columns by separator",bad,
          "first bad (l,p) at first cut",next((k for k,x in vals[0].items() if x<=0),None),
          flush=True)
    data[n] = {"den":den,"cuts":[[t.numerator,t.denominator] for t in cuts],
               "cols":[[l,p,*v] for (l,p),v in cols.items()],"U":U}

with tempfile.NamedTemporaryFile(prefix="two-plane-columns-",suffix=".json.gz",delete=False) as f:
    with gzip.GzipFile(fileobj=f,mode="wb") as s:
        s.write(json.dumps(data,separators=(",",":")).encode())
    print("polynomial data",f.name,"bytes",f.tell(),flush=True)
```
