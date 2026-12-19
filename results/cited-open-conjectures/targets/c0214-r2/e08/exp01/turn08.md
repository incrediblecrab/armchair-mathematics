```python
from collections import defaultdict
from functools import lru_cache
from itertools import product
import sympy as sp

p = sp.symbols("p")
q = 1-p
def add(v, s, w):
    v[s] = sp.cancel(v.get(s, 0) + w)
    if v[s] == 0:
        del v[s]

# Subtract consecutive RREF rows to remove the geometric tails.
# D(i,j,k) is a proposed identity between suffix functions.
def D(i,j,k):
    v = {('L',i,j,k):q, ('R',i,j,k):p}
    if j:
        v['L',i+1,j-1,k] = -p
        v['R',i,j-1,k+1] = -q
    else:
        v['S',i+k] = -1
    return v

@lru_cache(None)
def step(s,a,c):
    if s[0] == 'S':
        t = s[1]+c-a
        return {('S',t):1} if t >= -1 else {}
    side,i,j,k = s
    ans = {}
    for z in (0,1):
        if (k+c-z if side=='L' else i+z-a) < 0:
            continue
        def gaps(g):
            if side=='L':
                return i+g-a,j+z-g,k+c-z
            return i+z-a,j+g-z,k+c-g
        legal = [(g,gaps(g)) for g in (0,1) if min(gaps(g))>=0]
        if not legal:
            add(ans,('S',i+j+k+c-a),1)
        for g,ss in legal:
            add(ans,(side,*ss),p*q if len(legal)==2 else (p if g else q))
    return ans

def decompose(i,j,k,a,c):
    v = {}
    for s,x in D(i,j,k).items():
        for t,y in step(s,a,c).items():
            add(v,t,x*y)
    out = {}
    while True:
        t = max((s for s in v if s[0]=='L'),key=lambda s:s[2],default=None)
        if t is None:
            break
        _,I,J,K = t
        coeff = sp.factor(v[t]/q)
        out[I-i,J-j,K-k] = coeff
        for s,x in D(I,J,K).items():
            add(v,s,-coeff*x)
    assert not v, (i,j,k,a,c,v)
    return tuple(sorted(out.items()))

rules = defaultdict(dict)
for i,j,k in product(range(3),range(5),range(3)):
    for a,c in product(range(2),repeat=2):
        sig = (i==0,min(j,2),k==0,a,c)
        res = decompose(i,j,k,a,c)
        if sig in rules:
            assert rules[sig] == res, (sig,i,j,k,rules[sig],res)
        rules[sig] = res
print("Distinct boundary/bit signatures verified symbolically:", len(rules))
classes = defaultdict(list)
for sig,res in rules.items():
    classes[res].append(sig)
print("Distinct induced transition stencils:", len(classes))
for res,sigs in classes.items():
    print("example (i=0?, min(j,2), k=0?,a,c):",sigs[0],
          "multiplicity",len(sigs),"output (gap differences, weight):",res)
```
