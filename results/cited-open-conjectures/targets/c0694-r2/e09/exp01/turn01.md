```python
from collections import Counter
from functools import cache
from itertools import permutations
from math import factorial
from importlib.util import find_spec
from shutil import which

n = 16
X = [(), (5,), (4,2), (3,3), (3,2,2), (2,2,2,2)]
Q = [(4,), (3,2), (2,2,2)]

@cache
def parts(n, cap=16):
    if not n:
        return ((),)
    return tuple((a,)+b for a in range(min(n,cap),0,-1) for b in parts(n-a,a))

@cache
def chi(lam, mu):
    if not mu:
        return int(not lam)
    r, *rest = mu
    b = tuple(v+len(lam)-1-i for i,v in enumerate(lam))
    ans = 0
    for v in b:
        w = v-r
        if w < 0 or w in b:
            continue
        t = sorted((set(b)-{v})|{w}, reverse=True)
        nu = tuple(z for i,u in enumerate(t) if (z:=u-len(t)+1+i))
        ans += (-1)**sum(w<u<v for u in b)*chi(nu,tuple(rest))
    return ans

def ctype(p):
    seen = set()
    a = []
    for i in range(len(p)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j, k = p[j], k+1
            a.append(k)
    return tuple(sorted(a,reverse=True))

def multiplicities(c):
    k = sum(c)
    s = []
    for a in c:
        j = len(s)
        s.extend([*range(j+1,j+a),j])
    H = Counter(ctype(p) for p in permutations(range(k))
                if all(p[s[i]]==s[p[i]] for i in range(k)))
    h = H.total()
    m = {}
    for u in parts(k):
        tot = sum(v*chi(u,t) for t,v in H.items())
        assert tot >= 0 and tot%h==0
        if tot:
            m[u] = tot//h
    def horizontal(l,u):
        return len(u)<=len(l) and all(
            l[i] >= (u[i] if i<len(u) else 0) >= (l[i+1] if i+1<len(l) else 0)
            for i in range(len(l)))
    out = {l:sum(v for u,v in m.items() if horizontal(l,u)) for l in parts(n)}
    size = factorial(n)//(factorial(n-k)*h)
    assert sum(v*chi(l,(1,)*n) for l,v in out.items()) == size
    return out, size

R = {c:multiplicities(c) for c in X+Q}
mx = {l:sum(R[c][0][l] for c in X) for l in parts(n)}
mq = {l:sum(R[c][0][l] for c in Q) for l in parts(n)}
print("shell class sizes", [R[c][1] for c in X], "total", sum(R[c][1] for c in X))
print("odd length-three class sizes", [R[c][1] for c in Q])
print("exact conjugation block sizes (partition, shell multiplicity, odd multiplicity)")
for l,v in mx.items():
    if v:
        print(l,v,mq[l])
print("ordered shell pair orbits",sum(v*v for v in mx.values()))
print("symmetric shell matrix parameters",sum(v*(v+1)//2 for v in mx.values()))
print("shell x odd coverage row orbits",sum(mx[l]*mq[l] for l in mx))
print("PSD tools", {p:bool(find_spec(p)) for p in
                    ("cvxpy","clarabel","scs","cvxopt","mosek","sksparse","flint","numba")})
print("solver binaries", {p:which(p) for p in ("csdp","sdpa","dsdp5")})
```
