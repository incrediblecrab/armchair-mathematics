```python
from math import comb
from sympy import Poly, Symbol, ZZ

X = Symbol("x")
def poly(v): return Poly(v, X, domain=ZZ)
z, one, x = map(poly, (0, 1, X))
S, L = "100", "1000"
P = (S+L)*2 + (L+S)*2
p = len(P)
assert len({P[r:]+P[:r] for r in range(p)}) == p == 28

# State (a,b): numbers used at the preceding two heights.
def step(states, cap, initial=0):
    out = {}
    for (a,b), w in states.items():
        slots = a+b+initial
        for j in range(1+cap if slots else 1):
            ways = comb(slots+j-1, j) if j else 1
            key = (b,j)
            out[key] = out.get(key,z) + w * ways * x**j
    return out

def tile(word):
    # From the first white of word through the first white of the next tile.
    bits = tuple(map(int, word+"100"))
    caps = [1-bits[i]+bits[i+1] for i in range(2,len(word)+2)]
    st = {(0,1):one}
    for c in caps:
        st = step(st,c)
    assert set(st) == {(0,0),(0,1)}
    D,F = st[0,0],st[0,1]
    print(word, "caps", caps, "dead", D.as_expr(), "live", F.as_expr())
    return D,F

ds,fs = tile(S)
dl,fl = tile(L)
eu,ev,t = ds+fs*dl, dl+fl*ds, fs*fl
q = (one-t)*(one+t**2)
cnum = eu + t**2*ev
assert (one+t)*(cnum) == eu+t*eu+t**2*ev+t**3*ev
assert (one+t)*q == one-t**4

A = B = z
for r in range(p):
    def bit(i): return int(P[(r+i-1)%p])
    cut = 3 + ((2-r-3)%p)  # aligned to the first white in the first U
    st = {(0,0):one}
    for h in range(cut+1):
        cap = bit(1) if h == 0 else 1-bit(h)+bit(h+1)
        st = step(st, cap, int(h <= 2-bit(p)))
    assert set(st) == {(0,0),(0,1)}
    A += st[0,0]
    B += st[0,1]

n = (one-x)*(A*q+B*cnum)
g = n.gcd(q)
nr,qr = n.exquo(g),q.exquo(g)
if qr.nth(0) == -1:
    nr,qr = -nr,-qr
assert qr.nth(0) == 1
print("P =", P, "rotations =", p)
print("T =", t.as_expr(), "gcd(N,Q) =", g.as_expr())
print("reduced degrees (num,den) =", (nr.degree(),qr.degree()))
print("reduced numerator, ascending coefficients =", list(reversed(nr.all_coeffs())))

# Independent check: reverse actual partitions, without heights or transfers.
depth = 8
pred = []
for i in range(depth+1):
    pred.append(int(nr.nth(i)-sum(qr.nth(j)*pred[i-j] for j in range(1,i+1))))
for k in (1,2):
    cumulative = [0]*(depth+1)
    def visit(part,d):
        cumulative[d] += 1
        if d == depth: return
        ell = len(part)
        for i,v in enumerate(part):
            if v < ell-1: break
            if i and part[i-1] == v: continue
            prev = tuple(u+1 for u in part[:i]+part[i+1:]) + (1,)*(v-ell+1)
            visit(prev,d+1)
    for r in range(p):
        bits = (P[r:]+P[:r])*k
        root = tuple(v for i,b in enumerate(bits,1) if (v := p*k-i+int(b)) > 0)
        visit(root,0)
    levels = [cumulative[0]]+[b-a for a,b in zip(cumulative,cumulative[1:])]
    assert levels == pred
    print("direct partition levels, k =", k, ":", levels)
```
