```python
from itertools import combinations, product

# Euclidean F4, with all roots scaled by 2.
Sroots = [(0,2,-2,0), (0,0,2,-2), (0,0,0,2), (1,-1,-1,-1)]
roots = set(product((-1,1), repeat=4))
for i in range(4):
    for a in (-2,2):
        roots.add(tuple(a*int(k==i) for k in range(4)))
for i,j in combinations(range(4),2):
    for a,b in product((-2,2),repeat=2):
        roots.add(tuple(a*int(k==i)+b*int(k==j) for k in range(4)))

def coeff(v):
    d = v[0]
    a = (v[1]+d)//2
    b = (v[2]+2*a+d)//2
    c = (v[3]+2*b+d)//2
    ans = (a,b,c,d)
    assert tuple(sum(ans[j]*Sroots[j][k] for j in range(4)) for k in range(4)) == v
    return ans

pos = sorted((v for v in roots if min(coeff(v))>=0), key=lambda v:(sum(coeff(v)),coeff(v)))
R = pos + [tuple(-c for c in v) for v in pos]
assert len(pos)==24 and set(R)==roots
ind = {v:i for i,v in enumerate(R)}
def dot(u,v):
    return sum(a*b for a,b in zip(u,v))
def reflect(r,v):
    m,n = 2*dot(r,v),dot(r,r)
    assert m%n==0
    return tuple(b-(m//n)*a for a,b in zip(r,v))
T = [bytes(ind[reflect(r,v)] for v in R) for r in pos]
S = [T[ind[r]] for r in Sroots]
E = bytes(range(48))
def compose(g,h):
    return bytes(g[i] for i in h)
def word(s):
    g = E
    for ch in s:
        g = compose(g,S[int(ch)-1])
    return g
def interval(s):
    K = {E}
    for ch in s:
        t = S[int(ch)-1]
        K |= {compose(g,t) for g in K}
    return K
def length(g):
    return sum(i>=24 for i in g[:24])
def desc(g):
    return ''.join(str(i+1) for i,r in enumerate(Sroots) if g[ind[r]]>=24)
def name(i):
    return ''.join(str(k) for k in coeff(pos[i]))

ww,xx,zz = "2132132343213234321323","123432132432","1232432132432"
w,x,z = map(word,(ww,xx,zz))
I = interval(ww)
assert all(length(word(s))==len(s) for s in (ww,xx,zz))
assert x in interval(zz) and z in I and x in I
J = set(desc(w)) & set(desc(x))
assert J==set("23")
def missing(h):
    return [name(i) for i,t in enumerate(T) if compose(t,h) not in I]
def degree(h):
    return 24-len(missing(h))
def matrix2(g):
    return tuple(R[g[ind[tuple(2*int(k==i) for k in range(4))]]] for i in range(4))

print("root names = coefficients in simple basis; 2g columns use Euclidean coordinates")
for s,g in ((ww,w),(xx,x),(zz,z)):
    print(s,"length",length(g),"right descents",desc(g),"degree",degree(g),
          "missing",missing(g),"columns",matrix2(g))
print("interval size",len(I))
print("all upward reflection products at x in I: label, length, right descents, degree, missing labels")
for i,t in enumerate(T):
    h = compose(t,x)
    if h in I and length(h)>length(x):
        print(name(i),length(h),desc(h),degree(h),missing(h),
              "ELIGIBLE" if J<=set(desc(h)) else "", "WITNESS" if h==z else "")
assert degree(x)==length(w)<degree(z)
assert all(degree(h)==length(w) for h in (compose(t,x) for t in T)
           if h in I and length(h)>length(x) and J<=set(desc(h)))

v,s = z,zz
while not J<=set(desc(v)):
    j = min(J-set(desc(v)))
    v = compose(v,S[int(j)-1])
    s += j
assert v in I and x in interval(s) and length(v)==len(s)
print("raised witness",s,"length",length(v),"descents",desc(v),"degree",degree(v),"missing",missing(v))

w0 = bytes((i+24)%48 for i in range(48))
print("w0*w length-two words",[a+b for a in "1234" for b in "1234" if word(a+b)==compose(w0,w)])
if w==compose(w0,word("14")):
    # s1 and s4 commute: h <= w iff w0*h uses both 1 and 4.
    # Omitting 1 fixes (2,2,0,0); omitting 4 fixes (2,0,0,0).
    u1,u4 = ind[(2,2,0,0)], ind[(2,0,0,0)]
    W = [E]
    seen = {E}
    for g in W:
        for t in S:
            h = compose(g,t)
            if h not in seen:
                seen.add(h)
                W.append(h)
    assert len(W)==1152
    assert I=={g for g in W if g[u1]!=w0[u1] and g[u4]!=w0[u4]}
    print("two-vector interval test verified on all",len(W),"elements")
```
