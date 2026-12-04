```python
import sympy as S

# Compare the retained and TOTAL critical energies: the discarded modes
# carry their own positive second-order contribution to the latter.
ks = [(3,0,0), (0,4,0), (-3,-4,0)]
nu = S.symbols("nu", real=True)
z = S.Matrix([0,0,1])
def neg(k): return tuple(-i for i in k)
def r(k): return S.sqrt(sum(i*i for i in k))
def J(U): return {k:x for k,x in U.items() if k in v}
def add(U,V):
    return {k:U.get(k,S.zeros(3,1))+V.get(k,S.zeros(3,1)) for k in U.keys()|V.keys()}
def L(U): return {k:-nu*r(k)**2*x for k,x in U.items()}
def B(U,V):
    out = {}
    for k,x in U.items():
        for l,y in V.items():
            d = tuple(a+b for a,b in zip(k,l))
            out[d] = out.get(d,S.zeros(3,1))-S.I*x.dot(S.Matrix(l))*y
    ans = {}
    for k,x in out.items():
        K = S.Matrix(k)
        if any(k): x = x-K*(K.dot(x)/K.dot(K))
        x = x.applyfunc(S.expand)
        if x != S.zeros(3,1): ans[k] = x
    return ans
def inner(U,V):
    return S.expand(sum(r(k)*x.conjugate().dot(V[k]) for k,x in U.items() if k in V))

v = {}
for k,s in zip(ks,[1,1,-1]):
    v[k] = z+S.I*s*S.Matrix(k).cross(z)/r(k)
    v[neg(k)] = v[k].conjugate()

u1 = add(L(v),B(v,v))
w1 = J(u1)
def second(h):
    return J(add(L(h),add(B(v,h),B(h,v))))
w2, Ju2 = second(w1), second(u1)
slope = 2*inner(v,w1)
cw = 2*(inner(w1,w1)+inner(v,w2))
cj = 2*(inner(w1,w1)+inner(v,Ju2))
cu = 2*(inner(u1,u1)+inner(v,Ju2))
print("common squared critical slope:",slope)
print("truncated squared critical curvature:",cw)
print("retained full curvature:",cj)
print("full curvature (all modes):",cu)
assert S.factor(cj-cw) == -S.Rational(33996096,23725)
excess = S.expand(cu-cw)
# sqrt(73)>8 and sqrt(13)>7/2. Round DOWN only positive coefficients.
assert excess.coeff(S.sqrt(73)) > 0 and excess.coeff(S.sqrt(13)) > 0
lower = excess.xreplace({S.sqrt(73):S.Integer(8), S.sqrt(13):S.Rational(7,2)})
assert lower.is_Rational and lower > 0
print("total full-minus-truncated curvature:",excess,">",lower)
```
