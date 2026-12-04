```python
import sympy as S
from collections import defaultdict

# Exact time jets at n=nu=1, N=2, for the actual unforced solution.
# All fields are independent of x3. Horizontal velocities are independent
# of L, vertical velocities linear in L; each pairing is affine in L^2.
I, V = S.I, S.Matrix
Z = V([0,0,0])
def d(k): return k[0]**2 + k[1]**2
def clean(U):
    out = {}
    for k,v in U.items():
        v = v.applyfunc(S.expand)
        if v != Z: out[k] = v
    return out
def comb(*terms):
    out = defaultdict(lambda: Z)
    for c,U in terms:
        for k,v in U.items(): out[k] = out[k] + c*v
    return clean(out)
def B(U,W):
    out = defaultdict(lambda: Z)
    for j,u in U.items():
        for k,w in W.items():
            r = (j[0]+k[0],j[1]+k[1])
            out[r] = out[r] + I*(u[0]*k[0]+u[1]*k[1])*w
    return clean(out)
def proj(U):
    out = {}
    for (x,y),u in U.items():
        k = V([x,y,0])
        out[x,y] = u - k*(k.dot(u)/d((x,y))) if (x,y)!=(0,0) else u
    return clean(out)
def lap(U): return {k:-d(k)*u for k,u in U.items()}
def cut(U,hi): return {k:u for k,u in U.items() if (d(k)>4)==hi}
def pair(U,A):
    return S.expand(sum(S.sqrt(d(k))*u.dot(A.get((-k[0],-k[1]),Z)) for k,u in U.items()))
def jets(L):
    U = {(1,0):V([0,1,-I*L])/2, (1,1):V([-1,1,-I*L])/2}
    U.update({(-x,-y):u.conjugate() for (x,y),u in list(U.items())})
    u,w,q,h = [U],[U],[{}],[{}]
    for j in range(3):
        c = S.Rational(1,j+1)
        adv = proj(comb(*[(1,B(u[i],u[j-i])) for i in range(j+1)]))
        lowadv = cut(proj(comb(*[(1,B(w[i],w[j-i])) for i in range(j+1)])),True)
        uj = comb((c,lap(u[j])),(-c,adv))
        u.append(uj); w.append(cut(uj,False)); q.append(cut(uj,True))
        h.append(comb((c,lap(h[j])),(-c,lowadv)))
    def series(X,Y):
        return [S.expand(-sum(pair(w[i],B(X[j],Y[m-i-j]))
                       for i in range(m+1) for j in range(m-i+1))) for m in range(4)]
    def plus(A,C): return [S.expand(a+c) for a,c in zip(A,C)]
    heat = plus(series(w,h),series(h,w))
    mixed = plus(series(w,q),series(q,w))
    highhigh = series(q,q)
    return [heat,[S.expand(a-b) for a,b in zip(mixed,heat)],highhigh]
A,C = jets(0),jets(1)
X = S.symbols("X",real=True)
rows = [[S.expand(a+(c-a)*X) for a,c in zip(aa,cc)] for aa,cc in zip(A,C)]
total = [S.expand(sum(z)) for z in zip(*rows)]
assert S.simplify(total[1]-(S.sqrt(2)-1)*(X-5-S.sqrt(2))/40)==0
crit = 5+S.sqrt(2)  # 4*n^2+1+n*beta, n=1
for name,row in zip(("first heat response from actual w","q-h mixed correction","high-high","total"),
                    rows+[total]):
    tuned = [S.simplify(x.subs(X,crit)) for x in row]
    assert tuned[:3] == [0,0,0]
    print(name, ": t^3 coefficient at exact quartic cancellation =",tuned[3],
          "; sign =",S.sign(tuned[3]))
```
