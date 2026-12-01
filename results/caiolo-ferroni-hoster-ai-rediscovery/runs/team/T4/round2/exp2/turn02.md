```python
from itertools import product, accumulate
from math import comb, prod
import sympy as S

z, t = S.symbols("z t")
Z = S.Poly(z, z, domain=S.QQ)

def gamma_at(k, s, m, n):
    ranks, sizes = (3,)*k + (s,), (m,)*k + (n,)
    H = {}
    for a in product(*(range(r+1) for r in ranks)):
        h = sum(a)
        if not h:
            H[a] = [1]
            continue
        # Theorem 4.1, grouped by the penultimate flat:
        # each entry is (number of subflats) times |mu(subflat,flat)|.
        W = [[1 if j == u else
              comb(N,j)*comb(N-j-1,r-j-1) if u == r else comb(u,j)
              for j in range(u+1)] for u,r,N in zip(a,ranks,sizes)]
        delta = [0]*(h+1)
        for b in product(*(range(u+1) for u in a)):
            g = h-sum(b)
            if g < 2:
                continue
            w = prod(row[j] for row,j in zip(W,b))
            for i,v in enumerate(H[b]):
                delta[i+1] += w*v
                delta[i+g] -= w*v
        p = list(accumulate(delta[:h]))
        p[0] += prod(row[0] for row in W)
        assert p == p[::-1]
        H[a] = p
    h -= 1
    R, ans = H[ranks][:], []
    for i in range(h//2+1):
        ans.append(R[i])
        for j in range(h-2*i+1):
            R[i+j] -= ans[-1]*comb(h-2*i,j)
    assert not any(R)
    return ans

def newton(vals):
    p, b = Z*0, Z**0
    for i in range(len(vals)):
        p += vals[0]*b
        vals = [v-u for u,v in zip(vals, vals[1:])]
        b = ((Z-i)*b).mul_ground(S.Rational(1,i+1))
    return p

def sign_on_ray(p):
    v = p.all_coeffs()
    return 1 if all(a > 0 for a in v) else -1 if all(a < 0 for a in v) else 0

def eval_t(cs, q):
    v = cs[-1]
    for c in cs[-2::-1]:
        v = v.mul_ground(q)+c
    return v

for k,s in product((2,3),(2,4)):
    pair = []
    for grow in (False,True):
        D = 2*k+(s-1 if grow else 0)
        rows = [gamma_at(k,s,j,2*j if grow else s+1) for j in range(3,5+D)]
        cs = [newton(list(col[:-1])) for col in zip(*rows)]
        assert [p.eval(D+1) for p in cs] == rows[-1]
        pair.append(cs)
        d = len(cs)-1
        # A single U_{3,m} has gamma root lambda=-(m-1)/(m+1).
        # Test whether the repeated product-term root ever survives in the sum.
        cross = sum((p*(-Z-2)**i*(Z+4)**(d-i) for i,p in enumerate(cs)), Z*0)
        cross = cross.shift(-3).clear_denoms(convert=True)[1].primitive()[1]
        sqf = cross.to_field().sqf_part()
        intervals = sqf.intervals(inf=3,eps=S.Rational(1,256))
        boxes, samples = [], {3}
        for (a,b),_ in intervals:
            while a < b and S.ceiling(a) <= S.floor(b):
                v = S.ceiling(a)
                if sqf.eval(v) == 0:
                    a = b = v
                    break
                a,b = sqf.refine_root(a,b,eps=(b-a)/4)
            boxes.append((a,b))
            if a == b and a.q == 1:
                samples.update((int(a)-1,int(a),int(a)+1))
            else:
                samples.update((int(S.floor(a)),int(S.ceiling(b))))
        print("family",k,s,"2m" if grow else "s+1",
              "moving-root crossings for real m>=3:", boxes)
        for j in sorted(v for v in samples if v >= 3):
            p = S.Poly.from_list([a.eval(j-3) for a in reversed(cs)],t,domain=S.QQ)
            lam = -S.Rational(j-1,j+1)
            mid = int(p.eval(lam) == 0)
            if mid:
                p = p.exquo(S.Poly(t-lam,t,domain=S.QQ))
            left, right = p.count_roots(-S.oo,lam), p.count_roots(lam,0)
            assert left+mid+right == d
            print("  m",j,"gamma roots left/equal/right of lambda:",(left,mid,right))

    # Look for one list of rational root separators valid on the entire
    # m>=3 ray for BOTH choices of the last factor.
    groups = []
    for q in sorted({S.Integer(2)**i*b for i in range(-23,7)
                     for b in (1,S.Rational(3,2))} | {S.Integer(0)}):
        sig = [sign_on_ray(eval_t(cs,-q)) for cs in pair]
        if sig[0] and sig[0] == sig[1]:
            if not groups or groups[-1][0] != sig[0]:
                groups.append((sig[0],[]))
            groups[-1][1].append(q)
    print("common sign runs:", [a for a,_ in groups])
    if len(groups) == d+1:
        cuts = [min(qs,key=lambda q:(q.p+q.q,q.q)) for _,qs in groups[1:-1]]
        assert all(sign_on_ray(cs[0]) == sign_on_ray(cs[-1]) == 1 for cs in pair)
        print("uniform certificate, successive t from zero toward -infinity:",
              [0]+[-q for q in cuts]+[-S.oo], flush=True)
```
