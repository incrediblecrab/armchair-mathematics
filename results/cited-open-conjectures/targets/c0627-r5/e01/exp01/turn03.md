```python
import sympy as S

# The two exceptional rounded boxes leave one rare pair: 3 (up to
# permutation) or 6. Globally complement so its larger capacity is A=t.
# Its total capacity is >=5, so t>=3. Rounding gives t<=q/8-1.
# The other ten capacities have total deficit A+B-5 <= 2t-5 from
# their maxima q-1. Thus EACH is at least H=q-2t+4.
z, v = S.symbols("z v", nonnegative=True)
t = 3 + z
q = 8*(t+1) + v
H = q-2*t+4

def lower(f):
    p = S.Poly(S.expand(f), z, v, domain=S.QQ)
    assert p.total_degree() <= 1
    assert p.coeff_monomial(z) >= 0 and p.coeff_monomial(v) >= 0
    return p.coeff_monomial(1)

def certify(label, rare, ds, Y, coords):
    # Start with x_i=max(delta_i,0), y_i=max(-delta_i,0).
    # Complete by adding P neutral pairs, each contributing u.
    absds = []
    for d in ds:
        sign = 1 if S.sympify(d).subs({z:0, v:0}) >= 0 else -1
        assert lower(sign*d) >= 0
        absds.append(sign*d)
    m = ds[rare]
    assert lower(m) >= 1 and lower(t-m) >= 0
    P = S.expand(Y - sum((a-d)/2 for a,d in zip(absds,ds)))
    assert S.expand(sum(absds)+2*P-5*q) == 0
    for i in range(5):
        assert S.expand(Y+ds[i]+(ds[5] if i<2 else 0)-coords[i]*q) == 0
    rooms = [H-absds[i] for i in range(6) if i!=rare]
    margins = (min(lower(r) for r in rooms), lower(P), lower(sum(rooms)-P))
    assert min(margins) >= 0
    print(label, "exact lower bounds (individual room, pairs needed, spare room):", margins)

certify("rare 3", 2, [q-2*t,-2*t,t,t,t,3*t], 2*q-t, [3,2,2,2,2])
for j in (1,2):
    # j*q == 1 mod 3 for q == j mod 3, hence s and Y are integral.
    s = (j*q-1)/3
    n = j+1
    ds = [(q if i<n else 0)-s-int(i<2) for i in range(5)] + [S.Integer(1)]
    certify(f"rare 6, q={j} mod 3", 5, ds, 2*q+s,
            [3 if i<n else 2 for i in range(5)])
```
