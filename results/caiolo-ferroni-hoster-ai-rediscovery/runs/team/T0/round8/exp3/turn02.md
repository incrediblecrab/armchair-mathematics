```python
import sympy as s

u, t = s.symbols("u t")  # u = m - 4
data = {
    "adjacent": [
        [68853,19745203,324156229,720223910,130801225],
        [97098,26546316,426483668,933751615,167649860],
        [78531,20658363,326408347,706773669,125822922],
        [34044,8678804,135334389,290522249,51381865],
        [6144,1526720,23556288,50220800,8835904]],
    "disjoint": [
        [71835,20606489,338212569,751155677,136360761],
        [102630,28066103,450761410,986448906,177026484],
        [84010,22104753,349131411,755573877,134438222],
        [36834,9391200,146374381,314027457,55505241],
        [6720,1669632,25745536,54848256,9643392]]
}
basis = [s.prod(u-i for i in range(k))/s.factorial(k) for k in range(5)]
R = s.ZZ[u]
Q = s.Rational
cuts = [Q(-21,4), Q(-5), Q(-7,16), Q(-2,5),
        Q(-3,40), Q(-1,15), Q(-1,225), Q(-1,275)]
expected = [1,-1,-1,1,1,-1,-1,1]
all_margins = [[] for _ in cuts]

for name, rows in data.items():
    G = sum(b * sum(c*t**j for j,c in enumerate(row))
            for b,row in zip(basis,rows))
    f = s.Poly(s.Poly(24*G, t, u).primitive()[1].as_expr(), t, domain=R)
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        A,B = seq[-2:]
        assert A.degree() == B.degree()+1
        C = -A.prem(B)
        if len(seq) > 2:
            C = C.exquo(s.Poly(A.LC()**2, t, domain=R))
        seq.append(C)
    assert [p.degree() for p in seq] == [4,3,2,1,0]

    print(name, "signed subresultant Sturm sequence", flush=True)
    for p in seq:
        info = []
        for v in (p.LC(), p.TC()):
            q = s.Poly(v, u).primitive()[1]
            intervals = q.intervals(eps=Q(1,1000))
            exceptional = [(ab,n) for ab,n in intervals if ab[1] >= 0]
            info.append((q.degree(), s.sign(q.eval(0)), len(intervals),
                         intervals[-1][0] if intervals else None, exceptional))
        print("t-degree", p.degree(), "(u-degree, sign at 0, distinct real roots,"
              " rightmost isolator, possible u>=0): LC, TC =", info, flush=True)

    for k,(v,sign) in enumerate(zip(cuts,expected)):
        a,b = int(v.p), int(v.q)
        for row in rows:
            all_margins[k].append(sign*sum(c*a**j*b**(4-j) for j,c in enumerate(row)))
    x = s.symbols("x")
    H4 = s.Poly(sum(c*x**j*(1+x)**(8-2*j) for j,c in enumerate(rows[0])), x)
    print("m=4 H* coefficients ascending", H4.all_coeffs()[::-1], flush=True)

print("common cuts:", cuts)
print("minimum signed denominator-cleared evaluations over all ten Newton rows:",
      [min(v) for v in all_margins])
delta = [[b-a for a,b in zip(x,y)]
         for x,y in zip(data["adjacent"],data["disjoint"])]
print("minimum disjoint-minus-adjacent Newton entry in each gamma degree:",
      list(map(min, zip(*delta))))
```
