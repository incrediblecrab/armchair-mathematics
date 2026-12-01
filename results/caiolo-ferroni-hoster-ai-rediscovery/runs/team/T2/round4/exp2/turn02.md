```python
import sympy as sp

z = sp.symbols("z")
pairs = {
    (1,1,1): ([290,95101,1684915,3958547,752054], [309,103556,1852639,4378803,835652]),
    (1,1,2): ([448,304541,9409404,42628172,27132465], [483,336269,10487846,47774154,30526880]),
    (1,1,3): ([634,886657,45779316,360753486,513387309,68297690], [689,987546,51441889,407361437,581666217,77583204]),
    (1,2,2): ([651,915253,47354504,373434184,531542034,70711359], [713,1029297,53754769,426031568,608460174,81153687]),
    (1,1,4): ([848,2422751,203038377,2604407901,6912507161,3019415018], [927,2714757,229404228,2955496293,7867210982,3443985028]),
    (1,2,3): ([887,2554544,214748923,2757280103,7319625298,3196771237], [982,2906977,246562298,3179920309,8465881725,3705227736]),
    (2,2,2): ([904,2612789,220064703,2828019390,7510525838,3280754720], [1011,3010888,256008098,3304905602,8801928855,3852731607])
}
groups = {}
for t, (p, n) in pairs.items():
    P, N = (sp.Poly.from_list(c[::-1], z, domain=sp.ZZ) for c in (p, n))
    d = P.degree()
    groups.setdefault(d, []).extend((P, N))
    assert P.gcd(N).degree() == 0
    intervals = (P*N).intervals(eps=sp.Rational(1, 10**8))
    assert len(intervals) == 2*d
    word = []
    for (a, b), mult in intervals:
        assert mult == 1 and b < 0
        if a == b:
            in_p, in_n = P.eval(a) == 0, N.eval(a) == 0
        else:
            in_p, in_n = P.eval(a)*P.eval(b) < 0, N.eval(a)*N.eval(b) < 0
        assert in_p != in_n
        word.append("P" if in_p else "N")
    print(t, "paired gamma roots, left to right:", "".join(word))

for d, polys in groups.items():
    cuts = {}
    for exponent in range(5, -17, -1):
        x = -sp.Integer(2)**exponent
        if any(f.eval(x) == 0 for f in polys):
            continue
        counts = {int(f.count_roots(-sp.oo, x)) for f in polys}
        if len(counts) == 1:
            cuts.setdefault(counts.pop(), []).append(exponent)
    chosen = [cuts[i][len(cuts[i])//2] if i in cuts else None for i in range(1, d)]
    print("degree", d, "shared cuts across all ranks, exponents of -2^e:", chosen)
```
