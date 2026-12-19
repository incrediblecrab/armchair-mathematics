```python
import base64, zlib
from collections import Counter

raw = zlib.decompress(base64.b85decode("c-n1_K@z|q2m>(;_WwVw*ir&Dw{?jiB4foO8_lkW^Ln0<m(z3EJ#+f(k6$0451iXP+B~nDQrCs&zSTZx-^2C(qQldFX!k(1dTsM|;IDrJ|H%g9"))
assert len(raw) == 24*16
def sub(a,b):
    return (a%5-b%5)%5 + 5*((a//5-b//5)%5)
def add(a,b):
    return (a%5+b%5)%5 + 5*((a//5+b//5)%5)
def dot(a,b):
    return ((a%5)*(b%5)+(a//5)*(b//5))%5

# Normalize the dominant pair sum to zero. This is induced by a common
# translation of all 40 quinary tags by minus half the dominant pair sum.
hist = Counter()
for i in range(24):
    P = raw[16*i:16*(i+1)]
    (p,m),(_,m2) = Counter(P).most_common(2)
    assert m == 9 and m2 <= 4
    Q = [sub(x,p) for x in P]
    f = [[0]*25 for _ in range(11)]
    f[0][0] = 1
    for x in Q:
        for j in range(10,0,-1):
            for y in range(25):
                f[j][add(x,y)] += f[j-1][y]
    H = [y for y in range(25) if f[8][y] == 0]
    assert H and f[10][0] == 0
    # Look for a single linear projection with value 1 on every hole.
    forms = [a for a in range(1,25) if all(dot(a,h)==1 for h in H)]
    assert forms
    a = min(forms)
    assert sum(dot(a,x) for x in Q)%5 == 2
    hist[(len(H),len(forms))] += 1
    print(i, "nonzero remainder", sorted(x for x in Q if x),
          "holes", H, "separating form", a)
print("(|H|, number of separating forms) -> pair orbits:", dict(sorted(hist.items())))

# Every singleton must now project to 1: the seven planes avoiding it
# have negative sums projecting to 1, and each other singleton occurs four
# times. But exchanging a singleton with a different endpoint of a zero
# pair would leave only eight zero pairs and all other multiplicities <=5.
# Such a re-pairing is outside every surviving orbit. Hence both endpoints
# must equal the singleton, forcing that singleton to be 0, a contradiction.
```
