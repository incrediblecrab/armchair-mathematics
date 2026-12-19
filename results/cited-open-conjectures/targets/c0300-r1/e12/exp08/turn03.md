```python
from functools import cache
from itertools import combinations, product

def path(*v):
    return list(zip(v,v[1:]))

def cycle(n):
    return [(v,(v+1)%n) for v in range(n)]

P = cycle(5) + path(4,5,6,0) + path(6,7,8,1) + path(8,9,10,2)
ports = (3,5,7,9,10)
B = list(product((0,1),(2,3))) + path(0,4,5,1) + path(2,6,7,3) + path(4,8,9,10,11,5)
C = cycle(16) + [(2,14),(3,12),(5,11),(7,10),(8,15),(9,13)]
def masks(s):
    return [bytes.fromhex(t) for t in s.split()]

beq = masks("07833858a85443a4518658a2 584c83a285322c51689429c4 a88a455407709229b00e6186 545883a1a807344a51a807b0 b0a443494c138c3292499468")
bp = masks("""
458a512c9249b00b64132c 8c43a845328c700b340b54 251ae015c22cd02a856807 8661940b700738451aa443 2a459862910ed007b04926
4629922c914cb007d00e61 25588661922c924ca11649 611ce00d92619826c12c13 0b649245b00b9462198629 708c512c8354834c136886
07a85483700b708c134c23 2619e00bd026c138469807 2c837007d023d0234c310e 26c8258a510e916813a41a 458a700bb00eb043344a85
64834ca11a619807700e31 13a44338c423c823580798 13e0198668134ca1162946 154a914ca21ce00bb00768 6413c8239846910ee01a25""")
ceq = masks("050a140a051205180518030c11060912 0a1409120c110c030c03140a05180611 030c110c031403180318060912050a14 18050a140906091209120518030c1106 120c11061805180318030c1209140a05")
cp = masks("""
031806110c030c12050a11 120906110c110c03140318 031805120c110c11060912 120914030c120c1106110a 110618030c030c12091205
031806110c110c12051209 110a140906110c12051803 120914030c030c1106110a 110609120c030c03180512 110609120c120c03180314
06110c12091209140a1403 140a110609120912051806 06110a14090609120c0314 1209061805120c03140a11 14030c1209140906180512
140a051209060906110c12 140a051209120906110618 06110a14091209120c0314 14031806091409120c1205 120914030c12051806110a""")

def compatible_permutations(t, eq, dirs, side, a, d, q):
    full = (1<<q)-1
    allowed = [full]*q
    for i in range(5):
        old = t[ports[(a+d*i)%5]]
        forbidden = eq[i][dirs[i][side]]
        for j in range(q):
            if old>>j & 1:
                allowed[j] &= ~forbidden
    @cache
    def count(used):
        if used == full:
            return 1
        left = allowed[used.bit_count()] & ~used
        ans = 0
        while left:
            bit = left & -left
            ans += count(used|bit)
            left -= bit
        return ans
    return count(0)

cases = list(product((0,2),(1,-1),range(5)))
for name,q,b,edges,eq,templates,dirs in [
    ("B",8,3,B,beq,bp,[tuple(8+(s+j)%4 for j in range(4)) for s in (0,1,0,1,0)]),
    ("C16",5,2,C,ceq,cp,[(1,4,6,0)]*5)]:
    for m in eq+templates:
        assert all(z < 1<<q and z.bit_count()==b for z in m)
    assert all(not(m[u]&m[v]) for m in eq for u,v in edges)
    assert all(not(t[u]&t[v]) for t in templates for u,v in P)
    assert all(not(eq[i][dirs[i][1]] & eq[(i+1)%5][dirs[(i+1)%5][3]]) for i in range(5))
    counts = [[compatible_permutations(t,eq,dirs,side,a,d,q) for side,d,a in cases]
              for t in templates]
    def minimum_cover():
        for size in range(1,len(templates)+1):
            for ix in combinations(range(len(templates)),size):
                if all(any(counts[k][j] for k in ix) for j in range(len(cases))):
                    return ix
        raise AssertionError("previous pole certificates should cover their own alignments")
    ix = minimum_cover()
    print(name, "pole templates:", [templates[k].hex() for k in ix])
    print("counts of compatible color permutations (N+, N-, S+, S-; offsets 0..4):")
    for k in ix:
        print([counts[k][j:j+5] for j in range(0,20,5)])
```
