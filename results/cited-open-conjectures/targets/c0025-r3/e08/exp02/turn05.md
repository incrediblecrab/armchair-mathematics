```python
from collections import defaultdict
from fractions import Fraction as Q
from math import gcd

G = 2**21 * 3**9 * 5**4 * 7**2 * 11 * 13 * 23
degrees = (98280, 8386560, 8292375)
target = Q(89, 325)

# Turn 3: G-masses obtained by dividing each frame-stabilizer bin by c.
frame_bins = """
0 0 3 1/24
0 0 15 703/153600
0 0 63 1/48384
0 0 4095 1/2012774400
0 1 2 1/21
0 2 1 1/22
0 8 7 1/576
0 120 135 1/544320
1 0 2 29/420
1 1 1 2/23
2 0 1 37/480
3 6 6 1/90
4 0 11 1/2048
4 8 3 7/720
5 4 6 1/56
6 0 9 7/1728
6 6 3 1/66
8 0 7 1/6144
10 0 5 1/600
12 0 3 1/6144
12 0 51 1/15360
12 32 19 1/3456
16 32 15 1/768
21 28 14 1/1176
24 0 231 1/1179648
36 0 27 1/155520
42 96 117 1/20736
48 0 207 1/294912
60 120 75 1/36000
120 0 135 1/371589120
136 512 375 1/737280
264 2048 1783 1/389283840
378 2016 1701 1/58786560
2280 30720 32535 1/89181388800
98280 8386560 8292375 1/4157776806543360000
"""
# Turn 4: projective order, a, b, |C_Co1(g)| for distinct frame-free classes.
extra_classes = """
30 2 1 30
24 1 2 24
20 1 2 20
18 0 3 54
18 3 0 54
15 2 1 30
12 3 0 2592
12 7 8 288
12 3 0 288
10 5 10 600
9 0 3 486
9 9 6 486
6 3 12 15552
6 27 36 155520
5 5 10 15000
3 27 36 12597120
"""
counts = defaultdict(int)
for line in frame_bins.strip().splitlines():
    a,b,c,m = line.split()
    f = tuple(map(int,(a,b,c)))
    v = G*Q(m)
    assert c != "0" and v.denominator==1 and f not in counts
    counts[f] = int(v)
for line in extra_classes.strip().splitlines():
    n,a,b,C = map(int,line.split())
    assert C%n==0 and G%C==0 and a+b>0
    counts[a,b,0] += G//C

# Saturating each transitive first moment certifies that every uncounted
# element has precisely (0,0,0), without any class-identification assumption
# about unexamined elements.
moments = tuple(sum(v*f[i] for f,v in counts.items()) for i in range(3))
assert moments==(G,)*3 and sum(counts.values())<=G
counts[0,0,0] = G-sum(counts.values())
assert counts[degrees]==1
assert all((1+sum(f)).bit_count()==1 for f in counts)
print("G",G,"simultaneous derangements",counts[0,0,0])
print("joint support counts; columns neither, only a, only b, both")
for cpos in (False,True):
    print("has frame",cpos,
          [sum(v for (a,b,c),v in counts.items()
               if bool(c)==cpos and (bool(a)+2*bool(b))==mask) for mask in range(4)])
print("orbit, frame-positive fixers, frame-free fixers, D, delta, gap, 325D-89G")
for i in range(3):
    ns = [sum(v for f,v in counts.items() if bool(f[2])==cp and f[i])
          for cp in (True,False)]
    D = G-sum(ns)
    print(degrees[i], *ns, D, Q(D,G), Q(D,G)-target, 325*D-89*G)
print("orbital counts on all pairs of vector orbits")
for i in range(3):
    row = [Q(sum(v*f[i]*f[j] for f,v in counts.items()),G) for j in range(3)]
    assert all(v.denominator==1 for v in row)
    print(*row)
```
