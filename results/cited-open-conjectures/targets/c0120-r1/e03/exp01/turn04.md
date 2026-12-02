```python
from math import comb, prod
from fractions import Fraction

def mul(F, shifts):
    H = {}
    for v in shifts:
        for k, c in F.items():
            w = k + v
            H[w] = H.get(w, 0) + c
    return H

# Independently expand the seven Ptolemy terms at (m,h)=(2,0).
# Base 16 suffices: every central numerator exponent is <=8, every ear exponent <=4.
a = [16**i for i in range(3)]
u = [16**i for i in range(3,6)]
F = G = {0: 1}
for i in range(3):
    j,r = (i+1)%3,(i+2)%3
    terms = [a[i], 2*a[i], a[i]+a[j], 2*a[i]+a[j],
             a[r]+u[j], a[r]+a[i]+u[j], a[j]+u[i]+u[j]]
    for _ in range(2):
        F = mul(F, terms)
        G = mul(G, [0,u[j],u[i]+u[j]])
assert sum(F.values()) == 7**6
for v,c in F.items():
    k = tuple((v//d)%16 for d in a)
    e = tuple((v//d)%16 for d in u)
    b = tuple(k[i]-2-e[i-1]+e[(i+1)%3] for i in range(3))
    assert all(0<=b[i]<=4-e[i] for i in range(3))
    assert c == G[v-v%u[0]]*prod(comb(4-e[i],b[i]) for i in range(3))
print("Independent Ptolemy coefficient checks:",len(F),flush=True)

# At (16,3), extracting u2^0 u1^6 and the minimum a0 power a0^10
# in the Ptolemy numerator leaves
# C(16,6) a1^16 (1+a1)^26 (1+a2)^35 (a2+a1*u0)^25.
def coeff(q):
    return comb(16,6)*comb(25,q)*comb(26,25-q)*comb(35,5+q)
ratio = Fraction(coeff(12)**2,coeff(11)*coeff(13))
assert ratio == Fraction(13034,8619)
print("Independent full ear minimum ratio check:",ratio,flush=True)

def tri(n):
    return n*(n+1)//2 if n>0 else 0

def counts(p):
    support = central_lines = central_tests = ear_lines = ear_tests = g_lines = 0
    for j in range(3):
        A,B,C = p[j],p[(j+1)%3],p[(j+2)%3]
        for x in range(A+B+1):
            for y in range(B+C+1):
                # x,y are e_(j+1),e_(j+2). Let t be the number of copies
                # of the middle factor contributing z_(j+2). At t=min(B,y)
                # the attainable e_j interval contains those for all lesser t.
                t = min(B,y)
                if x>A+t:
                    continue
                lo,hi = y-t,C+min(A,x)
                d = hi-lo+1
                g_lines += 1
                t0,t1 = A+C-hi,A+C-lo
                U,V = A+B-x,B+C-y
                other = (U+1)*(V+1)
                sum_widths = d*(t0+t1+2)//2
                if j==0:
                    support += sum_widths*other
                central_lines += d*other
                central_tests += (tri(t1-1)-tri(t0-2))*other
                # For consecutive ear exponents the central boxes overlap
                # in (s_j-e_j+1)*U*V points (e_j the larger exponent).
                ear_lines += sum_widths*(U+V+1)+(t1+1)*U*V
                ear_tests += (max(d-2,0)*(t0+t1)//2)*max(U-1,0)*max(V-1,0)
    return support,central_lines,central_tests,ear_lines,ear_tests,g_lines

assert counts((2,2,2))[0] == len(F)
total = tuple(map(sum, zip(*(counts((m,m,m+h))
                             for m in range(2,17) for h in (0,1,3)))))
assert total[-2:] == (2915499290,55545)
print("Totals (support points, central slices, central triples, ear slices, ear triples, g lines):",total)
```
