```python
from itertools import accumulate, product
from math import comb
from fractions import Fraction

def counts(Cr, Cnext, Ur, U, Vr, Vnext, V):
    I = (Cnext - Vnext) * U
    N = (Cr - Ur) * V
    overlap = Vr * Vr
    return I, N, overlap, 2 * (I - N) + overlap

# Check the neighborhoods and the pair constraints directly from the definitions.
m, r, h = 6, 2, 2
full, marks = (1 << m) - 1, (1 << h) - 1
small = [x for x in range(1 << m) if x.bit_count() <= r]
boundary = [x for x in range(1 << m) if x.bit_count() == r + 1 and x & marks]
marked = [x for x in small if x & marks == marks]
def encode(d, e):
    return (full ^ d) | (e << m)
old = {encode(d, e) for d, e in product(small, repeat=2)}
A = {encode(d, e) for d, e in product(boundary, marked)}
B = {encode(d, e) for d, e in product(marked, boundary)}
def conflict(x, y):
    return min((x & y).bit_count(), 2*m - (x | y).bit_count()) < m - 2*r
NA, NB = [{x for x in old if any(conflict(x, y) for y in batch)} for batch in (A, B)]
F = (old - NA - NB) | A | B
mins = (min((x & y).bit_count() for x, y in product(F, repeat=2)),
        min(2*m - (x | y).bit_count() for x, y in product(F, repeat=2)))
assert mins == (2, 2)
print("direct (m,r,h), old,I,N,overlap,final,pair minima:",
      (m,r,h), len(old), len(A), len(NA), len(NA & NB), len(F), mins)

limit = 192
C = [[comb(k, j) for j in range(k + 1)] for k in range(2*limit + 1)]
S = [list(accumulate(row)) for row in C]
def katona(k, p):
    free = (k - p) % 2
    return S[k-free][(k-p)//2] << free

tested = ties = wins = balanced_suboptimal = 0
least_margin = None
for m in range(5, limit + 1):
    for r in range(2, (m-1)//2 + 1):
        p = m - 2*r
        base = S[m][r]**2
        P = max(katona(k,p)*katona(2*m-k,p) for k in range(p,m+1))
        balanced_suboptimal += (base < P)
        for h in range(2, r+1):
            k = m-h
            I,N,O,g = counts(C[m][r], C[m][r+1], C[k][r-h], S[k][r-h],
                             C[k][r], C[k][r+1], S[k][r])
            tested += 1
            wins += (base+g > P)
            ties += (base+g == P)
            if least_margin is None or (N-I)*least_margin[1] < least_margin[0]*O:
                least_margin = (N-I, O, (m,r,h))
            if (m,r,h) == (6,2,2):
                assert (I,N,O,base+g) == (len(A),len(NA),len(NA & NB),len(F))
                print("direct example full P:", P)
print("grid triples,wins,ties,suboptimal balanced splits:", tested,wins,ties,balanced_suboptimal)
print("grid minimum (N-I)/overlap:", Fraction(*least_margin[:2]), "at", least_margin[2])

# For large dimensions generate all admissible split factors by Pascal's identity.
# a[i] = S(p+2i,i); odd/odd splits are dominated since a[i+1] >= 4*a[i].
def split_factors(p, r):
    a, d = [1], 1
    for i in range(1, 2*r+1):
        k = p+2*i
        d = d*(k-1)*(k-2)//(i*(p+i-1))  # binom(k-1,i)
        a.append(4*a[-1] + (p-1)*d//(k-1))
    return a

def ray(m,r,h):
    p, k = m-2*r, m-h
    a = split_factors(p,r)
    base = a[r]**2
    P = max(a[i]*a[2*r-i] for i in range(r+1))
    term = V = 1
    U = 1 if r == h else 0
    for j in range(1,r+1):
        term = term*(k-j+1)//j
        V += term
        if j == r-h:
            U = V
    I,N,O,g = counts(comb(m,r),comb(m,r+1),comb(k,r-h),U,
                     term,term*(k-r)//(r+1),V)
    return I,N,O,g,base,P

for name, Ls in (("sparse",[2,3,4,6,8,10,12]), ("dense",[3,4,6,8,12,16,24,32,48,64])):
    print(name, "L,balanced optimal?,sign(gain),floor(10^6 * scaled deficit),floor(10^6*(N-I)/overlap)")
    for L in Ls:
        m,r,h = (4*L**3,L**3,L) if name=="sparse" else (2*L**2+2*L,L**2,6)
        I,N,O,g,base,P = ray(m,r,h)
        scale = Fraction(4,3)**L if name=="sparse" else L**2
        print(L, base==P, (g>0)-(g<0), (10**6*(P-base-g)*scale)//P, 10**6*(N-I)//O)
        if name=="dense" and L==3:
            print("dense L=3 exact I,N,overlap,final,P:",I,N,O,base+g,P)
```
