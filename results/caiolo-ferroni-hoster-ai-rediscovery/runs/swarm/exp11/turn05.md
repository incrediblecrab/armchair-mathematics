```python
from math import comb
from fractions import Fraction

core = [(a,b) for a in range(3) for b in range(3,6) if (a,b)!=(0,3)]
def nullity(mask):
    parent = list(range(6))
    def root(a):
        while parent[a]!=a:
            a = parent[a]
        return a
    z = 0
    for e,(a,b) in enumerate(core+[(0,3)]):
        if mask>>e & 1:
            a,b = root(a),root(b)
            if a==b:
                z += 1
            else:
                parent[a] = b
    return z
nu = list(map(nullity,range(512)))
def cyclic(k):
    return all(nu[k^(1<<e)]<nu[k] for e in range(9) if k>>e&1)
def forest_moments(contract, available):
    # Signed forest sum, and its part connecting u to v, after contraction.
    s = available
    all_f = joined_f = 0
    while True:
        t = s|contract
        if nu[t]==nu[contract]:
            w = (-1)**s.bit_count()
            all_f += w
            if (t&256) or nu[t|256]>nu[t]:
                joined_f += w
        if not s:
            return all_f,joined_f
        s = (s-1)&available

# By Theorem 4.1, [x]H is the sum of |mu(0,F)mu(F,1)| over
# residuals S=E-F of nullity >=2. Whitney's subset formula gives
# each product as (-1)^rank_graph(E) I(G/S) I(S), with I the signed
# forest sum. Noncyclic residuals contribute zero.
A=B=C=D=U=V=W=0
rows = []
cycles = paths = 0
for k in range(256):
    f,j = forest_moments(0,k)
    F,J = forest_moments(k,255^k)
    L,_ = forest_moments(k|256,255^k)
    rows.append((f,j,F,J,L,nu[k],nu[k|256]))
    A += f*F
    B += f*J
    C += f*L
    D += j*L
    if nu[k]==1 and cyclic(k):
        cycles += 1
        U += f*F
        V += f*J
    if nu[k]==0 and nu[k|256]==1 and cyclic(k|256):
        paths += 1
        W += (-1)**(1+k.bit_count())*L

f0,j0 = forest_moments(0,255)
print("core signed sums", (A,B,C,D,U,V,W), "; forest sums", (f0,j0))
print("cycles in the core:",cycles,"; simple u-v paths:",paths)

# The unrestricted sum over residuals has two parts. With an empty link,
# summing over i doubled links gives A(2^n-1)-B(3^n-1). With all links
# occupied, summing over the doubled/single choices gives C-4^n D.
# Subtract the empty residual and the three types of cyclic nullity-one
# residual (digon, core cycle, or full path plus a simple core path).
def h1(n):
    total = A*(2**n-1)-B*(3**n-1)+C-D*4**n
    empty = f0-2**n*j0
    coatoms = n*(f0-2**(n-1)*j0) + U + 2**n*(W-V)
    return total-empty-coatoms

co = (-D, -B, j0//2, A+V-W+j0, -f0, -A+B+C-U-f0)
assert j0%2==0
print("[x]H_n coefficients on (4^n,3^n,n*2^n,2^n,n,1):",co)

# Check the algebra without subtracting coatoms or using summed moments:
# retain nullity >=2 separately for each doubled-link count and core mask.
def direct(n):
    v = 0
    for i in range(n+1):
        m = comb(n,i)
        for f,j,F,J,L,b,c in rows:
            if i<n and i+b>=2:
                v += m*f*(F-(1<<(n-i))*J)
            if i+c>=2:
                v += m*(1<<(n-i))*L*((f if i==n else 0)-(1<<i)*j)
    return v
for n in (*range(4,20),40,80,160,272,512):
    expected = sum(a*b for a,b in zip(co,(4**n,3**n,n*2**n,2**n,n,1)))
    assert direct(n)==h1(n)==expected
assert [h1(n) for n in (4,5,6)]==[36809,146047,577317]
print("Exact formula checked against residual-nullity filtering and literal n=4,5,6 coefficients.")
print("limit of [x]H_n / (2^n H_n(0)):",Fraction(co[0],20))

g4 = [314,34611,288031,270692]
print("n=4 gamma evaluations:",[(str(t),str(sum(c*t**i for i,c in enumerate(g4))))
      for t in map(Fraction,(-1,"-1/2","-1/10",0))])
```
