```python
from math import gcd, isqrt

def square_indices(a, q, N):
    return [i for i in range(N) if isqrt(a + q*i)**2 == a + q*i]

def benchmark(N):
    r = isqrt(24*N - 23)
    return r - r//2 - r//3 + r//6

# The seed ends at (30k+1)^2. Its root classes repeat modulo 30
# since (x+30)^2-x^2 is divisible by 120 for odd x.
res = [r for r in range(120) if r*r % 120 == 1]
assert res == [30*j+r for j in range(4) for r in (1,11,19,29)]
print("seed and benchmark at k=3:")
for q in (120,24):
    I = square_indices(1,q,70)
    print(q, len(I), I, [isqrt(1+q*i) for i in I])

# For k>=4 write k=4+j. The entire interval [1,12k+5] is
# within the benchmark root limit, and contains 4k+2 eligible roots.
def margin(j):
    k = j+4
    N = (15*k*k+k)//2 + 1
    return 24*N-23-(12*k+5)**2
A = (margin(2)-2*margin(1)+margin(0))//2
B = margin(1)-margin(0)-A
C = margin(0)
assert (A,B,C) == (36,180,120)
assert sum(gcd(r,6)==1 for r in range(1,6)) == 2
print("seed count for every k>=3: 4k+1; benchmark margin polynomial"
      " in j=k-4, highest coefficient first:", (A,B,C))

# Independent full-window certificate for the sole nonseed lower hit.
b,c,k = 1163,84,267
a,q = b*b,120*c*c
hm,hp = (15*k*k-k)//2,(15*k*k+k)//2
N = hp+1
L,T = a+q*hm,a+q*hp
t,R = isqrt(L),isqrt(T)
I = square_indices(a,q,N)
J = square_indices(1,24,N)
assert t*t == L and R*R < T < (R+1)**2
assert len(J) == benchmark(N)
assert I == [(x*x-a)//q for x in range(b,R+1) if (x*x-a)%q==0]
print("near miss (a,q,h-,h+,N):",(a,q,hm,hp,N))
print("first three roots:", [isqrt(a+q*i) for i in (0,1,3)])
print("lower root and factorization (t-z,t+z) of b²-c²:",
      (t,t-c*(30*k-1),t+c*(30*k-1)))
print("upper strict bracket R² < T < (R+1)²:", (R*R,T,(R+1)**2))
print("near-miss full-window count, benchmark:",len(I),len(J))
print("near-miss square indices:", I)
```
