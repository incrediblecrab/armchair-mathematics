```python
from itertools import product, combinations
from fractions import Fraction as F
from collections import Counter
import base64, hashlib, zlib
import numpy as np

# First stage of the replay tree. No reported root lists or counts are used.
# Shape coordinates: T = [[1,a,b],[0,r,r*c],[0,0,s]].
# Size reduction and basis sign changes give 0<=a,c<=1/2, |b|<=1/2.
# KZ gives r^2>=1-a^2 and s^2>=r^2*(1-c^2), also at ties.
# Re1 and Re3/s are a primal and a dual witness. For orthonormal u,v,
# 4(||u||_1 ||v||_1) <= (sigma.u + tau.v)^2
# <= (sum of singular values of [sigma,tau])^2
# = 6+2*sqrt(9-(sigma.tau)^2), using maximizing sign vectors.
signs = list(product((-1, 1), repeat=3))
min_dot = min(abs(sum(a*b for a,b in zip(p,q))) for p,q in product(signs, repeat=2))
assert min_dot == 1
smax = F(35,36)
assert 6*smax-3 > 0 and (6*smax-3)**2 >= 9-min_dot**2
assert F(55,64)**2 <= F(3,4)
assert F(3,4)**2 == F(3,4)*F(3,4)
assert smax**2 / F(3,4) <= F(9,8)**2
print("Remaining closed shape root (a,b,c,r,s):",
      "[0,1/2] [-1/2,1/2] [0,1/2] [55/64,9/8] [3/4,35/36]")

def rotation_numerator(w,x,y,z):
    return ((w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)),
            (2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)),
            (2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z))

# Nearest signed coordinate rotation, not an assumption about Euler angles.
# Multiply q on the left by h^-1, where |q.h| is maximal over these UNIT
# quaternions h; normalize the scalar coordinate to 1. The table consists of
# integer representatives; when comparing inner products divide by ||h||_2.
# The group permutes itself, so identity is now a nearest rotation.
# Comparison with (1,+-e_i)/sqrt(2) gives |x_i|<=sqrt(2)-1;
# comparison with (1,+-1,+-1,+-1)/2 gives sum |x_i|<=1.
# Nonunique nearest rotations are retained. For det R=-1 first use -R.
rots = set()
for h in product((-1,0,1), repeat=4):
    H = sum(v*v for v in h)
    if H not in (1,2,4):
        continue
    M = rotation_numerator(*h)
    assert all(v % H == 0 for row in M for v in row)
    A = tuple(tuple(v//H for v in row) for row in M)
    assert all(sum(abs(v) for v in row)==1 for row in A)
    assert all(sum(abs(v) for v in col)==1 for col in zip(*A))
    rots.add(A)
assert len(rots)==24
print("Verified quaternion representatives of all 24 proper signed permutations.")

# Tree format: N^3 bytes, lexicographic orientation-cube order.
# 255 = entire closed cube infeasible in the nearest-rotation chart.
# k in [108,140] = retain s in [108/144,k/144]; exclude s>=k/144
# with the column pair (e1,e3). k=140 uses the global orthogonal-pair
# bound at the top face, k=108 leaves nothing unresolved.
# Each cube is obtained by dyadic midpoint splits of [-1/2,1/2]^3.
D = 4096
def make_tree(N):
    grid = range(-N//2,N//2)
    assert N & (N-1)==0 and len(grid)==N
    assert [(F(i+1,N)) for i in list(grid)[:-1]] == [F(i,N) for i in list(grid)[1:]]
    triple = np.indices((3,3,3), dtype=np.int64)
    def coeff(i,k):
        # Bernstein degree 2 on [i/N,(i+1)/N].
        # First array represents 2N*x; second represents 4N^2*x^2.
        return 2*i+k, 4*np.choose(k,[i*i,i*(i+1),(i+1)**2])
    table = [{i: coeff(i,k) for i in grid} for k in triple]
    data = bytearray()
    for i,j,k in product(grid,repeat=3):
        m = [max(0,t,-t-1) for t in (i,j,k)]
        if (N+max(m))**2>2*N*N or sum(m)>N:
            data.append(255)
            continue
        x,X=table[0][i]; y,Y=table[1][j]; z,Z=table[2][k]
        W=4*N*N
        H=W+X+Y+Z
        assert np.min(H)>0
        # Coefficients of 4N^2 times the first and last rotation numerator
        # columns. Positive Bernstein weights bound a rational function by
        # the max of coefficient ratios when the denominator coefficients
        # are positive. Triangle inequality is applied per coefficient.
        col1 = abs(W+X-Y-Z)+abs(2*(x*y+2*N*z))+abs(2*(x*z-2*N*y))
        col3 = abs(2*(x*z+2*N*y))+abs(2*(y*z-2*N*x))+abs(W-X-Y+Z)
        U = int(np.max((D*col1+H-1)//H))
        V = int(np.max((D*col3+H-1)//H))
        den = 3*D*D
        cut = min(140,max(108,(144*U*V+den-1)//den))
        assert cut==140 or 144*U*V <= cut*den
        data.append(cut)
    assert len(data)==N**3
    return bytes(data)

for N in (16,32):
    data=make_tree(N)
    count=Counter(data)
    valid=N**3-count[255]
    unresolved=sum((k-108)*v for k,v in count.items() if k!=255)
    print("N",N,"seam-infeasible",count[255],"fully direct",count[108],
          "partially direct",sum(count[k] for k in range(109,140)),
          "no improvement over global cap",count[140],
          "remaining orientation*s box-volume fraction among retained chart cubes",
          F(unresolved,32*valid),"tree SHA256",hashlib.sha256(data).hexdigest())
    if N==16:
        print("Partial tree N=16, base85(zlib(bytes)):",base64.b85encode(zlib.compress(data,9)).decode())
print("This stage does not certify the retained lower-s boxes.")
```
