```python
import itertools
from fractions import Fraction as F
import numpy as np

p, q = (-5,3,2), (-2,5,-3)
c, d = (-8,1,7), (1,7,-8)  # numerators over 57 at zero shear

def corner_bounds(rows, N, ds):
    S,H,U,V = rows.T
    # For sum(f)=0, ||t*e+x*f||_1 is nondecreasing for x>=0:
    # it is convex and its value at zero is the sum-of-coordinates lower bound.
    # Thus the worst height for a fixed primal witness divided by h is H/N;
    # the worst height for a fixed dual witness multiplied by h is (H+3)/N.
    # The remaining coordinates are separately affine, so test box vertices.
    da, db = 3*N*H, 57*N*N
    A, B = np.full_like(H, 30*N*N), np.full_like(H, 3*db)
    shears = (S,S+ds) if ds else (S,)
    for k in range(7):
        i0 = (N-k*(2*U+1))//(2*N)
        j0 = (N-k*(2*V+1))//(2*N)
        for di,dj in itertools.product(range(-1,2),repeat=2):
            if k==0 and (di,dj)<=(0,0):
                continue
            I,J = (i0+di)*N+k*U, (j0+dj)*N+k*V
            worst = np.zeros_like(H)
            for s,i,j in itertools.product(shears,(I,I+k),(J,J+k)):
                norm = sum(abs(k*H*N + 3*(i*N*x+j*(N*y+s*x))) for x,y in zip(p,q))
                np.maximum(worst,norm,out=worst)
            np.minimum(A,worst,out=A)

    for a in range(6):
        for b in range(1 if not a else -5,6):
            phase = a*U+b*V
            # Only integers within one of the midpoint phase can improve B:
            # the sum of the three scaled dual coordinates is 3*(j-a*u-b*v).
            j0 = (2*phase+a+b)//(2*N)
            ph = (phase+min(0,b),phase+a+max(0,b))
            for j in (j0,j0+1):
                worst = np.zeros_like(H)
                for s,t in itertools.product(shears,ph):
                    norm = sum(abs((H+3)*((a*x+b*y)*N-a*y*s)+(j*N-t)*57*N)
                               for x,y in zip(c,d))
                    np.maximum(worst,norm,out=worst)
                np.minimum(B,worst,out=B)
    assert int(A.max())*int(B.max()) < 2**63
    return A*B, 3*da*db

def verify(ds):
    rows=np.array(list(itertools.product(range(-6,6,ds) if ds else (0,),
                  range(12,48 if ds else 120,3),range(-6,6),range(-6,6))),dtype=np.int64)
    offsets=np.array(list(itertools.product((0,ds) if ds else (0,),(0,3),(0,1),(0,1))))
    mass=F(0)
    for level in range(7):
        N=12*2**level
        if not level:
            initial=len(rows)
        rem=[]; ties=0
        for start in range(0,len(rows),1024):
            chunk=rows[start:start+1024]
            num,cut=corner_bounds(chunk,N,ds)
            rem.append(chunk[num>cut])
            ties+=int(np.count_nonzero(num==cut))
        left=np.concatenate(rem)
        mass+=F(len(rows)-len(left),initial*len(offsets)**level)
        print("shear width numerator",ds,"N",N,"checked",len(rows),
              "strictly excluded",len(rows)-len(left)-ties,
              "upper bound exactly 3",ties,"unresolved",len(left),flush=True)
        if not len(left):
            assert mass==1
            print("certified fraction of box:",mass,flush=True)
            return
        if len(left)*len(offsets)>200000:
            break
        rows=(2*left[:,None,:]+offsets).reshape(-1,4)
    print("incomplete coverage:",mass,flush=True)

verify(0)
verify(2)

# Independent equality certificate at s=0,h=2,u=v=-1/3.
r=(3,-2,1)
g=(1,7,11)
def dot(x,y):
    return sum(a*b for a,b in zip(x,y))
cross=tuple(p[(i+1)%3]*q[(i+2)%3]-p[(i+2)%3]*q[(i+1)%3] for i in range(3))
assert abs(dot(cross,r))==38 and all(dot(g,v)%38==0 for v in (p,q,r))
short=[v for v in itertools.product(range(-5,6),repeat=3) if 0<sum(map(abs,v))<6]
dual=[sum(min(t*x%38,(-t*x)%38) for x in g) for t in range(1,38)]
print("index 38; nonzero integer vectors shorter than r:",len(short),
      "congruence hits:",sum(dot(v,g)%38==0 for v in short))
print("minimum dual numerator including integer coset:",min([38]+dual),
      "attained in noninteger cosets:",[i for i in range(1,38) if dual[i-1]==min(dual)])
```
