```python
import sympy as s

# Independently compute the signed Euler polynomial from (1.3) in rank four.
# For the ordinary truncation, a=[n-1]_q and k=[n-2]_q.
q, a, x, y = s.symbols("q a x y")
k = (a-1)/q
N = 1+q*a
u, v = q+1, q**2+q+1
lines = N*a/u
planes = lines*k/v

def B(t, j):
    return s.prod(t-i for i in range(j))/s.factorial(j)

A = x+a*y
bL, bP = y, u*y
# Blow up P^3 first at the plane-flat points, then along the line-flat curves.
# A line through k point centers has strict transform with normal O(1-k)^2.
def line_contribution(k, sum_bP):
    return B(bL,2)*(1-A+sum_bP) + 2*(1-k)*B(bL+1,3)

geom = B(A-1,3)-planes*B(bP,3)+lines*line_contribution(k,k*bP)
mu = [1,q*a,q**3*a*k/u,q**5*a*k*(k-1)/(u*v)]
def mixed(mu):
    return sum(mu[j]*B(x-1,3-j)*B(y/q+j-1,j) for j in range(4))

print("ordinary truncation, all q,n,x,y: blowup minus mixed =",
      s.cancel(geom-mixed(mu)))

# Principal projection of PG(4,q) on rank-four support H:
# the [4]_q planes in H become one flat; only lines in H change incidence.
a5 = q**3+q**2+q+1
lines_in_H = a5*v/u
bH = v*y
delta = (a5*B(bP,3)-B(bH,3)
         + lines_in_H*(line_contribution(k-u+1,(k-u)*bP+bH)
                       -line_contribution(k,k*bP)))
print("principal (h,m)=(4,5), geometric correction =", s.factor(delta))
print("correction minus mixed prediction =", s.cancel(delta+q**6*B(y/q+2,3)))

for n in (4,5):
    val = {q:2, a:2**(n-1)-1, x:0, y:1}
    print("ordinary q=2,n=",n,"point centers =",planes.subs(val),
          "signed Euler =",geom.subs(val))
val = {q:2, a:15, x:0, y:1}
print("principal q=2,h=4,m=5 signed Euler =", (geom+delta).subs(val))
```
